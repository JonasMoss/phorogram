module

public import Count.WindowKnot
public import Count.TubePath
public import Count.Mass
public import Mathlib.Tactic.Positivity

/-! Inside one leaf of the stopping tree. A cell where the centered count
moves little, and that contains a knot, lies entirely in a tube around the
curve. The time spent in the tube therefore bounds the number of such cells. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

theorem PartitionOn.knot_curve {n : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {T : ℝ}
    (h : PartitionOn allowed B) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hT : 0 < T) (hn : (n:ℝ) = T^3) :
    ∃ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*n*totalLoss X B) ∧ ∀ e ∈ B,
      √(n:ℝ) * v (cdf e.1) = before (sampleTimes n X) (cdf e.1) - (n:ℝ)*cdf e.1 := by
  have hx (i) : X i ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (hX i)
  refine ⟨fun t => (fitCurve X B T (T*t)) / √T,?_,fun e he => ?_⟩
  · have hu := h.fitCurve_energy X hT hn
    have hu' : HasEnergyOn (fitCurve X B T) 0 (0+T) (2*n*totalLoss X B) := by simpa
    simpa using hu'.rescale hT 0
  · have hL : e.1 ∈ Icc (0:ℝ) 1 := by
      obtain ⟨h₁,h₂,h₃⟩ := h.proper _ he
      exact ⟨h₁,h₂.le.trans h₃⟩
    change √(n:ℝ) * (fitCurve X B T (T*cdf e.1) / √T) =
      (∑ i, if cdf (X i) < cdf e.1 then (1:ℝ) else 0) - (n:ℝ)*cdf e.1
    have hn0 : 0 < (n:ℝ) := hn.symm ▸ (by positivity : 0 < T^3)
    have hsf : √(n:ℝ) = T*√T := by
      rw [hn,show T^3 = T^2*T by ring,sqrt_mul (sq_nonneg _),sqrt_sq hT.le]
    rw [fitCurve_eq X B hT hL, h.integral_eq_fittedCDF (fun i => (hx i).1) he
      ⟨le_rfl,(h.proper _ he).2.1.le⟩, fittedCDF, sub_self, zero_mul, add_zero, leftCDF,hsf]
    simp_rw [fun i => strictMonoOn_cdf.lt_iff_lt (hx i) hL]
    field_simp
    rw [hn]

theorem window_diff {w : Batch} {a b : ℝ} {v : ℝ → ℝ} (hw : Function.Injective w.2)
    (hb : 0 < b) (hn : 1 ≤ (w.1:ℝ)*b) (hu : HasEnergyOn v a (a+b) 1) :
    ∃ u, HasEnergyOn u 0 1 1 ∧ ∀ x ∈ Ioc a (a+b),
      preState (1/√((w.1:ℝ)*b)) (windowJumps a b w) ((x-a)/b) - u ((x-a)/b) =
        (before w x - (w.1:ℝ)*x - √(w.1:ℝ) * v x)/√((w.1:ℝ)*b) := by
  let C := ∑ i, if w.2 i ≤ a then (1:ℝ) else 0
  refine ⟨_, hu.rescale hb ((C - (w.1:ℝ)*a) / √(w.1:ℝ)), ?_⟩
  intro x hx
  have hn' : 0 < (w.1:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hn) hb.le
  rw [window_preState hw hb hn hx, show a + b * ((x-a)/b) = x by field_simp; ring,
    sqrt_mul hn'.le]
  unfold C
  field_simp
  ring

theorem before_close {w : Batch} (hw : Function.Injective w.2) (x : ℝ) :
    before w x ≤ (∑ i, if w.2 i ≤ x then (1:ℝ) else 0) ∧
    (∑ i, if w.2 i ≤ x then (1:ℝ) else 0) ≤ before w x + 1 := by
  have h1 : (∑ i, if w.2 i ≤ x then (1:ℝ) else 0) - before w x = ∑ i, if w.2 i = x then (1:ℝ) else 0 := by
    rw [before,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (w.2 i) x with h|h|h
    · simp [h,h.le,h.ne]
    · simp [h]
    · simp [h.not_ge,h.not_gt,h.ne']
  have h2 : 0 ≤ ∑ i, if w.2 i = x then (1:ℝ) else 0 :=
    Finset.sum_nonneg fun i _ => by split <;> norm_num
  have h3 : (∑ i, if w.2 i = x then (1:ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun i => w.2 i = x).card ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj =>
        hw ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    exact_mod_cast this
  constructor <;> linarith

/-- The centered count moves by at most 21 square roots of the cell length. -/
def QuietCell (n : ℕ) (T : ℝ) (w : Batch) (N k : ℕ) : Prop :=
  ∀ x ∈ Icc (left N k) (right N k), |batchZ n T w (T*x) - batchZ n T w (T*left N k)| ≤ 21*√(T*width N)

/-- A hit within one standard deviation suffices. The one-sided correction
from the left count to the right count costs one jump across the pair. -/
theorem leaf_good_near {w : Batch} {a b T K : ℝ} {v : ℝ → ℝ} {N : ℕ} {S : Finset ℕ}
    (hw : Function.Injective w.2) (hb : 0 < b) (hT : 0 < T) (hn : (w.1:ℝ) = T^3)
    (hN : 1 ≤ (w.1:ℝ)*width N) (hwb : width N ≤ b) (hu : HasEnergyOn v a (a+b) 1) (hK : 1 ≤ K)
    (htube : ∀ u, HasEnergyOn u 0 1 1 → ∀ r ∈ Icc (1/√((w.1:ℝ)*b)) 1,
      volume.real (timeTubeSet (preState (1/√((w.1:ℝ)*b)) (windowJumps a b w)) u r) ≤ K*r)
    (hS : ∀ k ∈ S, a ≤ left N k ∧ right N k ≤ a+b ∧ QuietCell w.1 T w N k ∧
      ∃ y ∈ Ioc (left N k) (right N k),
        |before w y - (w.1:ℝ)*y - √(w.1:ℝ)*v y| ≤ √((w.1:ℝ)*width N)) :
    (S.card:ℝ)*√(width N/b) ≤ 45*K := by
  have hW := width_pos N
  have hn0 : (0:ℝ) < w.1 := by rw [hn]; positivity
  have hnb : 1 ≤ (w.1:ℝ)*b := hN.trans (mul_le_mul_of_nonneg_left hwb hn0.le)
  obtain ⟨u,hu',hdiff⟩ := window_diff hw hb hnb hu
  let R := 45*√(width N/b)
  have hρ : 0 < width N/b := by positivity
  have hsρ : 0 < √(width N/b) := sqrt_pos.mpr hρ
  let I (k : ℕ) := Ioc ((left N k-a)/b) ((right N k-a)/b)
  have hsT : √(w.1:ℝ) = T*√T := by
    rw [hn,show T^3 = T^2*T by ring,sqrt_mul (sq_nonneg _),sqrt_sq hT.le]
  have hsb : √((w.1:ℝ)*b) = T*√(T*b) := by
    rw [hn,show T^3*b = T^2*(T*b) by ring,sqrt_mul (sq_nonneg _),sqrt_sq hT.le]
  have hTw : 1/T ≤ √(T*width N) := by
    apply le_sqrt_of_sq_le
    rw [div_pow,one_pow,div_le_iff₀ (by positivity)]
    rw [hn] at hN
    calc 1 ≤ T^3*width N := hN
      _ = _ := by ring
  have hsub (k : ℕ) (hk : k ∈ S) : I k ⊆ timeTubeSet (preState (1/√((w.1:ℝ)*b)) (windowJumps a b w)) u R := by
    obtain ⟨h1,h2,hq,y,hy,hky⟩ := hS k hk
    intro s hs
    have hs1 := (div_lt_iff₀ hb).mp hs.1
    have hs2 := (le_div_iff₀ hb).mp hs.2
    let x := a+s*b
    have hx : x ∈ Ioc (left N k) (right N k) := ⟨by unfold x; linarith,by unfold x; linarith⟩
    have hxs : (x-a)/b = s := by unfold x; field_simp; ring
    have hxa : x ∈ Ioc a (a+b) := ⟨h1.trans_lt hx.1,hx.2.trans h2⟩
    have hya : y ∈ Ioc a (a+b) := ⟨h1.trans_lt hy.1,hy.2.trans h2⟩
    refine ⟨⟨by rw [← hxs]; exact div_pos (sub_pos.mpr hxa.1) hb,
      by rw [← hxs,div_le_one hb]; linarith [hxa.2]⟩,?_⟩
    change |_ - _| ≤ R
    have hd := hdiff x hxa
    rw [hxs] at hd
    rw [hd]
    have hv : |v x - v y| ≤ √(width N) := by
      refine abs_le_of_sq_le_sq ?_ (sqrt_nonneg _)
      rw [sq_sqrt hW.le]
      have h := hu.oscillation_sq (Ioc_subset_Icc_self hya) (Ioc_subset_Icc_self hxa)
      rw [one_mul,sq_abs] at h
      refine h.trans (abs_le.mpr ?_)
      have := right_sub_left N k
      constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    have hz : |batchZ w.1 T w (T*x) - batchZ w.1 T w (T*y)| ≤ 42*√(T*width N) := by
      have h3 := hq x (Ioc_subset_Icc_self hx)
      have h4 := hq y (Ioc_subset_Icc_self hy)
      rw [abs_le] at h3 h4 ⊢
      constructor <;> linarith [h3.1,h3.2,h4.1,h4.2]
    have hzx (z : ℝ) : (before w z - (w.1:ℝ)*z)/T ≤ batchZ w.1 T w (T*z) ∧
        batchZ w.1 T w (T*z) ≤ (before w z - (w.1:ℝ)*z)/T + 1/T := by
      have hc := before_close hw z
      have e : T*z/T = z := by field_simp
      unfold batchZ
      rw [e,← add_div]
      constructor <;> apply div_le_div_of_nonneg_right _ hT.le <;> linarith [hc.1,hc.2]
    have hA : |(before w x - (w.1:ℝ)*x)/T - (before w y - (w.1:ℝ)*y)/T| ≤ 43*√(T*width N) := by
      have h3 := hzx x
      have h4 := hzx y
      have h5 := sqrt_nonneg (T*width N)
      rw [abs_le] at hz ⊢
      constructor <;> linarith [h3.1,h3.2,h4.1,h4.2,hz.1,hz.2]
    have err : |(before w y - (w.1:ℝ)*y - √(w.1:ℝ)*v y)/T| ≤ √(T*width N) := by
      rw [abs_div,abs_of_pos hT,div_le_iff₀ hT,mul_comm _ T]
      rwa [show √((w.1:ℝ)*width N) = T*√(T*width N) by
        rw [hn,show T^3*width N = T^2*(T*width N) by ring,sqrt_mul (sq_nonneg _),sqrt_sq hT.le]] at hky
    have e : before w x - (w.1:ℝ)*x - √(w.1:ℝ)*v x =
        T*((before w x - (w.1:ℝ)*x)/T - (before w y - (w.1:ℝ)*y)/T - √T*(v x - v y)
          + (before w y - (w.1:ℝ)*y - √(w.1:ℝ)*v y)/T) := by
      rw [hsT]
      field_simp
      ring
    rw [e,hsb,abs_div,abs_mul,abs_of_pos hT,abs_of_pos (by positivity : 0 < T*√(T*b)),
      mul_div_mul_left _ _ hT.ne',div_le_iff₀ (by positivity)]
    have e2 : R*√(T*b) = 45*√(T*width N) := by
      unfold R
      rw [mul_assoc,← sqrt_mul hρ.le]
      congr 2
      field_simp
    rw [e2]
    have h6 : |√T*(v x - v y)| ≤ √(T*width N) := by
      rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),sqrt_mul hT.le]
      exact mul_le_mul_of_nonneg_left hv (sqrt_nonneg _)
    rw [abs_le] at hA h6 err ⊢
    constructor <;> linarith [hA.1,hA.2,h6.1,h6.2,err.1,err.2]
  have hvol : volume.real (⋃ k ∈ S, I k) = (S.card:ℝ)*(width N/b) := by
    rw [measureReal_biUnion_finset]
    · rw [Finset.sum_congr rfl (g := fun _ => width N/b),Finset.sum_const,nsmul_eq_mul]
      intro k _
      have h3 := right_sub_left N k
      have h4 : (right N k-a)/b - (left N k-a)/b = width N/b := by rw [← h3]; ring
      rw [Real.volume_real_Ioc_of_le,h4]
      linarith
    · intro k _ l _ hkl
      have hmono (i j : ℕ) (hij : i < j) : Disjoint (I i) (I j) := by
        refine disjoint_left.mpr fun x hx hx' => ?_
        have h5 : right N i ≤ left N j := (left_mono N).monotone hij
        have h6 : (right N i-a)/b ≤ (left N j-a)/b := div_le_div_of_nonneg_right (by linarith) hb.le
        linarith [hx.2,hx'.1]
      rcases lt_or_gt_of_ne hkl with h|h
      · exact hmono k l h
      · exact (hmono l k h).symm
    · exact fun _ _ => measurableSet_Ioc
  have hsub' : (⋃ k ∈ S, I k) ⊆ timeTubeSet (preState (1/√((w.1:ℝ)*b)) (windowJumps a b w)) u R :=
    iUnion₂_subset hsub
  have hle := measureReal_mono hsub' (timeTubeSet_finite _ _ _).ne
  rw [hvol] at hle
  have hbound : volume.real (timeTubeSet (preState (1/√((w.1:ℝ)*b)) (windowJumps a b w)) u R) ≤ K*R := by
    rcases le_or_gt R 1 with hR|hR
    · refine htube u hu' R ⟨?_,hR⟩
      have h1 : 1/√((w.1:ℝ)*b) ≤ √(width N/b) := by
        rw [show 1/√((w.1:ℝ)*b) = √(1/((w.1:ℝ)*b)) by rw [sqrt_div zero_le_one,sqrt_one]]
        apply sqrt_le_sqrt
        rw [div_le_div_iff₀ (by positivity) hb]
        nlinarith
      unfold R; linarith
    · have h1 : volume.real (timeTubeSet (preState (1/√((w.1:ℝ)*b)) (windowJumps a b w)) u R) ≤ 1 := by
        calc _ ≤ volume.real (Ioc (0:ℝ) 1) := measureReal_mono inter_subset_left (by simp)
          _ = 1 := by rw [Real.volume_real_Ioc_of_le zero_le_one]; norm_num
      nlinarith
  have h7 := hle.trans hbound
  have e : width N/b = √(width N/b)*√(width N/b) := (mul_self_sqrt hρ.le).symm
  have h8 : ((S.card:ℝ)*√(width N/b))*√(width N/b) ≤ (45*K)*√(width N/b) := by
    calc _ = (S.card:ℝ)*(width N/b) := by conv_rhs => rw [e]
                                          ring
      _ ≤ K*R := h7
      _ = _ := by unfold R; ring
  exact le_of_mul_le_mul_right h8 hsρ

theorem leaf_good {w : Batch} {a b T K : ℝ} {v : ℝ → ℝ} {N : ℕ} {S : Finset ℕ}
    (hw : Function.Injective w.2) (hb : 0 < b) (hT : 0 < T) (hn : (w.1:ℝ) = T^3)
    (hN : 1 ≤ (w.1:ℝ)*width N) (hwb : width N ≤ b) (hu : HasEnergyOn v a (a+b) 1) (hK : 1 ≤ K)
    (htube : ∀ u, HasEnergyOn u 0 1 1 → ∀ r ∈ Icc (1/√((w.1:ℝ)*b)) 1,
      volume.real (timeTubeSet (preState (1/√((w.1:ℝ)*b)) (windowJumps a b w)) u r) ≤ K*r)
    (hS : ∀ k ∈ S, a ≤ left N k ∧ right N k ≤ a+b ∧ QuietCell w.1 T w N k ∧
      ∃ y ∈ Ioc (left N k) (right N k), √(w.1:ℝ)*v y = before w y - (w.1:ℝ)*y) :
    (S.card:ℝ)*√(width N/b) ≤ 45*K := by
  apply leaf_good_near hw hb hT hn hN hwb hu hK htube
  intro k hk
  obtain ⟨l,r,q,y,hy,hit⟩ := hS k hk
  exact ⟨l,r,q,y,hy,by rw [← hit,sub_self,abs_zero]; exact sqrt_nonneg _⟩

end OracleCount
