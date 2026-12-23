module

public import SharpCount.ThinSums
public import SharpCount.Window

/-! # Up-crossings on a thin region

The proof of `Dens.majorant`, for the up-crossings in a set Z. Only dyadic cells inside a
neighbourhood W of Z occur. The factor A at the loss is free, at the price 1/A³ in the mean. No
lower bound for f is used. -/

open MeasureTheory ProbabilityTheory Set Filter OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open H1Counts (phi share)
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {Z W : Set ℝ} {T : ℝ}

/-- Every cell with a time of Z in it lies in W. -/
def Near (f : ℝ → ℝ) (T : ℝ) (Z W : Set ℝ) : Prop :=
  ∀ x ∈ Z ∩ Ioo 0 1, ∀ y ∈ Ioc (0:ℝ) 1, |prim f x - prim f y| ≤ 1/T → y ∈ W

theorem ioc_width (e k : ℕ) : Ioc (left e k) (left e k + width e) = Ioc (left e k) (right e k) := by
  rw [← right_sub_left e k, add_sub_cancel]

theorem Near.rel (h : Near f T Z W) {d e k : ℕ} (hd : width d ≤ 1/T) (hde : d ≤ e) {x : ℝ}
    (hx : x ∈ Z ∩ Ioo 0 1) (ht : prim f x ∈ Ioc (left e k) (right e k)) : Rel f W e k := by
  intro y hy
  refine h x hx y hy.1 (le_trans ?_ hd)
  have h1 : width e ≤ width d := by
    have a := width_mul e
    have b := width_mul d
    have c : (2:ℝ)^d ≤ 2^e := pow_le_pow_right₀ (by norm_num) hde
    push_cast at a b
    have := width_pos e
    have h2 : (0:ℝ) < 2^d := by positivity
    refine le_of_mul_le_mul_left ?_ h2
    calc (2:ℝ)^d*width e ≤ 2^e*width e := by gcongr
      _ = 2^d*width d := by rw [a, b]
  have h2 := right_sub_left e k
  rw [abs_le]
  constructor <;> linarith [hy.2.1, hy.2.2, ht.1, ht.2]

open Classical in
/-- The times of the up-crossings in Z. -/
def upSet (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (Z : Set ℝ) : Finset ℝ :=
  (Finset.univ.filter fun i => X i ∈ Z ∧ gap X B (X i) ∈ Ioc (-1:ℝ) 0).image fun i => prim f (X i)

theorem upSet_card (hr : Reg f X) : (upSet f X B Z).card = ups X B Z := by
  classical
  have hi : Function.Injective fun i => prim f (X i) := hr.inj
  rw [upSet, Finset.card_image_of_injective _ hi, ups, ← Set.ncard_coe_finset]
  congr 1
  ext i; simp

theorem upSet_window (S : Set ℝ) (a b : ℝ) :
    ((inWindow (upSet f X B S) a b).card:ℝ) ≤ upsTime f X B (Ioc a (a+b)) := by
  classical
  refine Nat.cast_le.mpr ?_
  let I := Finset.univ.filter fun i : Fin n =>
    X i ∈ prim f ⁻¹' Ioc a (a+b) ∧ gap X B (X i) ∈ Ioc (-1:ℝ) 0
  have h1 : inWindow (upSet f X B S) a b ⊆ I.image fun i => prim f (X i) := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h2, (Finset.mem_filter.mp hi).2.2⟩, rfl⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [ups, ← Set.ncard_coe_finset]
  congr 1
  ext i; simp [I]

/-- A cell that is not inside W has no up-crossing in Z. -/
theorem upSet_empty (h : Near f T Z W) (hr : Reg f X) {d e k : ℕ} (hd : width d ≤ 1/T) (hde : d ≤ e)
    (hk : ¬ Rel f W e k) {a b : ℝ} (hab : Ioc a (a+b) ⊆ Ioc (left e k) (right e k)) :
    (inWindow (upSet f X B Z) a b).card = 0 := by
  classical
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t ht htab => ?_)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
  exact hk (h.rel hd hde ⟨(Finset.mem_filter.mp hi).2.1, hr.mem i⟩ (hab htab))

open Classical in
/-- **The local majorant.** One integrable bound for all partitions. -/
theorem thin_majorant : ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 2 ≤ T →
    (n:ℝ) = T^3 → ∀ A : ℝ, 0 < A → A ≤ 1 → ∀ Z W : Set ℝ, MeasurableSet W → Near f T Z W →
    ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (iidLaw (densLaw f) n) ∧
      (∫ X, V X ∂iidLaw (densLaw f) n) ≤ C/A^3*(T^2*((∫ x in Ioc 0 1 ∩ W, f x) +
        volume.real (Ioc 0 1 ∩ Pos f W)) + T*√T*√(√T)*((∫ x in (0:ℝ)..1, |g x|) + 1)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        (ups X B Z:ℝ) ≤ V X +
          24*A*T*((n:ℝ)*∫ x in Ioc 0 1 ∩ W, (histogram X B x - f x)^2) := by
  obtain ⟨M₀, hM₀, hch⟩ := cell_charge
  let M := 1 + M₀ 1 + M₀ 4
  have hM : 1 ≤ M := by have := hM₀ 1; have := hM₀ 4; unfold M; linarith
  refine ⟨96*M, by linarith, ?_⟩
  intro f g hD n T hT2 hn A hA hA1 Z W hW hnear
  have := hD.prob
  have hT : 0 < T := by linarith
  let TV := ∫ x in (0:ℝ)..1, |g x|
  have hTV : 0 ≤ TV := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => abs_nonneg _
  obtain ⟨d, J, hd, hlast, hlev⟩ := upper_scales hT2 hn
  have hdT : width d ≤ 1/T := by
    have h1 := (hlev 0 (Nat.zero_le _)).2.2
    rw [pow_zero, Real.sqrt_one, div_one, Real.sqrt_le_iff, add_zero, hn] at h1
    rw [le_div_iff₀ hT]
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < T^2)
    linarith [h1.2]
  let μ := iidLaw (densLaw f) n
  let c (p : ℕ) := T/√((2:ℝ)^p)
  have hc0 (p : ℕ) : 0 < c p := by unfold c; positivity
  have hcs (p : ℕ) : c (p+1) ≤ c p := by
    unfold c
    refine div_le_div_of_nonneg_left hT.le (by positivity) (Real.sqrt_le_sqrt ?_)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ p)
  have hr (e k : ℕ) : left e k + width e = right e k := by
    rw [← right_sub_left e k, add_sub_cancel]
  have hK (j k : ℕ) : ∃ K : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ K X) ∧
      (Integrable K μ ∧ (∫ X, K X ∂μ) ≤ M) ∧
      (Integrable (fun X => K X ^ 4) μ ∧ (∫ X, K X ^ 4 ∂μ) ≤ M) ∧
      ∀ᵐ X ∂μ, j ≤ J → k < 2^(d+j) → ∀ B, FreePartition B →
        (j = J ∨ HasEnergyOn (timeCurve f X B T) (left (d+j) k) (right (d+j) k) 1) →
        upsTime f X B (Ioc (left (d+j) k) (left (d+j) k + width (d+j))) ≤ c j * K X := by
    by_cases h : j ≤ J ∧ k < 2^(d+j)
    · obtain ⟨h1, h2, h3⟩ := hlev j h.1
      obtain ⟨K, -, k2, k3, k4⟩ := hch f g hD n T hT hn (left (d+j) k) (width (d+j))
        (left_nonneg _ _) (width_pos _) (by rw [hr]; exact right_le h.2) h1 h2
      have k0 (X) : 0 ≤ K X := zero_le_two.trans (k2 X)
      have m1 := k3 1
      simp only [pow_one] at m1
      have := hM₀ 1
      have := hM₀ 4
      refine ⟨K, k0, ⟨m1.1, by unfold M; linarith [m1.2]⟩,
        ⟨(k3 4).1, by unfold M; linarith [(k3 4).2]⟩, ?_⟩
      filter_upwards [k4] with X hX _ _ B hB hstop
      refine (hX B hB ?_).1.trans (mul_le_mul_of_nonneg_right h3 (k0 X))
      rcases hstop with hj | hj
      · left; rw [hj]; exact hlast
      · right; rw [hr]; exact hj
    · exact ⟨fun _ => 0, fun _ => le_rfl, by simp; linarith, by simp; linarith,
        Eventually.of_forall fun X h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose K k0 k1 k4 kC using hK
  let S (p q i : ℕ) (X : Fin n → ℝ) := 1/A^3*share f d p q (K (p+1) i X)
  have hA3 : 1 ≤ 1/A^3 := (one_le_div (by positivity)).mpr (pow_le_one₀ hA.le hA1)
  have hS0 (p q i X) : 0 ≤ S p q i X :=
    mul_nonneg (by positivity) (share_nonneg (k0 _ _ X))
  have sI (p q i : ℕ) : Integrable (S p q i) μ ∧ (∫ X, S p q i X ∂μ) ≤ 1/A^3*(M*rate f d p q) := by
    have h := share_mean (f := f) (d := d) (p := p) (q := q) (k1 (p+1) i) (k4 (p+1) i)
    refine ⟨h.1.const_mul _, ?_⟩
    unfold S
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.2 (by positivity)
  let V₁ (X : Fin n → ℝ) := ∑ k ∈ Finset.range (2^d), if Rel f W d k then T*K 0 k X else 0
  let V₂ (X : Fin n → ℝ) := ∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)),
    if Rel f W (d+p) q then c p*(S p q (2*q) X + S p q (2*q+1) X) else 0
  have hI1 (k) : Integrable (fun X => if Rel f W d k then T*K 0 k X else 0) μ := by
    split_ifs
    · exact (k1 0 k).1.const_mul T
    · exact integrable_zero _ _ _
  have hI2 (p q) : Integrable (fun X => if Rel f W (d+p) q then
      c p*(S p q (2*q) X + S p q (2*q+1) X) else 0) μ := by
    split_ifs
    · exact ((sI p q _).1.add (sI p q _).1).const_mul _
    · exact integrable_zero _ _ _
  have hI3 : Integrable V₁ μ := integrable_finsetSum _ fun k _ => hI1 k
  have hI4 : Integrable V₂ μ :=
    integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hI2 p q
  have hone : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) := integrableOn_const (by simp)
  have hgi : IntegrableOn (fun x => |g x|) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hD.int 0 1).abs
  let I₀ := ∫ x in Ioc 0 1 ∩ W, f x
  let v := volume.real (Ioc 0 1 ∩ Pos f W)
  have hI₀ : 0 ≤ I₀ := setIntegral_nonneg (measurableSet_Ioc.inter hW) fun x _ => hD.nonneg x
  have hv : 0 ≤ v := measureReal_nonneg
  refine ⟨fun X => V₁ X + V₂ X, fun X => ?_, hI3.add hI4, ?_, ?_⟩
  · refine add_nonneg (Finset.sum_nonneg fun k _ => ?_)
      (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_)
    · split_ifs
      · exact mul_nonneg hT.le (k0 _ _ X)
      · exact le_rfl
    · split_ifs
      · exact mul_nonneg (hc0 p).le (add_nonneg (hS0 _ _ _ X) (hS0 _ _ _ X))
      · exact le_rfl
  · have e1 : (∫ X, V₁ X ∂μ) ≤ 2*M*T^2*I₀ := by
      unfold V₁
      rw [integral_finsetSum _ fun k _ => hI1 k]
      have h1 := rel_roots hD hW d
      have h2 := width_mul d
      push_cast at h2
      have h3 : 1 ≤ 2*T*width d := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right hd (width_pos d).le
      calc _ ≤ ∑ k ∈ Finset.range (2^d), if Rel f W d k then T*M else 0 := by
            refine Finset.sum_le_sum fun k _ => ?_
            split_ifs
            · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (k1 0 k).2 hT.le
            · simp
        _ = ((Finset.range (2^d)).filter fun k => Rel f W d k).card * (T*M) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Finset.range (2^d)).filter fun k => Rel f W d k).card * (T*M*(2*T*width d)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact le_mul_of_one_le_right (by positivity) h3
        _ = 2*M*T^2*(((Finset.range (2^d)).filter fun k => Rel f W d k).card * width d) := by ring
        _ ≤ _ := by gcongr
    have hJ : (J:ℝ) ≤ 20*√(√T) := by
      refine depth_small hT ?_
      have h1 := (hlev J le_rfl).2.1
      have h2 := width_mul (d+J)
      push_cast at h2
      have h3 : (0:ℝ) < 2^(d+J) := by positivity
      have h4 : (2:ℝ)^(d+J) ≤ n := by
        have := mul_le_mul_of_nonneg_left h1 h3.le
        rw [mul_one] at this
        calc _ ≤ _ := this
          _ = (n:ℝ)*((2:ℝ)^(d+J)*width (d+J)) := by ring
          _ = n := by rw [h2, mul_one]
      rw [← hn]
      exact (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left J d)).trans h4
    have e2 : (∫ X, V₂ X ∂μ) ≤ 1/A^3*(2*M)*(48*T^2*v + T*√T*((20*√(√T))*(TV+1))) := by
      unfold V₂
      rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hI2 p q]
      simp_rw [fun p => integral_finsetSum (μ := μ) (Finset.range (2^(d+p))) fun q _ => hI2 p q]
      let φm (p q : ℕ) := if Rel f W (d+p) q then
        phi (level' f d p q) * cellInt f (fun _ => 1) (d+p) q else 0
      let w (p q : ℕ) := cellInt f (fun x => |g x|) (d+p) q + cellInt f (fun _ => 1) (d+p) q
      have hw0 (p q) : 0 ≤ w p q := add_nonneg (cellInt_nonneg hD.cont (fun _ => abs_nonneg _) _ _)
        (cellInt_nonneg hD.cont (fun _ => zero_le_one) _ _)
      calc _ ≤ ∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)),
            1/A^3*(2*M)*(4*T^2*φm p q + T*√T*w p q) := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q hq => ?_
            unfold φm
            split_ifs
            · rw [integral_const_mul, integral_add (sI p q _).1 (sI p q _).1]
              have h1 := hD.rate_le hT hd (Finset.mem_range.mp hq)
              have h2 := mul_le_mul_of_nonneg_left
                (add_le_add (sI p q (2*q)).2 (sI p q (2*q+1)).2) (hc0 p).le
              refine h2.trans ?_
              have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1/A^3*(2*M))
              refine le_trans (le_of_eq ?_) h3
              unfold c; ring
            · have := hw0 p q
              simp only [integral_zero]; positivity
        _ = 1/A^3*(2*M)*(4*T^2*(∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), φm p q) +
            T*√T*∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), w p q) := by
            simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ 1/A^3*(2*M)*(4*T^2*(12*v) + T*√T*((J:ℝ)*(TV+1))) := by
            have h1 : (∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), φm p q) ≤ 12*v :=
              (rel_tree hD hW hone (fun _ => zero_le_one) d J).trans_eq (by simp [v])
            have h2 : (∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), w p q) ≤
                (J:ℝ)*(TV+1) := by
              refine (Finset.sum_le_sum (g := fun _ => TV+1) fun p _ => ?_).trans_eq
                (by simp; ring)
              unfold w
              rw [Finset.sum_add_distrib]
              exact add_le_add (cellInt_total hD.cont hgi (fun _ => abs_nonneg _) _)
                ((cellInt_total hD.cont hone (fun _ => zero_le_one) _).trans (by simp))
            gcongr
        _ ≤ 1/A^3*(2*M)*(4*T^2*(12*v) + T*√T*((20*√(√T))*(TV+1))) := by gcongr
        _ = _ := by ring
    rw [integral_add hI3 hI4]
    have h1 : 2*M*T^2*I₀ ≤ 1/A^3*(2*M*T^2*I₀) :=
      le_mul_of_one_le_left (by positivity) hA3
    have h2 : 0 ≤ 1/A^3*(M*(T*√T*√(√T)*(TV+1))) := by positivity
    have h3 : 0 ≤ 1/A^3*(M*(T^2*I₀)) := by positivity
    calc _ ≤ 1/A^3*(2*M*T^2*I₀) + 1/A^3*(2*M)*(48*T^2*v + T*√T*((20*√(√T))*(TV+1))) := by
          linarith
      _ = 96*M/A^3*(T^2*(I₀ + v) + T*√T*√(√T)*(TV+1)) -
          (94*(1/A^3*(M*(T^2*I₀))) + 56*(1/A^3*(M*(T*√T*√(√T)*(TV+1))))) := by ring
      _ ≤ _ := by linarith
  · have kC' : ∀ᵐ X ∂μ, ∀ j k, j ≤ J → k < 2^(d+j) → ∀ B, FreePartition B →
        (j = J ∨ HasEnergyOn (timeCurve f X B T) (left (d+j) k) (right (d+j) k) 1) →
        upsTime f X B (Ioc (left (d+j) k) (left (d+j) k + width (d+j))) ≤ c j * K j k X :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => kC j k
    filter_upwards [kC', hD.reg n] with X hX hreg B hB
    let s := upSet f X B Z
    have hrange (x) (hx : x ∈ s) : x ∈ Ioc (0:ℝ) 1 := by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Ioo_subset_Ioc_self (hreg.tmem i)
    let h (x : ℝ) := (histogram X B x - f x)^2
    have hhi : IntegrableOn h (Ioc 0 1) := (hist_err_int hD.cont X hB le_rfl zero_le_one le_rfl).1
    have hh0 (x) : 0 ≤ h x := sq_nonneg _
    let b (e k : ℕ) := (n:ℝ)*cellInt f h e k
    have hb0 (e k) : 0 ≤ b e k := mul_nonneg (Nat.cast_nonneg n) (cellInt_nonneg hD.cont hh0 e k)
    obtain ⟨pass, hdef⟩ : ∃ pass : ℕ → ℕ → Prop, ∀ e k, pass e k ↔
      0 < cellMin f e k ∧ b e k ≤ cellMin f e k := ⟨_, fun _ _ => Iff.rfl⟩
    have hpass {e k : ℕ} (hk : k < 2^e) (h : pass e k) :
        HasEnergyOn (timeCurve f X B T) (left e k) (right e k) 1 :=
      hD.cell_energy hB hT hn hk ((hdef _ _).mp h).1 ((hdef _ _).mp h).2
    have hcount := stop_count pass d J hrange
    rw [← upSet_card (B := B) (Z := Z) hreg]
    refine hcount.trans ?_
    have t1 : ∑ k ∈ Finset.range (2^d),
        (if J = 0 ∨ pass d k then ((inWindow s (left d k) (width d)).card:ℝ) else 0) ≤ V₁ X := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk := Finset.mem_range.mp hk
      by_cases hrel : Rel f W d k
      · rw [ite_eq_left hrel]
        split_ifs with h1
        · have := hX 0 k (Nat.zero_le _) hk B hB (h1.imp Eq.symm (hpass hk))
          refine ((upSet_window _ _ _).trans this).trans_eq ?_
          unfold c; simp
        · exact mul_nonneg hT.le (k0 0 k X)
      · rw [ite_eq_right hrel, upSet_empty hnear hreg hdT le_rfl hrel (ioc_width d k).le]
        simp
    let φb (p q : ℕ) := if Rel f W (d+p) q then phi (level' f d p q)*cellInt f h (d+p) q else 0
    have child (p q i : ℕ) (hp : p < J) (hi : i < 2^(d+p+1)) (hiq : i/2 = q) :
        (if ¬ pass (d+p) q ∧ (p+1 = J ∨ pass (d+p+1) i) then
          ((inWindow s (left (d+p+1) i) (width (d+p+1))).card:ℝ) else 0) ≤
          (if Rel f W (d+p) q then c p*S p q i X else 0) + A*T*(n*φb p q) := by
      have hsub : Ioc (left (d+p+1) i) (left (d+p+1) i + width (d+p+1)) ⊆
          Ioc (left (d+p) q) (right (d+p) q) := by
        rw [ioc_width, ← hiq]
        exact Ioc_subset_Ioc (parent_left (d+p) i) (parent_right _ _)
      unfold φb
      by_cases hrel : Rel f W (d+p) q
      · rw [ite_eq_left hrel, ite_eq_left hrel]
        split_ifs with h1
        · have h2 := (upSet_window Z _ _).trans (hX (p+1) i hp hi B hB (h1.2.imp id (hpass hi)))
          have h3 := mul_le_mul_of_nonneg_right (hcs p) (k0 (p+1) i X)
          refine (h2.trans h3).trans ((share_small hT hA hA1 (k0 _ _ X) (hb0 (d+p) q)
            (hD.cellMin_nonneg _ _) (fun h4 => h1.1 ((hdef _ _).mpr h4))).trans_eq ?_)
          unfold b S c; ring
        · have h2 : 0 ≤ level' f d p q := mul_nonneg (hD.cellMin_nonneg _ _) (Real.sqrt_nonneg _)
          have h3 := phi_nonneg h2
          have h4 := hS0 p q i X
          have := hc0 p
          have := cellInt_nonneg hD.cont hh0 (d+p) q
          positivity
      · rw [ite_eq_right hrel, ite_eq_right hrel, upSet_empty hnear hreg hdT
          (Nat.le_add_right d p) hrel hsub]
        simp
    have t2 := Finset.sum_le_sum (s := Finset.range J) fun p hp =>
      Finset.sum_le_sum (s := Finset.range (2^(d+p))) fun q hq => by
        have hp := Finset.mem_range.mp hp
        have hq := Finset.mem_range.mp hq
        exact add_le_add (child p q (2*q) hp (by rw [pow_succ]; omega) (by omega))
          (child p q (2*q+1) hp (by rw [pow_succ]; omega) (by omega))
    refine (add_le_add t1 t2).trans ?_
    have e3 : ∀ p q, ((if Rel f W (d+p) q then c p*S p q (2*q) X else 0) + A*T*(n*φb p q)) +
        ((if Rel f W (d+p) q then c p*S p q (2*q+1) X else 0) + A*T*(n*φb p q)) =
        (if Rel f W (d+p) q then c p*(S p q (2*q) X + S p q (2*q+1) X) else 0) +
          2*A*T*n*φb p q := fun p q => by split_ifs <;> ring
    simp_rw [e3, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h5 := mul_le_mul_of_nonneg_left (rel_tree hD hW hhi hh0 d J)
      (by positivity : 0 ≤ 2*A*T*n)
    have h6 : (∫ x in Ioc 0 1 ∩ Pos f W, h x) ≤ ∫ x in Ioc 0 1 ∩ W, h x :=
      setIntegral_mono_set (hhi.mono_set inter_subset_left) (ae_of_all _ hh0)
        (ae_of_all _ fun x hx => ⟨hx.1, hx.2.1⟩)
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 24*A*T*n)
    change V₁ X + (V₂ X + 2*A*T*n*∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), φb p q) ≤
      V₁ X + V₂ X + 24*A*T*(n*∫ x in Ioc 0 1 ∩ W, h x)
    linarith

end OracleCount.SharpCount
