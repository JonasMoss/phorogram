module

public import CountGap.Defs
public import HaarRisk.GaussianClock
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic

/-! # The counting bound for real knots

`MeshGap κ K` is the bound for finite families on a mesh. `family_gap` is the same bound for
countable families of real knots and any Brownian motion on [0,h]. The knots are rounded down to
a mesh of r cells and r tends to infinity. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open SharpRisk SharpCount SharpCount.Mesh HaarRisk

/-- The counting bound on a mesh, with constants κ and K. -/
def MeshGap (κ K : ℝ) : Prop := ∀ A L : ℝ, 1 ≤ A → 1 ≤ L → ∃ δ₀ : ℝ, 0 < δ₀ ∧
  ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ m : ℕ, 1 ≤ m*δ → m*δ ≤ L →
  ∀ (𝒯 : Finset (Finset ℕ)) (h𝒯 : 𝒯.Nonempty), (∀ T ∈ 𝒯, T ⊆ Finset.Ioo 0 m) →
  (∀ N : ℕ, ((𝒯.filter fun T => T.card = N).card : ℝ) ≤ A^N) →
  (sharpC + κ/A^2) * (m*δ) - K ≤
    ∫ x, 𝒯.inf' h𝒯 (fun T => tot (cst δ (path δ x)) (insert 0 (insert m T)) 0 m) ∂gaussLaw

/-- Cost of one bin from a to b for the path B. -/
def binCost (B : ℝ → ℝ) (a b : ℝ) : ℝ := (b-a)^3/12 + (B b - B a)^2/(b-a)

/-- Cost of the partition of [a,e] with the knots of a list. -/
def listCost (B : ℝ → ℝ) (e : ℝ) : ℝ → List ℝ → ℝ
  | a, [] => binCost B a e
  | a, b :: l => binCost B a b + listCost B e b l

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ} {A' : ℝ → ℝ} {h : ℝ}

theorem binCost_nonneg (B : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) : 0 ≤ binCost B a b := by
  have := sub_nonneg.2 hab
  unfold binCost; positivity

theorem listCost_nonneg (B : ℝ → ℝ) {e a : ℝ} {l : List ℝ} (hl : (a :: l).Pairwise (· < ·))
    (he : ∀ t ∈ a :: l, t < e) : 0 ≤ listCost B e a l := by
  induction l generalizing a with
  | nil => exact binCost_nonneg B (he a (by simp)).le
  | cons b l ih =>
    have h1 := List.pairwise_cons.1 hl
    exact add_nonneg (binCost_nonneg B (h1.1 b (by simp)).le)
      (ih h1.2 fun t ht => he t (List.mem_cons_of_mem _ ht))

theorem listCost_integrable (hX : GaussianClock μ X A') (e a : ℝ) (l : List ℝ) :
    Integrable (fun ω => listCost (X · ω) e a l) μ := by
  have := hX.gaussian.isProbabilityMeasure
  have key (a b : ℝ) : Integrable (fun ω => binCost (X · ω) a b) μ :=
    (integrable_const _).add ((hX.integrable_sq a b).div_const _)
  induction l generalizing a with
  | nil => exact key a e
  | cons b l ih => exact (key a b).add (ih b)

/-! ### Convergence in mean -/

private theorem squeeze_eta {f e : ℕ → ℝ} {v : ℝ} (hf : ∀ n, 0 ≤ f n) (hv : 0 ≤ v)
    (he : Tendsto e atTop (𝓝 0)) (hb : ∀ η > 0, ∀ n, f n ≤ (1+1/η) * e n + η*v) :
    Tendsto f atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : 0 < ε/(2*(v+1)) := by positivity
  have h2 := (he.const_mul (1+1/(ε/(2*(v+1))))).eventually
    (gt_mem_nhds (show _ < ε/2 by rw [mul_zero]; positivity))
  filter_upwards [h2] with n hn
  have h3 : ε/(2*(v+1))*v ≤ ε/2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf n)]
  linarith [hb _ h1 n]

private theorem sq_near {η : ℝ} (hη : 0 < η) (u v : ℝ) :
    |u^2 - v^2| ≤ (1+1/η) * (u-v)^2 + η*v^2 := by
  have h1 : 0 ≤ ((u-v) - η*v)^2/η := by positivity
  have h2 : 0 ≤ ((u-v) + η*v)^2/η := by positivity
  have e1 : ((u-v) - η*v)^2/η = 1/η*(u-v)^2 - 2*v*(u-v) + η*v^2 := by field_simp; ring
  have e2 : ((u-v) + η*v)^2/η = 1/η*(u-v)^2 + 2*v*(u-v) + η*v^2 := by field_simp; ring
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u-v), sq_nonneg v]

section
variable (hX : GaussianClock μ X A') (hA : ∀ t ∈ Icc 0 h, A' t = t)
include hX hA

private theorem second_abs {s t : ℝ} (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 h) :
    ∫ ω, (X t ω - X s ω)^2 ∂μ = |t-s| := by
  rcases le_total s t with h1 | h1
  · rw [hX.second h1, hA t ht, hA s hs, abs_of_nonneg (sub_nonneg.2 h1)]
  · have h2 := hX.second h1
    rw [hA t ht, hA s hs] at h2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1), ← h2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)

/-- The squared increment is continuous in mean. -/
private theorem sq_tendsto {u v : ℕ → ℝ} {a b : ℝ} (hu : ∀ n, u n ∈ Icc 0 h)
    (hv : ∀ n, v n ∈ Icc 0 h) (ha : a ∈ Icc 0 h) (hb : b ∈ Icc 0 h)
    (tu : Tendsto u atTop (𝓝 a)) (tv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => ∫ ω, |(X (v n) ω - X (u n) ω)^2 - (X b ω - X a ω)^2| ∂μ) atTop (𝓝 0) := by
  have t1 : Tendsto (fun n => 2*|v n - b| + 2*|u n - a|) atTop (𝓝 0) := by
    simpa using ((tv.sub_const b).abs.const_mul 2).add ((tu.sub_const a).abs.const_mul 2)
  refine squeeze_eta (fun n => integral_nonneg fun _ => abs_nonneg _) (abs_nonneg (b-a)) t1
    fun η hη n => ?_
  have i1 := ((hX.integrable_sq b (v n)).const_mul 2).add ((hX.integrable_sq a (u n)).const_mul 2)
  have i2 := (i1.const_mul (1+1/η)).add ((hX.integrable_sq a b).const_mul η)
  refine (integral_mono ((hX.integrable_sq _ _).sub (hX.integrable_sq _ _)).abs i2
    fun ω => ?_).trans_eq ?_
  · refine (sq_near hη _ _).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg ((X (v n) ω - X b ω) + (X (u n) ω - X a ω))]
  · rw [integral_add' (i1.const_mul _) ((hX.integrable_sq a b).const_mul η), integral_const_mul,
      integral_const_mul, integral_add' ((hX.integrable_sq b (v n)).const_mul 2)
      ((hX.integrable_sq a (u n)).const_mul 2), integral_const_mul, integral_const_mul,
      second_abs hX hA hb (hv n), second_abs hX hA ha (hu n), second_abs hX hA ha hb]

private theorem bin_tendsto {u v : ℕ → ℝ} {a b : ℝ} (hu : ∀ n, u n ∈ Icc 0 h)
    (hv : ∀ n, v n ∈ Icc 0 h) (ha : a ∈ Icc 0 h) (hb : b ∈ Icc 0 h) (hab : a < b)
    (tu : Tendsto u atTop (𝓝 a)) (tv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => ∫ ω, |binCost (X · ω) (u n) (v n) - binCost (X · ω) a b| ∂μ)
      atTop (𝓝 0) := by
  have := hX.gaussian.isProbabilityMeasure
  have hw := tv.sub tu
  have h1 : Tendsto (fun n => |(v n - u n)^3/12 - (b-a)^3/12|) atTop (𝓝 0) := by
    have := (((hw.pow 3).div_const 12).sub_const ((b-a)^3/12)).abs
    rwa [sub_self, abs_zero] at this
  have hc := hw.inv₀ (sub_pos.2 hab).ne'
  have h2 : Tendsto (fun n => |(v n - u n)⁻¹ - (b-a)⁻¹| * |b-a|) atTop (𝓝 0) := by
    simpa using (hc.sub_const (b-a)⁻¹).abs.mul_const |b-a|
  have h3 := hc.abs.mul (sq_tendsto hX hA hu hv ha hb tu tv)
  have h4 := (h1.add h2).add h3
  rw [mul_zero, add_zero, add_zero] at h4
  refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) h4
  have i1 : Integrable (fun _ : Ω => |(v n - u n)^3/12 - (b-a)^3/12|) μ := integrable_const _
  have i2 := (hX.integrable_sq a b).const_mul |(v n - u n)⁻¹ - (b-a)⁻¹|
  have i3 := (((hX.integrable_sq (u n) (v n)).sub (hX.integrable_sq a b)).abs).const_mul
    |(v n - u n)⁻¹|
  have ib (a b : ℝ) : Integrable (fun ω => binCost (X · ω) a b) μ := listCost_integrable hX b a []
  refine (integral_mono ((ib _ _).sub (ib _ _)).abs ((i1.add i2).add i3) fun ω => ?_).trans_eq ?_
  · simp only [Pi.add_apply, Pi.sub_apply, ← abs_mul]
    set U := (X (v n) ω - X (u n) ω)^2
    have hV : 0 ≤ (X b ω - X a ω)^2 := sq_nonneg _
    set V := (X b ω - X a ω)^2
    rw [← abs_of_nonneg hV, ← abs_mul, abs_of_nonneg hV,
      show binCost (X · ω) (u n) (v n) - binCost (X · ω) a b = ((v n - u n)^3/12 - (b-a)^3/12) +
        ((v n - u n)⁻¹ - (b-a)⁻¹)*V + (v n - u n)⁻¹*(U-V) by
          unfold binCost; simp only [div_eq_mul_inv]; ring]
    exact abs_add_three _ _ _
  · rw [integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, second_abs hX hA ha hb]
    rfl

/-- The cost of a list is continuous in mean. -/
private theorem list_tendsto {ρ : ℕ → ℝ → ℝ} (hρ : ∀ n, ∀ t ∈ Icc 0 h, ρ n t ∈ Icc 0 h)
    (tρ : ∀ t ∈ Icc 0 h, Tendsto (ρ · t) atTop (𝓝 t)) {a : ℝ} {l : List ℝ}
    (h0 : 0 ≤ a) (hl : (a :: l).Pairwise (· < ·)) (he : ∀ t ∈ a :: l, t < h) :
    Tendsto (fun n => ∫ ω, |listCost (X · ω) (ρ n h) (ρ n a) (l.map (ρ n)) -
      listCost (X · ω) h a l| ∂μ) atTop (𝓝 0) := by
  have ha := he a (by simp)
  have mh : h ∈ Icc 0 h := ⟨h0.trans ha.le, le_rfl⟩
  have ma : a ∈ Icc 0 h := ⟨h0, ha.le⟩
  induction l generalizing a with
  | nil => exact bin_tendsto hX hA (hρ · a ma) (hρ · h mh) ma mh ha (tρ a ma) (tρ h mh)
  | cons b l ih =>
    have h1 := List.pairwise_cons.1 hl
    have hab := h1.1 b (by simp)
    have hb := he b (by simp)
    have mb : b ∈ Icc 0 h := ⟨h0.trans hab.le, hb.le⟩
    have t1 := bin_tendsto hX hA (hρ · a ma) (hρ · b mb) ma mb hab (tρ a ma) (tρ b mb)
    have t2 := t1.add (ih mb.1 h1.2 (fun t ht => he t (List.mem_cons_of_mem _ ht)) hb mb)
    rw [add_zero] at t2
    refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) t2
    have i1 (x y : ℝ) (x' y' : ℝ) := ((listCost_integrable hX y x []).sub
      (listCost_integrable hX y' x' [])).abs
    have i2 := ((listCost_integrable hX (ρ n h) (ρ n b) (l.map (ρ n))).sub
      (listCost_integrable hX h b l)).abs
    have i3 := ((listCost_integrable hX (ρ n h) (ρ n a) ((b :: l).map (ρ n))).sub
      (listCost_integrable hX h a (b :: l))).abs
    refine (integral_mono i3 ((i1 _ _ _ _).add i2) fun ω => ?_).trans_eq
      (integral_add (i1 _ _ _ _) i2)
    simp only [Pi.add_apply, Pi.sub_apply, List.map_cons, listCost]
    rw [add_sub_add_comm]
    exact abs_add_le _ _

end

/-! ### The mesh -/

/-- The cost of a list of mesh points is the total cost of the partition. -/
private theorem tot_list {δ : ℝ} (hδ : 0 < δ) (B : ℝ → ℝ) {p q : ℕ} {l : List ℕ}
    (hl : (p :: l).Pairwise (· < ·)) (hq : ∀ k ∈ p :: l, k < q) :
    tot (cst δ fun j => B (j*δ)) (insert p (insert q l.toFinset)) p q =
      listCost B (q*δ) (p*δ) (l.map fun k : ℕ => (k:ℝ)*δ) := by
  have key {i j : ℕ} (h1 : i < j) :
      stepOf (cst δ fun j => B (j*δ)) i j = binCost B (i*δ) (j*δ) := by
    rw [stepOf_cst hδ h1, wid, binCost, sub_mul, add_comm]
  induction l generalizing p with
  | nil =>
    have h1 := hq p (by simp)
    rw [tot_bin (by simp) (by simp) fun k hk h2 => ?_, key h1]
    · rfl
    · simp only [List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hk
      omega
  | cons k l ih =>
    have h1 := List.pairwise_cons.1 hl
    have hk := h1.1 k (by simp)
    have h2 := List.pairwise_cons.1 h1.2
    have hq' : ∀ j ∈ k :: l, j < q := fun j hj => hq j (List.mem_cons_of_mem _ hj)
    have hkq := hq' k (by simp)
    rw [tot_add _ _ hk.le hkq.le, tot_bin (by simp) (by simp) fun j hj h3 => ?_, key hk,
      tot_congr (π' := insert k (insert q l.toFinset)) (by simp) (by simp) (fun j h3 _ => ?_)
        hkq.le, ih h1.2 hq']
    · rfl
    · simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro (h4 | h4 | h4 | h4)
        · omega
        all_goals simp [h4]
      · rintro (h4 | h4 | h4) <;> simp [h4]
    · simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hj
      rcases hj with h4 | h4 | h4 | h4
      · omega
      · omega
      · omega
      · exact (h2.1 j h4).le

/-- Totals depend on the increments only. -/
private theorem tot_inc {δ : ℝ} {W W' : ℕ → ℝ} {m : ℕ} {π : Finset ℕ} (hm : m ∈ π)
    (hW : ∀ i ≤ m, W i - W 0 = W' i - W' 0) : tot (cst δ W) π 0 m = tot (cst δ W') π 0 m := by
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx := (Finset.mem_Ico.1 hx).2
  have h1 := hW _ (hi_le hm hx)
  have h2 := hW _ ((lo_le π x).trans hx.le)
  rw [cst, cst, slp, slp, show W (hi π x) - W (lo π x) = W' (hi π x) - W' (lo π x) by linarith]

/-- A finite sequence, continued by zeros. -/
private def pad {m : ℕ} (v : Fin m → ℝ) (l : ℕ) : ℝ := if hl : l < m then v ⟨l, hl⟩ else 0

/-- The normalized increments over the cells of a mesh are independent and standard normal. -/
private theorem cells_law (hX : GaussianClock μ X A') (hA : ∀ t ∈ Icc 0 h, A' t = t) {δ : ℝ}
    (hδ : 0 < δ) {m : ℕ} (hm : m*δ ≤ h) :
    μ.map (fun ω (l : Fin m) => (√δ)⁻¹ * (X (((l:ℕ)+1)*δ) ω - X ((l:ℕ)*δ) ω)) =
      Measure.pi fun _ => gaussianReal 0 1 := by
  have := hX.gaussian.isProbabilityMeasure
  let Y := fun (l : Fin m) => X (((l:ℕ)+1)*δ) - X ((l:ℕ)*δ)
  let Z := fun (l : Fin m) (ω : Ω) => (√δ)⁻¹ * (X (((l:ℕ)+1)*δ) ω - X ((l:ℕ)*δ) ω)
  have hG : IsGaussianProcess Y μ := hX.gaussian.of_isGaussianProcess fun l =>
    ⟨{((l:ℕ)+1)*δ, (l:ℕ)*δ},
      { toFun x := x ⟨((l:ℕ)+1)*δ, by simp⟩ - x ⟨(l:ℕ)*δ, by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp [mul_sub] }, by simp [Y]⟩
  have hZ : IsGaussianProcess Z μ := hG.smul fun _ => (√δ)⁻¹
  have hZm (l : Fin m) : Measurable (Z l) :=
    measurable_const.mul ((hX.measurable _).sub (hX.measurable _))
  have hs : (√δ)⁻¹ * ((√δ)⁻¹ * δ) = 1 := by
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hδ.le, inv_mul_cancel₀ hδ.ne']
  have hc (l k : Fin m) : cov[Z l, Z k; μ] = if l = k then 1 else 0 := by
    have e (l : Fin m) : Z l = fun ω => (√δ)⁻¹ * Y l ω := rfl
    have mono {i j : ℕ} (hij : i ≤ j) : (i:ℝ)*δ ≤ j*δ := by gcongr
    have mem {i : ℕ} (hi : i ≤ m) : A' (i*δ) = i*δ :=
      hA _ ⟨by positivity, (mono hi).trans hm⟩
    have m1 (l : Fin m) : A' (((l:ℕ)+1)*δ) = ((l:ℕ)+1)*δ := by
      have := mem (i := l+1) l.isLt; push_cast at this; exact this
    have m0 (l : Fin m) : A' ((l:ℕ)*δ) = (l:ℕ)*δ := mem l.isLt.le
    rw [e, e, covariance_const_mul_left, covariance_const_mul_right, hX.increment_cov]
    have s0 (l : Fin m) : ((l:ℕ):ℝ)*δ ≤ ((l:ℕ)+1)*δ := by nlinarith
    rcases lt_trichotomy l k with h1 | h1 | h1
    · have h2 : (((l:ℕ):ℝ)+1)*δ ≤ (k:ℕ)*δ := by exact_mod_cast mono (Nat.succ_le_of_lt h1)
      rw [min_eq_left (h2.trans (s0 k)), min_eq_left h2,
        min_eq_left ((s0 l).trans (h2.trans (s0 k))), min_eq_left ((s0 l).trans h2),
        ite_eq_right h1.ne]
      ring
    · subst h1
      rw [min_self, min_self, min_eq_right (s0 l), min_eq_left (s0 l), m1, m0, ite_eq_left rfl]
      linear_combination hs
    · have h2 : (((k:ℕ):ℝ)+1)*δ ≤ (l:ℕ)*δ := by exact_mod_cast mono (Nat.succ_le_of_lt h1)
      rw [min_eq_right (h2.trans (s0 l)), min_eq_right ((s0 k).trans (h2.trans (s0 l))),
        min_eq_right h2, min_eq_right ((s0 k).trans h2), ite_eq_right h1.ne']
      ring
  have hI : iIndepFun Z μ := iIndepFun_iff_finset.2 fun I =>
    (hZ.hasGaussianLaw I).iIndepFun_of_covariance_eq_zero fun i j hij =>
      (hc i j).trans (ite_eq_right fun h => hij (Subtype.ext h))
  change μ.map (fun ω l => Z l ω) = _
  rw [hI.map_fun_eq_pi_map fun l => (hZm l).aemeasurable]
  congr 1
  funext l
  have h0 : ∫ ω, Z l ω ∂μ = 0 := by
    have := hX.increment_mean ((l:ℕ)*δ) (((l:ℕ)+1)*δ)
    change ∫ ω, (√δ)⁻¹ * (X (((l:ℕ)+1)*δ) - X ((l:ℕ)*δ)) ω ∂μ = 0
    rw [integral_const_mul, this, mul_zero]
  rw [(hZ.hasGaussianLaw_eval l).map_eq_gaussianReal, h0,
    ← covariance_self (hZm l).aemeasurable, hc l l, ite_eq_left rfl, Real.toNNReal_one]

/-- The path of the clock at the mesh points has the law of `path`. -/
private theorem mesh_law (hX : GaussianClock μ X A') (hA : ∀ t ∈ Icc 0 h, A' t = t) {δ : ℝ}
    (hδ : 0 < δ) {m : ℕ} (hm : m*δ ≤ h) (𝒯 : Finset (Finset ℕ)) (h𝒯 : 𝒯.Nonempty) :
    ∫ x, 𝒯.inf' h𝒯 (fun T => tot (cst δ (path δ x)) (insert 0 (insert m T)) 0 m) ∂gaussLaw =
      ∫ ω, 𝒯.inf' h𝒯 (fun T => tot (cst δ fun j => X (j*δ) ω) (insert 0 (insert m T)) 0 m) ∂μ := by
  let F := fun v : Fin m → ℝ =>
    𝒯.inf' h𝒯 (fun T => tot (cst δ (path δ (pad v))) (insert 0 (insert m T)) 0 m)
  have hp : Continuous (pad (m := m)) := continuous_pi fun l => by
    unfold pad; split_ifs <;> fun_prop
  have hF : Continuous F := Continuous.finset_inf'_apply _ fun T _ =>
    continuous_finsetSum _ fun x _ => (cst_continuous δ _ _ x).comp ((path_cont δ).comp hp)
  have hZ : Measurable fun ω (l : Fin m) => (√δ)⁻¹ * (X (((l:ℕ)+1)*δ) ω - X ((l:ℕ)*δ) ω) :=
    Measurable.of_eval fun l => measurable_const.mul ((hX.measurable _).sub (hX.measurable _))
  have key {W W' : ℕ → ℝ} (hW : ∀ i ≤ m, W i - W 0 = W' i - W' 0) :
      𝒯.inf' h𝒯 (fun T => tot (cst δ W) (insert 0 (insert m T)) 0 m) =
        𝒯.inf' h𝒯 (fun T => tot (cst δ W') (insert 0 (insert m T)) 0 m) :=
    Finset.inf'_congr _ rfl fun T _ => tot_inc (by simp) hW
  have h1 : ∫ v, F v ∂gaussLaw.map (fun g (i : Fin m) => g i) =
      ∫ v, F v ∂μ.map (fun ω (l : Fin m) => (√δ)⁻¹ * (X (((l:ℕ)+1)*δ) ω - X ((l:ℕ)*δ) ω)) := by
    rw [gaussLaw_fin, cells_law hX hA hδ hm]
  rw [integral_map (Measurable.of_eval fun i => measurable_pi_apply _).aemeasurable
      hF.aestronglyMeasurable,
    integral_map hZ.aemeasurable hF.aestronglyMeasurable] at h1
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun g => key fun i hi => ?_))
    (h1.trans (integral_congr_ae (ae_of_all _ fun ω => key fun i hi => ?_)))
  · have e : path δ (pad fun l : Fin m => g l) i = path δ g i := by
      unfold path
      congr 1
      exact Finset.sum_congr rfl fun l hl =>
        dite_eq_left ((Finset.mem_range.1 hl).trans_le hi)
    rw [e]; simp [path]
  · have hs := (Real.sqrt_pos.2 hδ).ne'
    have e : path δ (pad fun l : Fin m => (√δ)⁻¹ * (X (((l:ℕ)+1)*δ) ω - X ((l:ℕ)*δ) ω)) i =
        X (i*δ) ω - X 0 ω := by
      have h2 := Finset.sum_range_sub (fun l : ℕ => X (l*δ) ω) i
      simp only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] at h2
      rw [← h2, path, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [pad, dite_eq_left ((Finset.mem_range.1 hl).trans_le hi), mul_inv_cancel_left₀ hs]
    rw [e]; simp [path]

/-! ### Rounding -/

/-- The cell of t on the mesh with r cells of width h/r. -/
private def cell (h : ℝ) (r : ℕ) (t : ℝ) : ℕ := ⌊t/h*r⌋₊

/-- The left end of the cell of t. -/
private def rnd (h : ℝ) (r : ℕ) (t : ℝ) : ℝ := cell h r t * (h/r)

private theorem rnd_mem (hh : 0 < h) (r : ℕ) {t : ℝ} (ht : t ∈ Icc 0 h) : rnd h r t ∈ Icc 0 h := by
  refine ⟨by unfold rnd; positivity, ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa [rnd] using hh.le
  have hr' : (0:ℝ) < r := Nat.cast_pos.2 hr
  have h1 : (cell h r t : ℝ) ≤ t/h*r := Nat.floor_le (by have := ht.1; positivity)
  have h2 : t/h*r*(h/r) = t := by field_simp
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (h2.trans_le ht.2)

private theorem rnd_tendsto (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc 0 h) :
    Tendsto (rnd h · t) atTop (𝓝 t) := by
  have h1 := ((tendsto_nat_floor_mul_div_atTop (R := ℝ) (div_nonneg ht.1 hh.le)).comp
    tendsto_natCast_atTop_atTop).mul_const h
  rw [div_mul_cancel₀ _ hh.ne'] at h1
  refine h1.congr fun r => ?_
  simp only [Function.comp_apply, rnd, cell]
  ring

private theorem rnd_strict (hh : 0 < h) (Q : Finset ℝ) (hQ : ∀ t ∈ Q, t ∈ Icc 0 h) :
    ∀ᶠ r in atTop, ∀ a ∈ Q, ∀ b ∈ Q, a < b → cell h r a < cell h r b := by
  simp only [Filter.eventually_all_finset]
  intro a ha b hb
  by_cases hab : a < b
  · filter_upwards [(rnd_tendsto hh (hQ a ha)).eventually_lt (rnd_tendsto hh (hQ b hb)) hab]
      with r hr _
    exact Nat.cast_lt.1 (lt_of_mul_lt_mul_right hr (by positivity))
  · exact Eventually.of_forall fun _ h => absurd h hab

variable {ι : Type*} {T : ι → List ℝ} {κ K A : ℝ}

/-- The bound for the rounded family. -/
private theorem rounded (hm : MeshGap κ K) (hX : GaussianClock μ X A')
    (hA' : ∀ t ∈ Icc 0 h, A' t = t) (hh : 1 ≤ h) (hA : 1 ≤ A)
    (hs : ∀ i, (T i).Pairwise (· < ·)) (hT : ∀ i, ∀ t ∈ T i, t ∈ Ioo 0 h) (s : Finset ι)
    (hne : s.Nonempty) (hc : ∀ N : ℕ, ((s.filter fun i => (T i).length = N).card : ℝ) ≤ A^N) :
    ∀ᶠ r in atTop, (sharpC + κ/A^2) * h - K ≤ ∫ ω, s.inf' hne (fun i =>
      listCost (X · ω) (rnd h r h) (rnd h r 0) ((T i).map (rnd h r))) ∂μ := by
  classical
  have hh0 : 0 < h := by linarith
  obtain ⟨δ₀, hδ₀, hg⟩ := hm A h hA hh
  let Q : Finset ℝ := insert 0 (insert h (s.biUnion fun i => (T i).toFinset))
  have hQ : ∀ t ∈ Q, t ∈ Icc 0 h := by
    intro t ht
    simp only [Q, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset] at ht
    rcases ht with rfl | rfl | ⟨i, -, hi⟩
    · exact ⟨le_rfl, hh0.le⟩
    · exact ⟨hh0.le, le_rfl⟩
    · exact Ioo_subset_Icc_self (hT i t hi)
  have ht : Tendsto (fun r : ℕ => h/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [rnd_strict hh0 Q hQ, eventually_gt_atTop 0,
    ht.eventually (ge_mem_nhds hδ₀)] with r h1 hr h2
  have hr' : (0:ℝ) < r := Nat.cast_pos.2 hr
  have hδ : 0 < h/r := by positivity
  have hrh : r*(h/r) = h := by field_simp
  have c0 : cell h r 0 = 0 := by simp [cell]
  have ch : cell h r h = r := by simp [cell, hh0.ne']
  have m0 : (0:ℝ) ∈ Q := by simp [Q]
  have mh : h ∈ Q := by simp [Q]
  have mT {i : ι} (hi : i ∈ s) {t : ℝ} (ht : t ∈ T i) : t ∈ Q := by
    simp only [Q, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset]
    exact .inr (.inr ⟨i, hi, ht⟩)
  have h3 {i : ι} (hi : i ∈ s) {k : ℕ} (hk : k ∈ (T i).map (cell h r)) : 0 < k ∧ k < r := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hk
    have a1 := h1 _ m0 _ (mT hi ht) (hT i t ht).1
    have a2 := h1 _ (mT hi ht) _ mh (hT i t ht).2
    rw [c0] at a1
    rw [ch] at a2
    exact ⟨a1, a2⟩
  have h4 {i : ι} (hi : i ∈ s) : ((T i).map (cell h r)).Pairwise (· < ·) :=
    List.pairwise_map.2 ((hs i).imp_of_mem fun ha hb hab => h1 _ (mT hi ha) _ (mT hi hb) hab)
  let c := fun i => ((T i).map (cell h r)).toFinset
  have h5 {i : ι} (hi : i ∈ s) : (c i).card = (T i).length :=
    (List.toFinset_card_of_nodup ((h4 hi).imp ne_of_lt)).trans (List.length_map _)
  have h6 := hg (h/r) hδ h2 r (hrh.symm ▸ hh) hrh.le (s.image c) (hne.image c) (fun U hU => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hU
    exact fun k hk => Finset.mem_Ioo.2 (h3 hi (List.mem_toFinset.1 hk))) fun N => by
    refine le_trans (Nat.cast_le.2 ?_) (hc N)
    refine (Finset.card_le_card fun U hU => ?_).trans (Finset.card_image_le (f := c))
    obtain ⟨hU, hN⟩ := Finset.mem_filter.1 hU
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hU
    exact Finset.mem_image_of_mem c (Finset.mem_filter.2 ⟨hi, (h5 hi).symm.trans hN⟩)
  rw [hrh, mesh_law hX hA' hδ hrh.le] at h6
  refine h6.trans_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))
  simp only [Finset.inf'_image]
  refine Finset.inf'_congr _ rfl fun i hi => ?_
  have h7 := tot_list hδ (X · ω) (p := 0) (q := r) (l := (T i).map (cell h r))
    (List.pairwise_cons.2 ⟨fun k hk => (h3 hi hk).1, h4 hi⟩) fun k hk => by
      rcases List.mem_cons.1 hk with rfl | hk
      · exact hr
      · exact (h3 hi hk).2
  rw [Function.comp_apply, h7, rnd, rnd, c0, ch, List.map_map]
  rfl

private theorem inf_near {s : Finset ι} (hs : s.Nonempty) (f g : ι → ℝ) :
    s.inf' hs f ≤ s.inf' hs g + ∑ i ∈ s, |f i - g i| := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' hs g
  have h1 := Finset.inf'_le f hi
  have h2 := Finset.single_le_sum (f := fun i => |f i - g i|) (fun _ _ => abs_nonneg _) hi
  have h3 := le_abs_self (f i - g i)
  linarith

private theorem inf_integrable {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i, Integrable (f i) μ) : Integrable (fun ω => s.inf' hs (f · ω)) μ := by
  have h := Finset.inf'_induction (p := fun g : Ω → ℝ => Integrable g μ) hs f
    (fun _ h1 _ h2 => h1.inf h2) fun i _ => hf i
  exact h.congr (ae_of_all _ fun ω => Finset.inf'_apply hs f ω)

/-- The bound for finite families. -/
private theorem finite_gap (hm : MeshGap κ K) (hX : GaussianClock μ X A')
    (hA' : ∀ t ∈ Icc 0 h, A' t = t) (hh : 1 ≤ h) (hA : 1 ≤ A)
    (hs : ∀ i, (T i).Pairwise (· < ·)) (hT : ∀ i, ∀ t ∈ T i, t ∈ Ioo 0 h) (s : Finset ι)
    (hne : s.Nonempty) (hc : ∀ N : ℕ, ((s.filter fun i => (T i).length = N).card : ℝ) ≤ A^N) :
    (sharpC + κ/A^2) * h - K ≤ ∫ ω, s.inf' hne (fun i => listCost (X · ω) h 0 (T i)) ∂μ := by
  have hh0 : 0 < h := by linarith
  have h1 : Tendsto (fun r : ℕ => ∑ i ∈ s, ∫ ω, |listCost (X · ω) (rnd h r h) (rnd h r 0)
      ((T i).map (rnd h r)) - listCost (X · ω) h 0 (T i)| ∂μ) atTop (𝓝 0) := by
    refine (tendsto_finsetSum s fun i _ => list_tendsto hX hA' (fun r _ => rnd_mem hh0 r)
      (fun _ => rnd_tendsto hh0) le_rfl (List.pairwise_cons.2 ⟨fun t ht => (hT i t ht).1, hs i⟩)
      fun t ht => ?_).trans_eq (by rw [Finset.sum_const_zero])
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hh0
    · exact (hT i t ht).2
  have h2 := h1.const_add (∫ ω, s.inf' hne (fun i => listCost (X · ω) h 0 (T i)) ∂μ)
  rw [add_zero] at h2
  refine ge_of_tendsto h2 ?_
  filter_upwards [rounded hm hX hA' hh hA hs hT s hne hc] with r hr
  have i1 (i : ι) := listCost_integrable hX (rnd h r h) (rnd h r 0) ((T i).map (rnd h r))
  have i2 (i : ι) := listCost_integrable hX h 0 (T i)
  have i3 (i : ι) := ((i1 i).sub (i2 i)).abs
  refine hr.trans ((integral_mono (inf_integrable hne i1) ((inf_integrable hne i2).add
    (integrable_finsetSum s fun i _ => i3 i)) fun ω => inf_near hne _ _).trans_eq ?_)
  rw [integral_add' (inf_integrable hne i2) (integrable_finsetSum s fun i _ => i3 i),
    integral_finsetSum _ fun i _ => i3 i]
  rfl

/-- The counting bound for real knots. X is a Brownian motion on [0,h] and T a countable family of
strictly increasing lists in (0,h), with at most A^N lists of length N. -/
theorem family_gap [Countable ι] [Nonempty ι] (hm : MeshGap κ K) (hX : GaussianClock μ X A')
    (hA' : ∀ t ∈ Icc 0 h, A' t = t) (hh : 1 ≤ h) (hA : 1 ≤ A)
    (hs : ∀ i, (T i).Pairwise (· < ·)) (hT : ∀ i, ∀ t ∈ T i, t ∈ Ioo 0 h)
    (hc : ∀ (s : Finset ι) (N : ℕ), ((s.filter fun i => (T i).length = N).card : ℝ) ≤ A^N) :
    (sharpC + κ/A^2) * h - K ≤ ∫ ω, ⨅ i, listCost (X · ω) h 0 (T i) ∂μ := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hh0 : 0 < h := by linarith
  let c := fun i ω => listCost (X · ω) h 0 (T i)
  have hc0 (i : ι) (ω : Ω) : 0 ≤ c i ω := listCost_nonneg _
    (List.pairwise_cons.2 ⟨fun t ht => (hT i t ht).1, hs i⟩) fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hh0
      · exact (hT i t ht).2
  let s := fun n => (Finset.range (n+1)).image e
  have hn (n : ℕ) : (s n).Nonempty := (Finset.nonempty_range_add_one).image e
  have hi (n : ℕ) : Integrable (fun ω => (s n).inf' (hn n) (c · ω)) μ :=
    inf_integrable (hn n) fun i => listCost_integrable hX h 0 (T i)
  have hp (n : ℕ) (ω : Ω) : 0 ≤ (s n).inf' (hn n) (c · ω) := Finset.le_inf' _ _ fun i _ => hc0 i ω
  have hl : Tendsto (fun n => ∫ ω, (s n).inf' (hn n) (c · ω) ∂μ) atTop
      (𝓝 (∫ ω, ⨅ i, c i ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (c (e 0))
      (fun n => (hi n).aestronglyMeasurable) (listCost_integrable hX h 0 (T (e 0)))
      (fun n => ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_of_nonneg (hp n ω)]
      exact Finset.inf'_le (c · ω) (Finset.mem_image_of_mem e (by simp))
    · have hb : BddBelow (range (c · ω)) := ⟨0, forall_mem_range.2 fun i => hc0 i ω⟩
      refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
        (Finset.le_inf' _ _ fun i _ => ciInf_le hb i), fun a ha => ?_⟩
      obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt ha
      obtain ⟨k, rfl⟩ := he i
      filter_upwards [eventually_ge_atTop k] with n hn
      exact (Finset.inf'_le (c · ω) (Finset.mem_image_of_mem e
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))).trans_lt hi
  exact ge_of_tendsto hl (Eventually.of_forall fun n =>
    finite_gap hm hX hA' hh hA hs hT (s n) (hn n) (hc (s n)))

end OracleCount.CountGap
