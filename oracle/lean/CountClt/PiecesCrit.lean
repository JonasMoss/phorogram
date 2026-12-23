module

public import CountClt.PiecesClass
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Densities with critical points

The class `Bumpy`: positive Lipschitz densities on [0,1] with finitely many critical points. Near a
critical point x₀ the slope at t has the size |t - x₀|^α for some α > 0 (`CritAt`). Away from the
critical points every interval has a steep part of a fixed fraction of its length (`KinkedAt`). The
densities with kinks are the case without critical points (`Kinked.bumpy`). `bumpy_of_deriv`: a
positive density with two derivatives is in the class if f'' ≠ 0 at all zeros of f'. An example is
1 - cos(2πx)/2 (`bumpy_cos`). It has its maximum at its median. -/

open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open SharpRisk

variable {f g f' f'' : ℝ → ℝ} {Λ α x₀ c d x y ϑ : ℝ} {Z : Finset ℝ}

/-- f increases on [c,d], and its slope at t has the size |t - x₀|^α. -/
def PowerUp (Λ α x₀ : ℝ) (f : ℝ → ℝ) (c d : ℝ) : Prop := ∀ x y, c ≤ x → x ≤ y → y ≤ d →
  (∫ t in x..y, |t - x₀|^α)/Λ ≤ f y - f x ∧ f y - f x ≤ Λ*∫ t in x..y, |t - x₀|^α

/-- f increases or decreases on [c,d], and its slope at t has the size |t - x₀|^α. -/
def PowerOn (Λ α x₀ : ℝ) (f : ℝ → ℝ) (c d : ℝ) : Prop :=
  PowerUp Λ α x₀ f c d ∨ PowerUp Λ α x₀ (fun x => -f x) c d

/-- x₀ is a critical point of f of order α. The two sides may have the same sign. -/
def CritAt (f : ℝ → ℝ) (x₀ α : ℝ) : Prop := x₀ ∈ Icc (0:ℝ) 1 ∧ 0 < α ∧ ∃ R Λ : ℝ, 0 < R ∧ 0 < Λ ∧
  PowerOn Λ α x₀ f (max 0 (x₀-R)) x₀ ∧ PowerOn Λ α x₀ f x₀ (min 1 (x₀+R))

/-- The points of distance at least ϑ from Z. -/
def off (Z : Finset ℝ) (ϑ : ℝ) : Set ℝ := {x | ∀ z ∈ Z, ϑ ≤ |x - z|}

/-- A positive Lipschitz density on [0,1] with finitely many critical points. -/
structure Bumpy (f : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x
  lip : ∃ S : ℝ, 0 < S ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ S*(y - x)
  mass : (∫ x in (0:ℝ)..1, f x) = 1
  crit : ∃ Z : Finset ℝ, (∀ z ∈ Z, ∃ α, CritAt f z α) ∧
    ∀ ϑ : ℝ, 0 < ϑ → ∃ κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ KinkedAt f κ Λ (off Z ϑ)

/-! ### Another function with the same values on [0,1] -/

theorem PowerUp.congr (h : PowerUp Λ α x₀ f c d) (hg : ∀ x ∈ Icc c d, g x = f x) :
    PowerUp Λ α x₀ g c d := fun x y hx hxy hy => by
  rw [hg x ⟨hx, hxy.trans hy⟩, hg y ⟨hx.trans hxy, hy⟩]; exact h x y hx hxy hy

theorem PowerOn.congr (h : PowerOn Λ α x₀ f c d) (hg : ∀ x ∈ Icc c d, g x = f x) :
    PowerOn Λ α x₀ g c d :=
  h.imp (fun h => h.congr hg) fun h => h.congr fun x hx => by rw [hg x hx]

theorem CritAt.congr (h : CritAt f x₀ α) (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = f x) : CritAt g x₀ α := by
  obtain ⟨h0, hα, R, Λ, hR, hΛ, h1, h2⟩ := h
  exact ⟨h0, hα, R, Λ, hR, hΛ,
    h1.congr fun x hx => hg x ⟨(le_max_left _ _).trans hx.1, hx.2.trans h0.2⟩,
    h2.congr fun x hx => hg x ⟨h0.1.trans hx.1, hx.2.trans (min_le_left _ _)⟩⟩

theorem KinkedAt.congr {κ : ℝ} {U : Set ℝ} (h : KinkedAt f κ Λ U)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = f x) : KinkedAt g κ Λ U := fun l r h1 h2 h3 h4 => by
  obtain ⟨p, q, h5, h6, h7, h8⟩ := h l r h1 h2 h3 h4
  exact ⟨p, q, h5, h6, h7, h8.congr fun x hx =>
    hg x ⟨h1.trans (h5.trans hx.1), hx.2.trans (h6.trans h3)⟩⟩

theorem Bumpy.congr (h : Bumpy f) (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = f x) : Bumpy g where
  pos x hx := by rw [hg x hx]; exact h.pos x hx
  lip := by
    obtain ⟨S, hS, h1⟩ := h.lip
    exact ⟨S, hS, fun x y hx hxy hy => by
      rw [hg x ⟨hx, hxy.trans hy⟩, hg y ⟨hx.trans hxy, hy⟩]; exact h1 x y hx hxy hy⟩
  mass := by
    refine (intervalIntegral.integral_congr fun x hx => hg x ?_).trans h.mass
    rwa [uIcc_of_le zero_le_one] at hx
  crit := by
    obtain ⟨Z, h1, h2⟩ := h.crit
    refine ⟨Z, fun z hz => (h1 z hz).imp fun _ h => h.congr hg, fun ϑ hϑ => ?_⟩
    obtain ⟨κ, Λ, hκ, hΛ, h3⟩ := h2 ϑ hϑ
    exact ⟨κ, Λ, hκ, hΛ, h3.congr hg⟩

/-! ### First properties -/

/-- The class is a part of H¹. -/
theorem Bumpy.h1 (h : Bumpy f) : H1Density f := by
  obtain ⟨K, hK⟩ := lipOn_of h.lip
  exact h1_of_lip h.pos hK h.mass

instance {f : ℝ → ℝ} [h : Fact (Bumpy f)] : IsProbabilityMeasure (densLaw f) := h.out.h1.prob

/-- One can take a continuous f: the law and both extreme counts stay the same. -/
theorem Bumpy.exists_cont (h : Bumpy f) :
    ∃ g, Continuous g ∧ Bumpy g ∧ densLaw g = densLaw f ∧
      ∀ n : ℕ, loCount (n := n) g = loCount f ∧ hiCount (n := n) g = hiCount f := by
  obtain ⟨K, hK⟩ := lipOn_of h.lip
  obtain ⟨g, hg, he⟩ := hK.extend_real
  have h1 (x) (hx : x ∈ Icc (0:ℝ) 1) : g x = f x := (he hx).symm
  exact ⟨g, hg.continuous, h.congr h1, densLaw_congr h1, fun _ => counts_congr h1⟩

/-- A point outside of Z has a positive distance from Z. -/
theorem exists_off (hx : x ∉ Z) : ∃ ϑ : ℝ, 0 < ϑ ∧ x ∈ off Z ϑ := by
  obtain ⟨ϑ, hϑ, h⟩ := Metric.isOpen_iff.mp Z.finite_toSet.isClosed.isOpen_compl x
    (by simpa using hx)
  refine ⟨ϑ, hϑ, fun z hz => ?_⟩
  by_contra! h1
  exact h (Metric.mem_ball.mpr (by rwa [Real.dist_eq, abs_sub_comm])) (Finset.mem_coe.mpr hz)

/-- A density of the class is not uniform. -/
theorem Bumpy.not_one (h : Bumpy f) : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1 := by
  by_contra! h0
  obtain ⟨Z, -, h1⟩ := h.crit
  obtain ⟨p, hp, hpZ⟩ := (Icc_infinite (zero_lt_one (α := ℝ))).exists_notMem_finset Z
  obtain ⟨ϑ, hϑ, hp'⟩ := exists_off hpZ
  obtain ⟨κ, Λ, hκ, hΛ, h2⟩ := h1 ϑ hϑ
  obtain ⟨p, q, h2, h3, h4, h5⟩ := h2 0 1 le_rfl zero_lt_one le_rfl ⟨p, hp', hp.1, hp.2⟩
  have h6 : 0 < q - p := by linarith
  have e1 := h0 p ⟨h2, by linarith⟩
  have e2 := h0 q ⟨by linarith, h3⟩
  have h7 := div_pos h6 (one_pos.trans_le hΛ)
  rcases h5 with h5 | h5 <;>
  · have := (h5 p q le_rfl (by linarith) le_rfl).1
    simp only [e1, e2, sub_self] at this
    linarith

/-- **The densities with kinks are in the class.** -/
theorem Kinked.bumpy (h : Kinked f) : Bumpy f := by
  obtain ⟨κ, Λ, hκ, hΛ, h1⟩ := h.exists_at
  exact ⟨h.pos, h.lip, h.mass, ∅, by simp, fun _ _ => ⟨κ, Λ, hκ, hΛ, h1 _⟩⟩

/-! ### Densities with two derivatives -/

/-- Bounds for the derivative give bounds for the increments. -/
theorem deriv_between {m M : ℝ → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (h1 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hc : ContinuousOn f' (Icc 0 1)) (hm : Continuous m) (hM : Continuous M)
    (h : ∀ t ∈ Icc x y, m t ≤ f' t ∧ f' t ≤ M t) :
    (∫ t in x..y, m t) ≤ f y - f x ∧ f y - f x ≤ ∫ t in x..y, M t := by
  have hs : Icc x y ⊆ Icc 0 1 := Icc_subset_Icc hx hy
  have hi : IntervalIntegrable f' volume x y :=
    (hc.mono (by rwa [uIcc_of_le hxy])).intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    (fun t ht => ((h1 t (hs ht)).mono hs).continuousWithinAt)
    (fun t ht => (h1 t (hs (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds (hx.trans_lt ht.1) (ht.2.trans_le hy))) hi]
  exact ⟨intervalIntegral.integral_mono_on hxy (hm.intervalIntegrable _ _) hi
      fun t ht => (h t ht).1,
    intervalIntegral.integral_mono_on hxy hi (hM.intervalIntegrable _ _) fun t ht => (h t ht).2⟩

/-- The size of the derivative near x₀ gives a critical point of order one. -/
theorem powerUp_of_deriv (h1 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf' : ContinuousOn f' (Icc 0 1)) (hc : 0 ≤ c) (hd : d ≤ 1)
    (h : ∀ t ∈ Icc c d, |t - x₀|/Λ ≤ f' t ∧ f' t ≤ Λ*|t - x₀|) : PowerUp Λ 1 x₀ f c d := by
  intro x y hx hxy hy
  simp only [Real.rpow_one]
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
  exact deriv_between (hc.trans hx) hxy (hy.trans hd) h1 hf' (by fun_prop) (by fun_prop)
    fun t ht => h t ⟨hx.trans ht.1, ht.2.trans hy⟩

/-- A zero of f' with f'' ≠ 0 is a critical point of order one. -/
theorem critAt_of_deriv (h1 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf' : ContinuousOn f' (Icc 0 1)) (hx : x₀ ∈ Icc (0:ℝ) 1) {a : ℝ}
    (h2 : HasDerivWithinAt f' a (Icc 0 1) x₀) (h0 : f' x₀ = 0) (ha : a ≠ 0) : CritAt f x₀ 1 := by
  have ha' : 0 < |a| := abs_pos.mpr ha
  have h3 := (hasDerivWithinAt_iff_isLittleO.mp h2).def (half_pos ha')
  obtain ⟨R, hR, h4⟩ := Metric.mem_nhdsWithin_iff.mp h3
  -- the size of the derivative
  have near (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (htR : |t - x₀| ≤ R/2) :
      |f' t - (t - x₀)*a| ≤ |a|/2*|t - x₀| := by
    have : ‖f' t - f' x₀ - (t - x₀) • a‖ ≤ |a|/2*‖t - x₀‖ :=
      h4 ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq]; linarith), ht⟩
    simpa [h0, Real.norm_eq_abs] using this
  set Λ := 2/|a| + 2*|a|
  have hΛ : 0 < Λ := by positivity
  have size {u v : ℝ} (hu : 0 ≤ u) (h5 : |a|/2*u ≤ v) (h6 : v ≤ 3*|a|/2*u) : u/Λ ≤ v ∧ v ≤ Λ*u := by
    constructor
    · refine le_trans ?_ h5
      rw [div_le_iff₀ hΛ]
      have : |a|/2*u*Λ = u + |a|^2*u := by simp only [Λ]; field_simp
      rw [this]; nlinarith [mul_nonneg (sq_nonneg |a|) hu]
    · refine h6.trans (mul_le_mul_of_nonneg_right ?_ hu)
      have : 0 < 2/|a| := by positivity
      simp only [Λ]; linarith
  have h1' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun x => -f x) (-f' t) (Icc 0 1) t :=
    fun t ht => (h1 t ht).neg
  have left (t : ℝ) (ht : t ∈ Icc (max 0 (x₀-R/2)) x₀) :
      t ∈ Icc (0:ℝ) 1 ∧ |t - x₀| = x₀ - t ∧ |t - x₀| ≤ R/2 := by
    have h5 := (le_max_left _ _).trans ht.1
    have h6 := (le_max_right _ _).trans ht.1
    have h7 : |t - x₀| = x₀ - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
    exact ⟨⟨h5, ht.2.trans hx.2⟩, h7, by linarith⟩
  have right (t : ℝ) (ht : t ∈ Icc x₀ (min 1 (x₀+R/2))) :
      t ∈ Icc (0:ℝ) 1 ∧ |t - x₀| = t - x₀ ∧ |t - x₀| ≤ R/2 := by
    have h5 := ht.2.trans (min_le_left _ _)
    have h6 := ht.2.trans (min_le_right _ _)
    have h7 : |t - x₀| = t - x₀ := abs_of_nonneg (by linarith [ht.1])
    exact ⟨⟨hx.1.trans ht.1, h5⟩, h7, by linarith⟩
  refine ⟨hx, one_pos, R/2, Λ, by positivity, hΛ, ?_, ?_⟩
  · rcases lt_or_gt_of_ne ha with ha0 | ha0
    · refine .inl (powerUp_of_deriv h1 hf' (le_max_left _ _) hx.2 fun t ht => ?_)
      obtain ⟨t1, t2, t3⟩ := left t ht
      have h5 := abs_le.mp (near t t1 t3)
      rw [t2, abs_of_neg ha0] at h5
      refine size (abs_nonneg _) ?_ ?_ <;> rw [t2, abs_of_neg ha0] <;> nlinarith [h5.1, h5.2]
    · refine .inr (powerUp_of_deriv h1' hf'.neg (le_max_left _ _) hx.2 fun t ht => ?_)
      obtain ⟨t1, t2, t3⟩ := left t ht
      have h5 := abs_le.mp (near t t1 t3)
      rw [t2, abs_of_pos ha0] at h5
      refine size (abs_nonneg _) ?_ ?_ <;> rw [t2, abs_of_pos ha0] <;> nlinarith [h5.1, h5.2]
  · rcases lt_or_gt_of_ne ha with ha0 | ha0
    · refine .inr (powerUp_of_deriv h1' hf'.neg hx.1 (min_le_left _ _) fun t ht => ?_)
      obtain ⟨t1, t2, t3⟩ := right t ht
      have h5 := abs_le.mp (near t t1 t3)
      rw [t2, abs_of_neg ha0] at h5
      refine size (abs_nonneg _) ?_ ?_ <;> rw [t2, abs_of_neg ha0] <;> nlinarith [h5.1, h5.2]
    · refine .inl (powerUp_of_deriv h1 hf' hx.1 (min_le_left _ _) fun t ht => ?_)
      obtain ⟨t1, t2, t3⟩ := right t ht
      have h5 := abs_le.mp (near t t1 t3)
      rw [t2, abs_of_pos ha0] at h5
      refine size (abs_nonneg _) ?_ ?_ <;> rw [t2, abs_of_pos ha0] <;> nlinarith [h5.1, h5.2]

/-- Away from the zeros of f' the density f is steep. -/
theorem kinkedAt_of_deriv (h1 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf' : ContinuousOn f' (Icc 0 1)) (hZ : ∀ t ∈ Icc (0:ℝ) 1, f' t = 0 → t ∈ Z) (hϑ : 0 < ϑ) :
    ∃ κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ KinkedAt f κ Λ (off Z ϑ) := by
  set K := Icc (0:ℝ) 1 ∩ off Z (ϑ/2)
  have hK : IsCompact K := by
    refine isCompact_Icc.inter_right ?_
    have : off Z (ϑ/2) = ⋂ z ∈ Z, {x : ℝ | ϑ/2 ≤ |x - z|} := by ext x; simp [off]
    rw [this]
    exact isClosed_biInter fun z _ => isClosed_le continuous_const (by fun_prop)
  have ne (t : ℝ) (ht : t ∈ K) : f' t ≠ 0 := fun h0 => by
    have := ht.2 t (hZ t ht.1 h0)
    rw [sub_self, abs_zero] at this
    linarith
  -- one bound for the size of f' and of its inverse
  obtain ⟨Λ, hΛ1, hΛ⟩ : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ t ∈ K, 1/Λ ≤ |f' t| ∧ |f' t| ≤ Λ := by
    have c1 : ContinuousOn (fun t => |f' t|) K := (hf'.mono inter_subset_left).abs
    obtain ⟨A, hA⟩ := hK.bddAbove_image c1
    obtain ⟨B, hB⟩ := hK.bddAbove_image (c1.inv₀ fun t ht => abs_ne_zero.mpr (ne t ht))
    refine ⟨max 1 (max A B), le_max_left _ _, fun t ht => ⟨?_, ?_⟩⟩
    · have h2 : |f' t|⁻¹ ≤ max 1 (max A B) :=
        (hB (mem_image_of_mem _ ht)).trans ((le_max_right _ _).trans (le_max_right _ _))
      rw [one_div]
      exact inv_le_of_inv_le₀ (abs_pos.mpr (ne t ht)) h2
    · exact (hA (mem_image_of_mem _ ht)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨min 1 (ϑ/2), Λ, by positivity, hΛ1, fun l r hl hlr hr ⟨p, hp, hlp, hpr⟩ => ?_⟩
  set u := max l (p-ϑ/2)
  set v := min r (p+ϑ/2)
  have u1 : l ≤ u := le_max_left _ _
  have u2 : p - ϑ/2 ≤ u := le_max_right _ _
  have v1 : v ≤ r := min_le_left _ _
  have v2 : v ≤ p + ϑ/2 := min_le_right _ _
  have hsub : Icc u v ⊆ K := fun t ht => by
    refine ⟨⟨hl.trans (u1.trans ht.1), ht.2.trans (v1.trans hr)⟩, fun z hz => ?_⟩
    have h2 : |p - z| ≤ |p - t| + |t - z| := by
      have := abs_add_le (p - t) (t - z); rwa [sub_add_sub_cancel] at this
    have h3 : |p - t| ≤ ϑ/2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    linarith [hp z hz]
  have hlen : min 1 (ϑ/2)*(r-l) ≤ v - u := by
    have h2 : min 1 (ϑ/2)*(r-l) ≤ r - l := mul_le_of_le_one_left (by linarith) (min_le_left _ _)
    have h3 : min 1 (ϑ/2)*(r-l) ≤ ϑ/2 := by
      calc _ ≤ ϑ/2*1 := mul_le_mul (min_le_right _ _) (by linarith) (by linarith) (by positivity)
        _ = _ := mul_one _
    simp only [u, v]
    rcases max_cases l (p-ϑ/2) with ⟨e, -⟩ | ⟨e, -⟩ <;>
    rcases min_cases r (p+ϑ/2) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e, e'] <;> linarith
  refine ⟨u, v, u1, v1, hlen, ?_⟩
  have hcu : ContinuousOn f' (Icc u v) := hf'.mono fun t ht => (hsub ht).1
  have up {g g' : ℝ → ℝ} (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t)
      (hg' : ContinuousOn g' (Icc 0 1)) (h : ∀ t ∈ Icc u v, 1/Λ ≤ g' t ∧ g' t ≤ Λ) :
      UpOn Λ g u v := fun x y hx hxy hy => by
    have := deriv_between (hl.trans (u1.trans hx)) hxy (hy.trans (v1.trans hr)) hg hg'
      (continuous_const (y := 1/Λ)) (continuous_const (y := Λ))
      fun t ht => h t ⟨hx.trans ht.1, ht.2.trans hy⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    exact ⟨(le_of_eq (by ring)).trans this.1, this.2.trans (le_of_eq (by ring))⟩
  -- f' has one sign
  have hsign : (∀ t ∈ Icc u v, 0 < f' t) ∨ ∀ t ∈ Icc u v, f' t < 0 := by
    by_contra! h2
    obtain ⟨⟨s, hs, hs0⟩, t, ht, ht0⟩ := h2
    obtain ⟨z, hz, hz0⟩ := isPreconnected_Icc.intermediate_value hs ht hcu ⟨hs0, ht0⟩
    exact ne z (hsub hz) hz0
  rcases hsign with hs | hs
  · refine .inl (up h1 hf' fun t ht => ?_)
    have := hΛ t (hsub ht)
    rwa [abs_of_pos (hs t ht)] at this
  · refine .inr (up (fun t ht => (h1 t ht).neg) hf'.neg fun t ht => ?_)
    have := hΛ t (hsub ht)
    rwa [abs_of_neg (hs t ht)] at this

/-- **Densities with two derivatives.** A positive density is in the class if f'' ≠ 0 at all zeros
of f'. The second derivative need not be continuous. -/
theorem bumpy_of_deriv (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hmass : (∫ x in (0:ℝ)..1, f x) = 1)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (h2 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f' (f'' x) (Icc 0 1) x)
    (hne : ∀ x ∈ Icc (0:ℝ) 1, f' x = 0 → f'' x ≠ 0) : Bumpy f := by
  have hf' : ContinuousOn f' (Icc 0 1) := fun x hx => (h2 x hx).continuousWithinAt
  -- finitely many zeros
  have hfin : {x ∈ Icc (0:ℝ) 1 | f' x = 0}.Finite := by
    by_contra hinf
    obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      fun x hx => hx.1
    have hx0 : f' x = 0 := by
      by_contra h3
      have h4 := (hf' x hx).eventually_ne h3
      obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := ((accPt_iff_frequently.mp hacc).and_eventually
        (eventually_nhdsWithin_iff.mp h4)).exists
      exact hy3 hy2.1 hy2.2
    have h4 := (h2 x hx).eventually_ne (c := 0) (hne x hx hx0)
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := ((accPt_iff_frequently.mp hacc).and_eventually
      (eventually_nhdsWithin_iff.mp h4)).exists
    exact hy3 ⟨hy2.1, hy1⟩ hy2.2
  refine ⟨hpos, ?_, hmass, hfin.toFinset, fun z hz => ?_, fun ϑ hϑ =>
    kinkedAt_of_deriv h1 hf' (fun t ht h0 => by simpa using ⟨ht, h0⟩) hϑ⟩
  · obtain ⟨S, hS⟩ := isCompact_Icc.bddAbove_image hf'.abs
    have hS' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |f' t| ≤ S := hS (mem_image_of_mem _ ht)
    have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS' 0 (by simp))
    refine ⟨S+1, by linarith, fun x y hx hxy hy => ?_⟩
    have := deriv_between hx hxy hy h1 hf' (continuous_const (y := -S)) (continuous_const (y := S))
      fun t ht => abs_le.mp (hS' t ⟨hx.trans ht.1, ht.2.trans hy⟩)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
  · have hz : z ∈ Icc (0:ℝ) 1 ∧ f' z = 0 := by simpa using hz
    exact ⟨1, critAt_of_deriv h1 hf' hz.1 (h2 z hz.1) hz.2 (hne z hz.1 hz.2)⟩

/-- **A smooth bump** with its top at 1/2, which is also its median. The critical points are 0, 1/2
and 1. -/
theorem bumpy_cos : Bumpy fun x => 1 - Real.cos (2*Real.pi*x)/2 := by
  have hpi := Real.pi_pos
  have d0 (x : ℝ) : HasDerivAt (fun x => 2*Real.pi*x) (2*Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2*Real.pi)
  refine bumpy_of_deriv (f' := fun x => Real.pi*Real.sin (2*Real.pi*x))
    (f'' := fun x => 2*Real.pi^2*Real.cos (2*Real.pi*x)) (fun x _ => ?_) ?_ (fun x _ => ?_)
    (fun x _ => ?_) fun x _ h0 => ?_
  · linarith [Real.cos_le_one (2*Real.pi*x)]
  · have h1 : ∫ x in (0:ℝ)..1, Real.cos (2*Real.pi*x) = 0 := by
      rw [intervalIntegral.integral_comp_mul_left _ (by positivity : 2*Real.pi ≠ 0), integral_cos]
      simp
    rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_div, h1]
    simp
  · refine HasDerivAt.hasDerivWithinAt ?_
    convert (((d0 x).cos).div_const 2).const_sub 1 using 1
    ring
  · refine HasDerivAt.hasDerivWithinAt ?_
    convert ((d0 x).sin).const_mul Real.pi using 1
    ring
  · have h1 : Real.sin (2*Real.pi*x) = 0 := (mul_eq_zero.mp h0).resolve_left hpi.ne'
    have h2 := Real.sin_sq_add_cos_sq (2*Real.pi*x)
    have h3 : Real.cos (2*Real.pi*x) ≠ 0 := fun h3 => by simp [h1, h3] at h2
    positivity

end OracleCount.CLT
