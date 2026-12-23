module

public import CountClt.Class
public import CountClt.ForceBias
public import Mathlib.Tactic

/-! # Densities with kinks

A larger class of densities for the normal limit of the bin count. A density f of the class is
positive and Lipschitz on [0,1], and every interval contains a part of a fixed fraction of its
length on which f is steep: the slopes have one sign and lie between 1/Λ and Λ (`Kinked`). The
class contains the sloped densities (`Sloped.kinked`) and the densities with finitely many steep
pieces (`kinked_of_pieces`), like a tent (`kinked_tent`). `Kinked.bias_low`: the squared bias of a
bin is at least a multiple of the third power of its length. -/

open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open SharpRisk

variable {f g : ℝ → ℝ} {Λ c d l r p q : ℝ}

/-- f increases on [c,d] with slopes between 1/Λ and Λ. -/
def UpOn (Λ : ℝ) (f : ℝ → ℝ) (c d : ℝ) : Prop :=
  ∀ x y, c ≤ x → x ≤ y → y ≤ d → (y - x)/Λ ≤ f y - f x ∧ f y - f x ≤ Λ*(y - x)

/-- f increases or decreases on [c,d] with slopes between 1/Λ and Λ. -/
def SteepOn (Λ : ℝ) (f : ℝ → ℝ) (c d : ℝ) : Prop := UpOn Λ f c d ∨ UpOn Λ (fun x => -f x) c d

/-- Every bin that meets U has a steep part of a fixed fraction of its length. -/
def KinkedAt (f : ℝ → ℝ) (κ Λ : ℝ) (U : Set ℝ) : Prop := ∀ l r, 0 ≤ l → l < r → r ≤ 1 →
  (∃ p ∈ U, l ≤ p ∧ p ≤ r) → ∃ p q, l ≤ p ∧ q ≤ r ∧ κ*(r-l) ≤ q - p ∧ SteepOn Λ f p q

/-- A positive Lipschitz density on [0,1], such that every interval contains a steep part of a fixed
fraction of its length. -/
structure Kinked (f : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x
  lip : ∃ S : ℝ, 0 < S ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ S*(y - x)
  steep : ∃ κ Λ : ℝ, 0 < κ ∧ 0 < Λ ∧ ∀ l r, 0 ≤ l → l < r → r ≤ 1 →
    ∃ p q, l ≤ p ∧ q ≤ r ∧ κ*(r-l) ≤ q - p ∧ SteepOn Λ f p q
  mass : (∫ x in (0:ℝ)..1, f x) = 1

/-! ### Steep parts -/

theorem UpOn.sub (h : UpOn Λ f c d) (h1 : c ≤ p) (h2 : q ≤ d) : UpOn Λ f p q :=
  fun x y hx hxy hy => h x y (h1.trans hx) hxy (hy.trans h2)

theorem SteepOn.sub (h : SteepOn Λ f c d) (h1 : c ≤ p) (h2 : q ≤ d) : SteepOn Λ f p q :=
  h.imp (fun h => h.sub h1 h2) fun h => h.sub h1 h2

theorem UpOn.congr (h : UpOn Λ f c d) (hg : ∀ x ∈ Icc c d, g x = f x) : UpOn Λ g c d :=
  fun x y hx hxy hy => by
    rw [hg x ⟨hx, hxy.trans hy⟩, hg y ⟨hx.trans hxy, hy⟩]; exact h x y hx hxy hy

theorem SteepOn.congr (h : SteepOn Λ f c d) (hg : ∀ x ∈ Icc c d, g x = f x) : SteepOn Λ g c d :=
  h.imp (fun h => h.congr hg) fun h => h.congr fun x hx => by rw [hg x hx]

theorem UpOn.mono {M : ℝ} (h : UpOn Λ f c d) (hΛ : 0 < Λ) (hM : Λ ≤ M) : UpOn M f c d :=
  fun x y hx hxy hy => by
    have h1 := h x y hx hxy hy
    have h2 := sub_nonneg.mpr hxy
    exact ⟨(div_le_div_of_nonneg_left h2 hΛ hM).trans h1.1,
      h1.2.trans (mul_le_mul_of_nonneg_right hM h2)⟩

theorem SteepOn.mono {M : ℝ} (h : SteepOn Λ f c d) (hΛ : 0 < Λ) (hM : Λ ≤ M) : SteepOn M f c d :=
  h.imp (fun h => h.mono hΛ hM) fun h => h.mono hΛ hM

theorem UpOn.lip (h : UpOn Λ f c d) (hΛ : 0 < Λ) {x y : ℝ} (hx : c ≤ x) (hxy : x ≤ y)
    (hy : y ≤ d) : |f y - f x| ≤ Λ*(y - x) := by
  have h1 := h x y hx hxy hy
  have h2 : 0 ≤ (y-x)/Λ := div_nonneg (sub_nonneg.mpr hxy) hΛ.le
  exact abs_le.mpr ⟨by linarith, h1.2⟩

theorem SteepOn.lip (h : SteepOn Λ f c d) (hΛ : 0 < Λ) {x y : ℝ} (hx : c ≤ x) (hxy : x ≤ y)
    (hy : y ≤ d) : |f y - f x| ≤ Λ*(y - x) := by
  rcases h with h | h
  · exact h.lip hΛ hx hxy hy
  · have := h.lip hΛ hx hxy hy
    rwa [← abs_neg, show -(-f y - -f x) = f y - f x by ring] at this

/-! ### The bias -/

/-- A steep function is not close to a constant. -/
theorem UpOn.sq_low (h : UpOn Λ f p q) (hf : Continuous f) (hΛ : 0 < Λ) (hpq : p ≤ q) (u : ℝ) :
    (q-p)^3/(24*Λ^2) ≤ ∫ x in p..q, (f x - u)^2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = (p+q)/2 := ⟨_, rfl⟩
  have hF : Continuous fun x => (f x - u)^2 := by fun_prop
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) p m) (hF.intervalIntegrable m q)
  have hI (a b : ℝ) : ∫ x in a..b, ((x - m)/Λ)^2 = ((b-m)^3 - (a-m)^3)/(3*Λ^2) := by
    simp only [div_pow]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun x => x^2),
      integral_pow]
    push_cast; field_simp; ring
  have e1 : q - m = (q-p)/2 := by rw [hm]; ring
  have e2 : p - m = -((q-p)/2) := by rw [hm]; ring
  have hG : Continuous fun x => ((x - m)/Λ)^2 := by fun_prop
  rcases le_total u (f m) with hu | hu
  · have h1 : ∫ x in m..q, ((x-m)/Λ)^2 ≤ ∫ x in m..q, (f x - u)^2 :=
      intervalIntegral.integral_mono_on (by linarith) (hG.intervalIntegrable _ _)
        (hF.intervalIntegrable _ _) fun x hx => by
          have := (h m x (by linarith) hx.1 hx.2).1
          exact pow_le_pow_left₀ (div_nonneg (by linarith [hx.1]) hΛ.le) (by linarith) 2
    have h2 : 0 ≤ ∫ x in p..m, (f x - u)^2 :=
      intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
    rw [hI, e1, sub_self] at h1
    calc _ = (((q-p)/2)^3 - 0^3)/(3*Λ^2) := by ring
      _ ≤ _ := by linarith
  · have h1 : ∫ x in p..m, ((x-m)/Λ)^2 ≤ ∫ x in p..m, (f x - u)^2 :=
      intervalIntegral.integral_mono_on (by linarith) (hG.intervalIntegrable _ _)
        (hF.intervalIntegrable _ _) fun x hx => by
          have h3 := (h x m hx.1 hx.2 (by linarith)).1
          have h4 := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hx.2) hΛ.le)
            (show (m-x)/Λ ≤ u - f x by linarith) 2
          calc _ = ((m-x)/Λ)^2 := by ring
            _ ≤ _ := h4
            _ = _ := by ring
    have h2 : 0 ≤ ∫ x in m..q, (f x - u)^2 :=
      intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
    rw [hI, e2, sub_self] at h1
    calc _ = (0^3 - (-((q-p)/2))^3)/(3*Λ^2) := by ring
      _ ≤ _ := by linarith

theorem SteepOn.sq_low (h : SteepOn Λ f p q) (hf : Continuous f) (hΛ : 0 < Λ) (hpq : p ≤ q)
    (u : ℝ) : (q-p)^3/(24*Λ^2) ≤ ∫ x in p..q, (f x - u)^2 := by
  rcases h with h | h
  · exact h.sq_low hf hΛ hpq u
  · refine (h.sq_low hf.neg hΛ hpq (-u)).trans (le_of_eq ?_)
    congr 1; ext x; ring

/-- A bin with a steep part has a large bias. -/
theorem SteepOn.bias_low (h : SteepOn Λ f p q) (hf : Continuous f) (hΛ : 0 < Λ) (h1 : l ≤ p)
    (h2 : p ≤ q) (h3 : q ≤ r) : (q-p)^3/(24*Λ^2) ≤ bias f l r := by
  refine (h.sq_low hf hΛ h2 ((prim f r - prim f l)/(r-l))).trans ?_
  exact intervalIntegral.integral_mono_interval h1 h2 h3 (ae_of_all _ fun x => sq_nonneg _)
    ((hf.sub continuous_const).pow 2 |>.intervalIntegrable _ _)

/-- The bias of a bin is at most of the order of the third power of its length. -/
theorem bias_high {S : ℝ} (hf : Continuous f)
    (hS : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ S*(y - x)) (h0 : 0 ≤ l) (h1 : l ≤ r)
    (h2 : r ≤ 1) : bias f l r ≤ S^2*(r-l)^3 := by
  refine (bias_le hf h1 (f l)).trans ?_
  have hF : Continuous fun x => (f l - f x)^2 := by fun_prop
  refine (intervalIntegral.integral_mono_on (g := fun _ => (S*(r-l))^2) h1
    (hF.intervalIntegrable _ _) intervalIntegrable_const fun x hx => ?_).trans (le_of_eq ?_)
  · have h3 := hS l x h0 hx.1 (hx.2.trans h2)
    have h4 := hS l r h0 h1 h2
    have h5 : S*(x-l) ≤ S*(r-l) := by
      rcases hx.1.eq_or_lt with h6 | h6
      · rw [← h6, sub_self, mul_zero]; exact (abs_nonneg _).trans h4
      · have : 0 ≤ S := by
          by_contra! h7
          have := mul_neg_of_neg_of_pos h7 (sub_pos.mpr h6)
          linarith [abs_nonneg (f x - f l)]
        exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) this
    rw [← sq_abs, abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) (h3.trans h5) 2
  · rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-! ### The class -/

theorem Kinked.bias_low (h : Kinked f) (hf : Continuous f) : ∃ β : ℝ, 0 < β ∧
    ∀ l r, 0 ≤ l → l < r → r ≤ 1 → β*(r-l)^3 ≤ bias f l r := by
  obtain ⟨κ, Λ, hκ, hΛ, h1⟩ := h.steep
  refine ⟨κ^3/(24*Λ^2), by positivity, fun l r h2 h3 h4 => ?_⟩
  obtain ⟨p, q, h5, h6, h7, h8⟩ := h1 l r h2 h3 h4
  have h9 : 0 ≤ κ*(r-l) := mul_nonneg hκ.le (sub_nonneg.mpr h3.le)
  refine le_trans ?_ (h8.bias_low hf hΛ h5 (by linarith) h6)
  calc _ = (κ*(r-l))^3/(24*Λ^2) := by ring
    _ ≤ _ := by gcongr

/-- The bias of the bins that meet U. -/
theorem KinkedAt.bias_low {κ : ℝ} {U : Set ℝ} (h : KinkedAt f κ Λ U) (hf : Continuous f)
    (hκ : 0 < κ) (hΛ : 0 < Λ) (h1 : 0 ≤ l) (h2 : l < r) (h3 : r ≤ 1)
    (h4 : ∃ p ∈ U, l ≤ p ∧ p ≤ r) : κ^3/(24*Λ^2)*(r-l)^3 ≤ bias f l r := by
  obtain ⟨p, q, h5, h6, h7, h8⟩ := h l r h1 h2 h3 h4
  have h9 : 0 ≤ κ*(r-l) := mul_nonneg hκ.le (sub_nonneg.mpr h2.le)
  refine le_trans ?_ (h8.bias_low hf hΛ h5 (by linarith) h6)
  calc _ = (κ*(r-l))^3/(24*Λ^2) := by ring
    _ ≤ _ := by gcongr

theorem Kinked.exists_at (h : Kinked f) :
    ∃ κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ ∀ U, KinkedAt f κ Λ U := by
  obtain ⟨κ, Λ, hκ, hΛ, h1⟩ := h.steep
  refine ⟨κ, max 1 Λ, hκ, le_max_left _ _, fun U l r h2 h3 h4 _ => ?_⟩
  obtain ⟨p, q, h5, h6, h7, h8⟩ := h1 l r h2 h3 h4
  exact ⟨p, q, h5, h6, h7, h8.mono hΛ (le_max_right _ _)⟩

theorem Kinked.congr (h : Kinked f) (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = f x) : Kinked g where
  pos x hx := by rw [hg x hx]; exact h.pos x hx
  lip := by
    obtain ⟨S, hS, h1⟩ := h.lip
    exact ⟨S, hS, fun x y hx hxy hy => by
      rw [hg x ⟨hx, hxy.trans hy⟩, hg y ⟨hx.trans hxy, hy⟩]; exact h1 x y hx hxy hy⟩
  steep := by
    obtain ⟨κ, Λ, hκ, hΛ, h1⟩ := h.steep
    refine ⟨κ, Λ, hκ, hΛ, fun l r h2 h3 h4 => ?_⟩
    obtain ⟨p, q, h5, h6, h7, h8⟩ := h1 l r h2 h3 h4
    exact ⟨p, q, h5, h6, h7, h8.congr fun x hx =>
      hg x ⟨h2.trans (h5.trans hx.1), hx.2.trans (h6.trans h4)⟩⟩
  mass := by
    refine (intervalIntegral.integral_congr fun x hx => hg x ?_).trans h.mass
    rwa [uIcc_of_le zero_le_one] at hx

theorem lipOn_of (h : ∃ S : ℝ, 0 < S ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ S*(y - x)) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc 0 1) := by
  obtain ⟨S, hS, h1⟩ := h
  refine ⟨⟨S, hS.le⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  change |f x - f y| ≤ S*|x-y|
  rcases le_total x y with h2 | h2
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr h2)]
    exact h1 x y hx.1 h2 hy.2
  · rw [abs_of_nonneg (sub_nonneg.mpr h2)]
    exact h1 y x hy.1 h2 hx.2

/-- A positive Lipschitz density is in H¹. -/
theorem h1_of_lip (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) {K : ℝ≥0} (hK : LipschitzOnWith K f (Icc 0 1))
    (hmass : (∫ x in (0:ℝ)..1, f x) = 1) : H1Density f := by
  refine ⟨?_, ?_, fun x hx => (hpos x hx).le, hmass⟩
  · rw [← uIcc_of_le zero_le_one] at hK
    exact hK.absolutelyContinuousOnInterval
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine Measure.integrableOn_of_bounded (M := (K:ℝ)^2) (by simp)
      ((measurable_deriv f).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) hK
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2

theorem Kinked.lipOn (h : Kinked f) : ∃ K : ℝ≥0, LipschitzOnWith K f (Icc 0 1) := lipOn_of h.lip

/-- The class is a part of H¹. -/
theorem Kinked.h1 (h : Kinked f) : H1Density f := by
  obtain ⟨K, hK⟩ := h.lipOn
  exact h1_of_lip h.pos hK h.mass

instance {f : ℝ → ℝ} [h : Fact (Kinked f)] : IsProbabilityMeasure (densLaw f) := h.out.h1.prob

/-- One can take a continuous f: the law and both extreme counts stay the same. -/
theorem Kinked.exists_cont (h : Kinked f) :
    ∃ g, Continuous g ∧ Kinked g ∧ densLaw g = densLaw f ∧
      ∀ n : ℕ, loCount (n := n) g = loCount f ∧ hiCount (n := n) g = hiCount f := by
  obtain ⟨K, hK⟩ := h.lipOn
  obtain ⟨g, hg, he⟩ := hK.extend_real
  have h1 (x) (hx : x ∈ Icc (0:ℝ) 1) : g x = f x := (he hx).symm
  exact ⟨g, hg.continuous, h.congr h1, densLaw_congr h1, fun _ => counts_congr h1⟩

/-- A density of the class is not uniform. -/
theorem Kinked.not_one (h : Kinked f) : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1 := by
  by_contra! h0
  obtain ⟨κ, Λ, hκ, hΛ, h1⟩ := h.steep
  obtain ⟨p, q, h2, h3, h4, h5⟩ := h1 0 1 le_rfl zero_lt_one le_rfl
  have h6 : 0 < q - p := by linarith
  have e1 := h0 p ⟨h2, by linarith⟩
  have e2 := h0 q ⟨by linarith, h3⟩
  have h7 := div_pos h6 hΛ
  rcases h5 with h5 | h5 <;>
  · have := (h5 p q le_rfl (by linarith) le_rfl).1
    simp only [e1, e2, sub_self] at this
    linarith

/-! ### Examples -/

/-- **The sloped densities are in the class.** -/
theorem Sloped.kinked (h : Sloped f) : Kinked f where
  pos := h.pos
  lip := h.lip
  steep := by
    obtain ⟨Λ, hΛ, h1⟩ := h.slope
    exact ⟨1, Λ, one_pos, hΛ, fun l r h2 _ h4 => ⟨l, r, le_rfl, le_rfl, (one_mul _).le,
      h1.imp (fun h => UpOn.sub h h2 h4) fun h => UpOn.sub h h2 h4⟩⟩
  mass := h.mass

/-- **Finitely many steep pieces.** The slope may change its sign and size at the points x i. -/
theorem kinked_of_pieces (hf : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y) (hm : (∫ y in (0:ℝ)..1, f y) = 1)
    {k : ℕ} {x : ℕ → ℝ} (h0 : x 0 = 0) (h1 : x k = 1) (hx : Monotone x) (hΛ : 0 < Λ)
    (hs : ∀ i < k, SteepOn Λ f (x i) (x (i+1))) : Kinked f := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, h0] at h1; norm_num at h1
  -- the part of [l,r] in one piece
  let cl (l r z : ℝ) : ℝ := max l (min z r)
  have tele (l r : ℝ) (φ : ℝ → ℝ) :
      ∑ i ∈ Finset.range k, (φ (cl l r (x (i+1))) - φ (cl l r (x i))) =
        φ (cl l r 1) - φ (cl l r 0) := by
    rw [Finset.sum_range_sub (fun i => φ (cl l r (x i))), h0, h1]
  have ends {l r : ℝ} (a1 : 0 ≤ l) (a2 : l ≤ r) (a3 : r ≤ 1) : cl l r 1 = r ∧ cl l r 0 = l := by
    simp only [cl]
    exact ⟨by rw [min_eq_right a3, max_eq_right a2], max_eq_left (min_le_of_left_le a1)⟩
  have cmono (l r : ℝ) {y z : ℝ} (h : y ≤ z) : cl l r y ≤ cl l r z :=
    max_le_max le_rfl (min_le_min h le_rfl)
  have inside {l r : ℝ} (a2 : l ≤ r) (i : ℕ) (h : cl l r (x i) < cl l r (x (i+1))) :
      x i ≤ cl l r (x i) ∧ cl l r (x (i+1)) ≤ x (i+1) := by
    simp only [cl] at h ⊢
    constructor
    · rcases le_total (x i) r with h2 | h2
      · rw [min_eq_left h2]; exact le_max_right _ _
      · rw [min_eq_right h2, min_eq_right (h2.trans (hx i.le_succ))] at h
        exact absurd h (lt_irrefl _)
    · rcases le_total l (x (i+1)) with h2 | h2
      · exact max_le h2 (min_le_left _ _)
      · rw [max_eq_left ((min_le_left _ _).trans h2),
          max_eq_left ((min_le_left _ _).trans ((hx i.le_succ).trans h2))] at h
        exact absurd h (lt_irrefl _)
  refine ⟨hf, ⟨Λ, hΛ, fun y z hy hyz hz => ?_⟩, ⟨1/k, Λ, by positivity, hΛ, fun l r a1 a2 a3 => ?_⟩,
    hm⟩
  · have e := tele y z f
    rw [(ends hy hyz hz).1, (ends hy hyz hz).2] at e
    have e2 := tele y z id
    rw [(ends hy hyz hz).1, (ends hy hyz hz).2] at e2
    simp only [id] at e2
    rw [← e, ← e2, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rcases (cmono y z (hx i.le_succ)).eq_or_lt with h2 | h2
    · rw [h2]; simp
    · obtain ⟨h3, h4⟩ := inside hyz i h2
      exact (hs i (Finset.mem_range.mp hi)).lip hΛ h3 h2.le h4
  · have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have e2 := tele l r id
    rw [(ends a1 a2.le a3).1, (ends a1 a2.le a3).2] at e2
    simp only [id] at e2
    obtain ⟨i, hi, h2⟩ : ∃ i ∈ Finset.range k,
        1/k*(r-l) ≤ cl l r (x (i+1)) - cl l r (x i) := by
      refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hk.ne') ?_
      rw [e2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    have h3 : 0 < 1/k*(r-l) := mul_pos (by positivity) (sub_pos.mpr a2)
    obtain ⟨h4, h5⟩ := inside a2.le i (by linarith)
    exact ⟨_, _, le_max_left _ _, max_le a2.le (min_le_right _ _), h2,
      (hs i (Finset.mem_range.mp hi)).sub h4 h5⟩

/-- **A tent**, with its top at 1/2. -/
theorem kinked_tent : Kinked fun x => 3/2 - 2*|x - 1/2| := by
  have hc : Continuous fun x : ℝ => 3/2 - 2*|x - 1/2| := by fun_prop
  have e1 : ∀ x ∈ Icc (0:ℝ) (1/2), 3/2 - 2*|x - 1/2| = 1/2 + 2*x := fun x hx => by
    rw [abs_of_nonpos (by linarith [hx.2])]; ring
  have e2 : ∀ x ∈ Icc (1/2:ℝ) 1, 3/2 - 2*|x - 1/2| = 5/2 - 2*x := fun x hx => by
    rw [abs_of_nonneg (by linarith [hx.1])]; ring
  refine kinked_of_pieces (Λ := 2) (k := 2) (x := fun i => (i:ℝ)/2) (fun x hx => ?_) ?_ (by simp)
    (by norm_num) (fun i j h => by dsimp only; gcongr) two_pos fun i hi => ?_
  · have : |x - 1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    linarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1/2))
      (hc.intervalIntegrable (1/2) 1),
      intervalIntegral.integral_congr (g := fun x => 1/2 + 2*x) fun x hx => e1 x (by
        rwa [uIcc_of_le (by norm_num)] at hx),
      intervalIntegral.integral_congr (g := fun x => 5/2 - 2*x) fun x hx => e2 x (by
        rwa [uIcc_of_le (by norm_num)] at hx)]
    rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    norm_num
  · interval_cases i
    · refine .inl (UpOn.congr (f := fun x => 1/2 + 2*x) (fun x y _ hxy _ => ?_) fun x hx =>
        e1 x (by simpa using hx))
      constructor <;> linarith
    · refine .inr (UpOn.congr (f := fun x => 2*x - 5/2) (fun x y _ hxy _ => ?_) fun x hx => ?_)
      · constructor <;> linarith
      · have := e2 x (by norm_num at hx ⊢; exact hx)
        dsimp only at this ⊢
        rw [this]; ring

end OracleCount.CLT
