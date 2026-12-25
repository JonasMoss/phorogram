module

public import GridPilot.Window
public import GridPilot.Long

/-! # One site

At almost every point the site is decided, with probability close to one: it is a knot of every fit
for which it is tame, or of none, whatever the target g. The oracle is the case g = f. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridPilot
open GeneralPilot SharpRisk GridGeneral
variable {f f' : ℝ → ℝ} {n : ℕ} {G : ℕ → ℕ} {l x a : ℝ}

/-- The site i is a knot of every fit, to any target, for which it is tame. -/
def Yes (f : ℝ → ℝ) (M k n G i : ℕ) : Set (Fin n → ℝ) := {X | ∀ g B, Continuous g →
  GridFit g X G B → Tame M k G i (fun y => g y - f y) B → IsKnot B (gp G i)}

/-- The site i is a knot of no fit, to any target, for which it is tame. -/
def No (f : ℝ → ℝ) (M k n G i : ℕ) : Set (Fin n → ℝ) := {X | ∀ g B, Continuous g →
  GridFit g X G B → Tame M k G i (fun y => g y - f y) B → ¬ IsKnot B (gp G i)}

/-- The probability that the site of x is not decided is small if k and n are large. -/
def Decided (f : ℝ → ℝ) (G : ℕ → ℕ) (x : ℝ) : Prop :=
  ∀ M : ℕ, ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real
    (Yes f M k n (G n) ⌊(G n:ℝ)*x⌋₊ ∪ No f M k n (G n) ⌊(G n:ℝ)*x⌋₊)ᶜ ≤ ε

/-- A bin around a site near x is short if the site is tame and the sample is calm. -/
theorem short_bin (hf : Continuous f) (hn : 0 < n) {G : ℕ} (hG : 0 < G) {X : Fin n → ℝ} {ρ β : ℝ}
    (hL : Local f x a ρ β) (ha : a ≠ 0) {g : ℝ → ℝ} (hg : Continuous g) {B : Bins}
    (h : GridFit g X G B) {M k i₀ : ℕ} (hT : Tame M k G i₀ (fun y => g y - f y) B)
    (hk : 0 < k) (hka : 1/(k:ℝ) ≤ |a|/32) {η : ℝ} (hη : 1/(k:ℝ) ≤ η) (hηβ : 9*η^2 < β)
    (hloss : gridLoss f X G ≤ η^2) {s w M' i j : ℕ} (hs : |gp G s - x| ≤ w/G)
    (hw : (w:ℝ)/G ≤ ρ/4) (hC : GridGeneral.Calm f X (|a|/16) G ⌊ρ * G⌋₊ M' s) (h1 : s ≤ i₀ + k)
    (h2 : i₀ ≤ s + k) (hb : (gp G i, gp G j) ∈ B) (his : i < s) (hsj : s < j) :
    j < i + M' ∨ j < i + w := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hl := pilot_loss hf hg h hη0 (fun y hy => (hT.small y hy).trans hη) hloss
  obtain ⟨j1, j2⟩ := no_far (X := X) hf hG h.1 hL (hs.trans hw) hb his hsj (hl.trans_lt hηβ)
  have hρ := hL.pos
  have hJ : (⌊ρ * G⌋₊:ℝ)/G ≤ ρ := by
    rw [div_le_iff₀ hG']; exact Nat.floor_le (by positivity)
  have hwid : 0 < gp G j - gp G i := sub_pos.2 ((gp_lt hG).2 (his.trans hsj))
  refine medium_pilot hf (centred_cont (f := f) hg (gp G s)) hn hG (fit_add_const hG hg _ h) ha hL.lin hs
    (by linarith) hC hb his hsj j1 j2 fun y hy => ?_
  have h3 := hT.bins i j hb (by omega) (by omega) y hy (gp G s)
    ⟨(gp_le hG).2 his.le, (gp_le hG).2 hsj.le⟩
  rw [show centred f g (gp G s) y - f y = g y - f y - (g (gp G s) - f (gp G s)) by
    unfold centred; ring]
  refine h3.trans ?_
  calc (gp G j - gp G i)/k = 1/k * (gp G j - gp G i) := by ring
    _ ≤ _ := by gcongr

/-- The two choices for the loss level. -/
theorem exists_level {β : ℝ} (hβ : 0 < β) : ∃ η > 0, 9*η^2 < β := by
  refine ⟨√(β/18), Real.sqrt_pos.2 (by positivity), ?_⟩
  rw [Real.sq_sqrt (by positivity)]; linarith

theorem loss_event (hD : Dens f f') (hG0 : ∀ᶠ n in atTop, 0 < G n)
    (h : Tendsto (fun n : ℕ => ∫ X, gridLoss f X (G n) ∂iidLaw (densLaw f) n) atTop (𝓝 0))
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      (iidLaw (densLaw f) n).real {X | ¬ gridLoss f X (G n) ≤ η^2} ≤ ε := by
  have := hD.prob
  filter_upwards [hG0, eventually_gt_atTop 0,
    h.eventually_le_const (show 0 < η^2*ε by positivity)] with n h1 hn h2
  have p2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => gridLoss_nonneg f X (G n))
    (integrable_gridLoss hD hn h1) (η^2)
  have p3 : (iidLaw (densLaw f) n).real {X | ¬ gridLoss f X (G n) ≤ η^2} ≤
      (iidLaw (densLaw f) n).real {X | η^2 ≤ gridLoss f X (G n)} :=
    measureReal_mono fun X hX => (not_le.1 hX).le
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left p3 (by positivity)).trans
    (p2.trans h2)) (by positivity : 0 < η^2)

section site
variable (hD : Dens f f') (hl : 0 < l)
  (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) (hx : x ∈ Ioo (0:ℝ) 1)
include hD hl hG hx

/-- **A point with nonzero slope.** -/
theorem slope_decided (hd : HasDerivAt f a x) (ha : a ≠ 0) (hf : 0 < f x) : Decided f G x := by
  intro M ε hε
  have := hD.prob
  have hθ : 0 < a^2/(l^3 * f x) := by positivity
  have hS := energy_nonneg f'
  set S := 2 + ∫ x in (0:ℝ)..1, f' x ^ 2 with hSe
  set C := 12 * S * (l^3+1) / (|a|/16)^2 with hC
  have hε8 : 0 < ε/8 := by positivity
  obtain ⟨R, h1, h2, hR⟩ := (((through_add_around hθ).eventually_const_lt
    (show 1 - ε/8 < 1 by linarith)).and (((tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const
      hε8).and (eventually_ge_atTop 2))).exists
  set o := R+R^2 with ho
  set L := o+R+R^2 with hLe
  have hRR : R + 1 ≤ R^2 := by nlinarith
  obtain ⟨kT, ET, mT, pT, wT⟩ := pilot_window (U := {c | Through c o R}) hD hl hG hx hd
    (show o ≤ L by omega) (isOpen_through o R)
    (fun c c' h h1 => Through.congr (r := 1) (fun i j a b => by rw [h i j a b, one_mul]) one_pos
      le_rfl h1) hε8
  obtain ⟨kA, EA, mA, pA, wA⟩ := pilot_window (U := {c | Around c o R}) hD hl hG hx hd
    (show o ≤ L by omega) (isOpen_around o R)
    (fun c c' h h1 => Around.congr (r := 1) (fun i j a b => by rw [h i j a b, one_mul]) one_pos
      le_rfl h1) hε8
  have e1 : {ξ : ℕ → ℝ | modelCost a (f x) (1/l) ξ ∈ {c | Through c o R}} =
      {ξ | Through (latCost (a^2/(l^3 * f x)) ξ) o R} := by
    ext ξ; exact through_model hf hl ξ
  have e2 : {ξ : ℕ → ℝ | modelCost a (f x) (1/l) ξ ∈ {c | Around c o R}} =
      {ξ | Around (latCost (a^2/(l^3 * f x)) ξ) o R} := by
    ext ξ; exact around_model hf hl ξ
  rw [e1] at pT
  rw [e2] at pA
  obtain ⟨ρ, β, hL⟩ := exists_local hD.cont hx hd ha
  have hρ := hL.pos
  obtain ⟨η, hη, hηβ⟩ := exists_level hL.cost
  have ha' := abs_pos.2 ha
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (32/|a|)
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1/η)
  refine ⟨max (max kT kA) (max (max k₁ k₂) (R+1)), fun k hk => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hk
  obtain ⟨⟨hk1, hk2⟩, ⟨hk3, hk4⟩, hk5⟩ := hk
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hka : 1/(k:ℝ) ≤ |a|/32 := by
    have h3 : (k₁:ℝ) ≤ k := by exact_mod_cast hk3
    rw [div_lt_iff₀ ha'] at hk₁
    rw [div_le_div_iff₀ hk' (by norm_num)]
    nlinarith
  have hkη : 1/(k:ℝ) ≤ η := by
    have h3 : (k₂:ℝ) ≤ k := by exact_mod_cast hk4
    rw [div_lt_iff₀ hη] at hk₂
    rw [div_le_iff₀ hk']
    nlinarith
  filter_upwards [pT, pA, wT k hk1, wA k hk2, eventually_gt_atTop 0, win_ok hl hG hx o L,
    (crit_atTop hl hG).eventually_ge_atTop (4*(R+1)/ρ),
    (crit_cube hG).eventually_le_const (lt_add_one _),
    loss_event hD (crit_pos hl hG) (gridLoss_tendsto hD hl hG) hη hε8]
    with n b1 b2 b3 b4 hn ⟨hGn, w1, w2⟩ g1 g2 g3
  have hG' : (0:ℝ) < G n := by exact_mod_cast hGn
  rw [div_le_iff₀ hρ] at g1
  set i₀ := ⌊(G n:ℝ)*x⌋₊ with hi₀
  set st := winStart (G n) o x
  let J := ⌊ρ * G n⌋₊
  have hJ : (J:ℝ) ≤ ρ * G n := Nat.floor_le (by positivity)
  have hi : (i₀:ℝ) ≤ G n * x := Nat.floor_le (mul_nonneg hG'.le hx.1.le)
  have hi' : G n * x < i₀ + 1 := Nat.lt_floor_add_one _
  have s1 : R + J ≤ i₀ := by
    have := hL.left
    have : (R:ℝ) + J ≤ i₀ := by nlinarith
    exact_mod_cast this
  have s2 : i₀ + R + J ≤ G n := by
    have := hL.right
    have : (i₀:ℝ) + R + J ≤ G n := by nlinarith
    exact_mod_cast this
  let BC : Set (Fin n → ℝ) :=
    {X | ∃ e ∈ Finset.Icc (i₀-R) (i₀+R), ¬ GridGeneral.Calm f X (|a|/16) (G n) J (R^2) e}
  let BL : Set (Fin n → ℝ) := {X | ¬ gridLoss f X (G n) ≤ η^2}
  -- no long bins near the site
  have key (X) (hX1 : X ∉ BC) (hX2 : X ∉ BL) (g) (hg : Continuous g) (B : Bins)
      (hB : GridFit g X (G n) B) (hT : Tame M k (G n) i₀ (fun y => g y - f y) B) :
      ∀ e, o ≤ e + R → e ≤ o + R → ∀ i j, i < st+e → st+e < j → (gp (G n) i, gp (G n) j) ∈ B →
        st+e ≤ i + R^2 ∧ j ≤ st+e + R^2 := by
    intro e c1 c2 i j c3 c4 hb
    simp only [BC, BL, mem_ofPred_eq, not_exists, not_and, not_not] at hX1 hX2
    have hC := hX1 (st+e) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have c5 : |gp (G n) (st+e) - x| ≤ ((R+1:ℕ):ℝ)/G n := by
      have d1 : (i₀:ℝ) ≤ (st+e:ℕ) + R := by exact_mod_cast (by omega : i₀ ≤ st+e+R)
      have d2 : ((st+e:ℕ):ℝ) ≤ i₀ + R := by exact_mod_cast (by omega : st+e ≤ i₀+R)
      unfold gp
      rw [show ((st+e:ℕ):ℝ)/G n - x = ((st+e:ℕ) - G n * x)/G n by field_simp, abs_div,
        abs_of_pos hG', div_le_div_iff_of_pos_right hG', abs_le]
      push_cast at d1 d2 ⊢
      constructor <;> linarith
    have c6 : ((R+1:ℕ):ℝ)/G n ≤ ρ/4 := by
      rw [div_le_div_iff₀ hG' (by norm_num)]; push_cast; linarith
    have := short_bin hD.cont hn hGn hL ha hg hB hT hk0 hka hkη hηβ hX2 c5 c6 hC (by omega)
      (by omega) hb c3 c4
    omega
  have p1 := calm_prob hD hn hGn (show 0 < |a|/16 by positivity) (by omega : 1 ≤ R) s1 s2
  have p4 : 12 * S * ((G n:ℝ)^3/n) / (|a|/16)^2 * (1/R) ≤ C/R := by
    calc _ ≤ 12 * S * (l^3+1) / (|a|/16)^2 * (1/R) := by gcongr
      _ = C/R := by rw [hC]; ring
  -- the two events exclude each other
  have hdis : Disjoint (ET n) (EA n) := Set.disjoint_left.2 fun X h3 h4 => by
    have hW : Win k (G n) i₀ (fun y => f y - f y) := fun y _ z _ _ _ _ _ => by
      simp only [sub_self, abs_zero]; positivity
    obtain ⟨F, h5⟩ := b3 X h3 f hD.cont hW
    obtain ⟨F', h6⟩ := b4 X h4 f hD.cont hW
    exact not_through_around hR (through_additive h5) (around_additive h6)
  have hsub : (Yes f M k n (G n) i₀ ∪ No f M k n (G n) i₀)ᶜ ⊆ (ET n ∪ EA n)ᶜ ∪ (BC ∪ BL) := by
    intro X hX
    by_contra hne
    simp only [mem_union, mem_compl_iff, not_or] at hne hX
    obtain ⟨h3, h4, h5⟩ := hne
    replace h3 := not_and_or.1 h3
    simp only [not_not] at h3
    rcases h3 with h3 | h3
    · refine hX.1 fun g B hg hB hT => ?_
      obtain ⟨F, h6⟩ := b3 X h3 g hg hT.win
      have h7 := fit_through (centred_cont (f := f) hg _) hGn
        (fit_add_const hGn hg (-(g (gp (G n) i₀) - f (gp (G n) i₀))) hB) (through_additive h6)
        (by omega) le_rfl (key X h4 h5 g hg B hB hT)
      rwa [w1] at h7
    · refine hX.2 fun g B hg hB hT => ?_
      obtain ⟨F, h6⟩ := b4 X h3 g hg hT.win
      have h7 := fit_around (centred_cont (f := f) hg _) hGn
        (fit_add_const hGn hg (-(g (gp (G n) i₀) - f (gp (G n) i₀))) hB) (around_additive h6)
        (by omega) le_rfl (key X h4 h5 g hg B hB hT)
      rwa [w1] at h7
  have h10 := (measureReal_mono (μ := iidLaw (densLaw f) n) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [probReal_compl_eq_one_sub ((mT n).union (mA n)), measureReal_union hdis (mA n)] at h10
  linarith

/-- **A point with slope zero.** -/
theorem flat_decided (hd : HasDerivAt f 0 x) (hf : 0 < f x) : Decided f G x := by
  intro M ε hε
  have := hD.prob
  let U : Set (ℕ → ℕ → ℝ) := {c | ∀ i ∈ Finset.range M, ∀ j ∈ Finset.Ioc M (M+M),
    c i j < c i M + c M j}
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    refine isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ => ?_
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hL : Sees U (M+M) := fun c c' h h1 i hi j hj => by
    have hi' := Finset.mem_range.1 hi
    have hj' := Finset.mem_Ioc.1 hj
    rw [← h i j (by omega) hj'.2, ← h i M hi' (by omega), ← h M j hj'.1 hj'.2]
    exact h1 i hi j hj
  obtain ⟨k₀, E, mE, pE, wE⟩ := pilot_window hD hl hG hx hd (show M ≤ M+M by omega) hU hL hε
  have h1 : gaussLaw.real {ξ | modelCost 0 (f x) (1/l) ξ ∈ U} = 1 := by
    have h3 : ∀ᵐ ξ ∂gaussLaw, ξ ∈ {ξ | modelCost 0 (f x) (1/l) ξ ∈ U} := by
      have h2 : ∀ᵐ ξ ∂gaussLaw, ∀ i ∈ Finset.range M, ∀ j ∈ Finset.Ioc M (M+M),
          (∑ l ∈ Finset.Ico i M, ξ l)/((M:ℝ)-i) ≠ (∑ l ∈ Finset.Ico M j, ξ l)/((j:ℝ)-M) := by
        refine (Finset.range M).eventually_all.2 fun i hi =>
          (Finset.Ioc M (M+M)).eventually_all.2 fun j hj => ?_
        rw [ae_iff]
        simp only [ne_eq, not_not]
        exact flat_tie (Finset.mem_range.1 hi) (Finset.mem_Ioc.1 hj).1
      filter_upwards [h2] with ξ h2 i hi j hj
      exact flat_join hf (Finset.mem_range.1 hi) (Finset.mem_Ioc.1 hj).1 (h2 i hi j hj)
    exact (measureReal_congr (eventuallyEqSet_univ.2 h3)).trans probReal_univ
  rw [h1] at pE
  refine ⟨k₀, fun k hk => ?_⟩
  filter_upwards [pE, wE k hk, win_ok hl hG hx M (M+M), win_ok hl hG hx 1 2]
    with n b1 b2 ⟨hGn, w1, w2⟩ ⟨_, v1, v2⟩
  set i₀ := ⌊(G n:ℝ)*x⌋₊
  set st := winStart (G n) M x
  have hsub : (Yes f M k n (G n) i₀ ∪ No f M k n (G n) i₀)ᶜ ⊆ (E n)ᶜ := by
    refine compl_subset_compl.2 fun X hX => Or.inr fun g B hg hB hT hK => ?_
    obtain ⟨F, h2⟩ := b2 X hX g hg hT.win
    obtain ⟨i, hi, hb⟩ := bin_before hGn hB.1 hK (by omega) (by omega)
    obtain ⟨j, hj, -, hb'⟩ := bin_after hGn hB.1 hK (by omega)
    have h3 := hT.ends i i₀ hb (Or.inr rfl)
    have h4 := hT.ends i₀ j hb' (Or.inl rfl)
    rw [← w1] at hb hb' h3 h4 hi hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show st ≤ i by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show st ≤ j by omega)
    have h5 := fit_join (centred_cont (f := f) hg _) hGn
      (fit_add_const hGn hg (-(g (gp (G n) i₀) - f (gp (G n) i₀))) hB) hb hb'
    have h6 := h2 i (Finset.mem_range.2 (by omega)) j (Finset.mem_Ioc.2 ⟨by omega, by omega⟩)
    dsimp only at h6
    linarith
  have h10 := measureReal_mono (μ := iidLaw (densLaw f) n) hsub
  rw [probReal_compl_eq_one_sub (mE n)] at h10
  linarith

theorem point_decided (hd : HasDerivAt f a x) (hf : 0 < f x) : Decided f G x := by
  by_cases ha : a = 0
  · rw [ha] at hd; exact flat_decided hD hl hG hx hd hf
  · exact slope_decided hD hl hG hx hd ha hf

end site

end OracleCount.GridPilot
