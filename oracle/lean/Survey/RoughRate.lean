import Survey.ClassRate
import Survey.Rough
import PrunedTree.RoughGather
import PrunedTree.RoughLeaf

/-! # The pruned tree for rough densities

V_p(f²) is the roughness of f² of order p, see `Survey/Rough.lean`. If V_(2/3)(f²) is finite, the pruned tree of
`Survey.pruned_rate` loses at most log n (log n / n)^(2/3), up to a constant. See "An older price" in section 6 of
oracle/entries/roughness.md. Such densities are all tame densities with J finite, all with condition (A), and the class of
`Survey.rough`. On this class the first factor log n is not needed. -/

open MeasureTheory Set Filter FirstOrder
noncomputable section
namespace Survey
open OracleCount OracleCount.PrunedTree

/-- The sum whose supremum is the roughness of order p: (spread / length)^p · length, over the intervals of S. -/
def roughSum (p : ℝ) (g : ℝ → ℝ) (S : Finset (ℝ × ℝ)) : ℝ :=
  ∑ I ∈ S, (spread g I.1 I.2 / (I.2 - I.1))^p * (I.2 - I.1)

/-- **The roughness V_p(g)**: the supremum over finitely many disjoint intervals in [0,1]. It is meant for g with
`FiniteRoughness p g`. Otherwise Lean puts 0. -/
def roughness (p : ℝ) (g : ℝ → ℝ) : ℝ := ⨆ S : {S // Disjoint01 S}, roughSum p g S

/-- A density on [0,1] for which f² has a finite roughness of order p. On paper ∫f⁴ < ∞ is part of V_p(f²) < ∞. Here it
is stated, since Lean gives the value 0 to the integral of a function that is not integrable. -/
structure RoughOf (p : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  mass : ∫ x in (0:ℝ)..1, f x = 1
  four : IntegrableOn (fun x => f x ^ 4) (Ioc 0 1)
  rough : FiniteRoughness p fun x => f x ^ 2

/-- **Condition (A)** for g: the sums of order 2/3 are small if the intervals are short together. -/
def ConditionA (g : ℝ → ℝ) : Prop := ∀ ε > 0, ∃ η > 0, ∀ S, Disjoint01 S → ∑ I ∈ S, (I.2 - I.1) ≤ η →
  roughSum (2/3) g S ≤ ε

/-! ### The same notions in the libraries -/

theorem qdens_iff {f : ℝ → ℝ} : SquareRisk.QDens f ↔ Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∫ x in (0:ℝ)..1, f x = 1 ∧
    IntegrableOn (fun x => f x ^ 4) (Ioc 0 1) := by
  refine ⟨fun h => ⟨h.meas, h.nonneg, h.mass, h.int_four⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, ?_, h3⟩⟩
  refine (integrable_norm_rpow_iff h1.aestronglyMeasurable (by norm_num) (by norm_num)).mp ?_
  refine Integrable.congr (f := fun x => f x ^ 4) h4 (ae_of_all _ fun x => ?_)
  change f x ^ 4 = ‖f x‖ ^ (4:ENNReal).toReal
  rw [Real.norm_of_nonneg (h2 x), show (4:ENNReal).toReal = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]

theorem RoughOf.qdens {p : ℝ} {f : ℝ → ℝ} (h : RoughOf p f) : SquareRisk.QDens f :=
  qdens_iff.mpr ⟨h.meas, h.nonneg, h.mass, h.four⟩

theorem RoughOf.of_qdens {p : ℝ} {f : ℝ → ℝ} (h : SquareRisk.QDens f) (hr : FiniteRoughness p fun x => f x ^ 2) :
    RoughOf p f := by
  obtain ⟨h1, h2, h3, h4⟩ := qdens_iff.mp h
  exact ⟨h1, h2, h3, h4, hr⟩

theorem RoughOf.le {p : ℝ} {f : ℝ → ℝ} (h : RoughOf p f) :
    RoughRisk.RoughLE (SquareRisk.sq f) p (roughness p fun x => f x ^ 2) := by
  obtain ⟨V, hV⟩ := h.rough
  refine (roughLE_iff h.qdens.int_two).mpr fun S hS => ?_
  exact le_ciSup (f := fun S : {S // Disjoint01 S} => roughSum p (fun x => f x ^ 2) S)
    ⟨V, by rintro _ ⟨S, rfl⟩; exact hV S.1 S.2⟩ ⟨S, hS⟩

theorem FiniteRoughness.iff {p : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 1)) :
    FiniteRoughness p g ↔ ∃ V, RoughRisk.RoughLE g p V := exists_congr fun _ => (roughLE_iff hg).symm

/-- For p = 2/3 a summand is the power 2/3 of the distance of g from its average. -/
theorem roughSum_eq {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 1)) {S : Finset (ℝ × ℝ)} (hS : Disjoint01 S) :
    roughSum (2/3) g S = RoughRisk.rough g S := by
  rw [roughSum, sum_bias hg _ hS, RoughRisk.rough]
  refine Finset.sum_congr rfl fun I hI => ?_
  have h1 := sub_pos.mpr (hS.inside I hI).2.1
  have h2 : (I.2 - I.1)^(1/3:ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
  rw [show (2/3:ℝ)/2 = 1/3 by norm_num, show (1:ℝ) - 2/3 = 1/3 by norm_num,
    Real.div_rpow (SharpRisk.bias_nonneg (hS.inside I hI).2.1.le) h1.le, div_mul_cancel₀ _ h2]

theorem RoughOf.of_noGather {f : ℝ → ℝ} (h : SquareRisk.QDens f) (hA : RoughRisk.NoGather (SquareRisk.sq f)) :
    RoughOf (2/3) f := by
  obtain ⟨V, hV⟩ := Good.bounded_of_noGather h.int_two (by simpa only [← pow_mul, SquareRisk.sq] using h.int_four) hA
  refine .of_qdens h ⟨V, fun S hS => ?_⟩
  change roughSum (2/3) _ S ≤ _
  rw [roughSum_eq h.int_two hS]
  exact hV S ⟨hS.inside, hS.disjoint⟩

theorem RoughOf.le_two_thirds {f : ℝ → ℝ} (h : RoughOf (2/3) f) (S) (hS : RoughRisk.Family S) :
    RoughRisk.rough (SquareRisk.sq f) S ≤ roughness (2/3) fun x => f x ^ 2 := by
  have := (roughLE_iff h.qdens.int_two).mp h.le S ⟨hS.sub, hS.disj⟩
  change roughSum (2/3) _ S ≤ _ at this
  rwa [roughSum_eq h.qdens.int_two ⟨hS.sub, hS.disj⟩] at this

/-! ### Which densities -/

/-- **The class of `Survey.rough`** is in the one with p = 2/3. -/
theorem Rough.two_thirds {f : ℝ → ℝ} (h : Rough f) : RoughOf (2/3) f := by
  obtain ⟨p, hp, V, hV⟩ := h.rough
  refine .of_qdens h.qdens ⟨V^(2/(3*p)), fun S hS => ?_⟩
  change roughSum (2/3) _ S ≤ _
  rw [roughSum_eq h.qdens.int_two hS]
  exact Good.rough_power hp ((roughLE_iff h.qdens.int_two).mpr hV) S ⟨hS.inside, hS.disjoint⟩

/-- **Condition (A)** implies that V_(2/3)(f²) is finite. -/
theorem ConditionA.two_thirds {f : ℝ → ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (h4 : IntegrableOn (fun x => f x ^ 4) (Ioc 0 1)) (h : ConditionA fun x => f x ^ 2) : RoughOf (2/3) f := by
  have hq := qdens_iff.mpr ⟨hm, h0, h1, h4⟩
  have hA : RoughRisk.NoGather fun x => f x ^ 2 := fun ε hε => by
    obtain ⟨η, hη, h⟩ := h ε hε
    refine ⟨η, hη, fun S hS hl => ?_⟩
    rw [← roughSum_eq hq.int_two ⟨hS.sub, hS.disj⟩]
    exact h S ⟨hS.sub, hS.disj⟩ hl
  exact .of_noGather hq hA

/-- **Tame densities with J finite.** -/
theorem tame_two_thirds.{u, v} (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] (hL : TameBins.OMinimal L) {f : ℝ → ℝ}
    (hf : TameBins.DefinableFun L f) (h0 : ∀ x, 0 ≤ f x) (h2 : MemLp f 2 (volume.restrict (Ioc 0 1)))
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hJ : FiniteJ f) : RoughOf (2/3) f := by
  obtain ⟨hm, hP, -⟩ := TameRisk.tamePieces L hL f hf
  obtain ⟨hq, hA⟩ := TameRisk.piecesCheap f ⟨hm, h0, h2, h1⟩ hP hJ
  exact .of_noGather hq hA

/-- The pole (1-β) x^(-β) for β < 1/4. -/
theorem pole_two_thirds {β : ℝ} (h0 : 0 < β) (h1 : β < 1/4) : RoughOf (2/3) (pole β) := by
  obtain ⟨hq, hA⟩ := TameRisk.piecesCheap _ (TameRisk.Shape.pow_dens (by linarith)) (TameRisk.Shape.pow_pieces h0)
    ((TameRisk.Shape.pow_finite h0 (by linarith)).mpr h1)
  exact .of_noGather hq hA

/-! ### The mean loss -/

/-- The bounds of `Survey.rough_rate` for every rule with the bound of `Survey.pruned_tree`. -/
theorem TreeBound.rough {lam : ℝ} {B : ∀ n, Sample n → Bins} (hlam : 60000 ≤ lam) (h4 : TreeBound lam B) :
    (∀ p ≥ 2/3, ∀ f, RoughOf p f → ∀ n ≥ 1, Integrable (fun X => loss f (hist X (B n X))) (samples f n)) ∧
    (∀ f, RoughOf (2/3) f → ∀ n : ℕ, 2 ≤ n → ∫ X, loss f (hist X (B n X)) ∂samples f n ≤
      (5600 * lam + 216) * (1 + roughness (2/3) fun x => f x ^ 2)^(3/2:ℝ) * Real.log n *
        (Real.log n / n)^(2/3:ℝ)) ∧
    ∀ p > 2/3, ∀ f, RoughOf p f → ∀ n : ℕ, 2 ≤ n → ∫ X, loss f (hist X (B n X)) ∂samples f n ≤
      (8400 * lam * (3*p/(3*p-2)) + 96) * (1 + (roughness p fun x => f x ^ 2)^(1/p)) * (Real.log n / n)^(2/3:ℝ) := by
  have hm {p : ℝ} {f : ℝ → ℝ} (hf : RoughOf p f) : MemLp f 2 (volume.restrict (Icc 0 1)) := by
    rw [unit_eq]; exact hf.qdens.memLp
  refine ⟨fun p _ f hf n hn => (h4 f (fun x _ => hf.nonneg x) hf.mass (hm hf) n hn).1,
    fun f hf n hn => ?_, fun p hp f hf n hn => ?_⟩
  · obtain ⟨T, hT, hc⟩ := Good.rough_tree hf.qdens hf.le_two_thirds hn
    refine ((h4 f (fun x _ => hf.nonneg x) hf.mass (hm hf) n (by omega)).2 T hT).trans ?_
    rw [cost_eq hT hf.mass (hm hf)]
    exact Good.absorb_rest (Good.nonneg_of_rough hf.le_two_thirds) hn (by linarith)
      (Good.square_bound hf.qdens hf.le_two_thirds) hc
  · obtain ⟨T, hT, hc⟩ := Good.power_tree hf.qdens hp hf.le hn
    have hW := Good.order_nonneg hf.le
    refine ((h4 f (fun x _ => hf.nonneg x) hf.mass (hm hf) n (by omega)).2 T hT).trans ?_
    rw [cost_eq hT hf.mass (hm hf)]
    refine Good.absorb_power hn (by linarith) (Real.rpow_nonneg hW _) ?_ hc
    have h5 := Good.square_bound hf.qdens (Good.rough_power hp hf.le)
    rwa [← Real.rpow_mul hW, show 2/(3*p)*(3/2) = 1/p by field_simp] at h5

/-- **The pruned tree for rough densities.** Let lam ≥ 60000. There is a pruned tree B, in the sense of
`Survey.pruned_rate`, with the following mean loss for every n ≥ 2.

* If V = V_(2/3)(f²) is finite, at most (5600 lam + 216) (1+V)^(3/2) log n (log n / n)^(2/3).
* If W = V_p(f²) is finite for some p > 2/3, at most (8400 lam 3p/(3p-2) + 96) (1+W^(1/p)) (log n / n)^(2/3).

B does not depend on f or p, and f enters the bounds only through V and W. -/
theorem rough_rate {lam : ℝ} (hlam : 60000 ≤ lam) : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ PrunedRule lam B ∧
    (∀ p ≥ 2/3, ∀ f, RoughOf p f → ∀ n ≥ 1, Integrable (fun X => loss f (hist X (B n X))) (samples f n)) ∧
    (∀ f, RoughOf (2/3) f → ∀ n : ℕ, 2 ≤ n → ∫ X, loss f (hist X (B n X)) ∂samples f n ≤
      (5600 * lam + 216) * (1 + roughness (2/3) fun x => f x ^ 2)^(3/2:ℝ) * Real.log n *
        (Real.log n / n)^(2/3:ℝ)) ∧
    ∀ p > 2/3, ∀ f, RoughOf p f → ∀ n : ℕ, 2 ≤ n → ∫ X, loss f (hist X (B n X)) ∂samples f n ≤
      (8400 * lam * (3*p/(3*p-2)) + 96) * (1 + (roughness p fun x => f x ^ 2)^(1/p)) * (Real.log n / n)^(2/3:ℝ) := by
  obtain ⟨B, h1, -, h3, h4⟩ := pruned_tree hlam
  exact ⟨B, h1, h3, TreeBound.rough hlam h4⟩

/-- **One rule for all these densities.** On the class of `Survey.rough` its mean loss is at most C (log n / n)^(2/3). For
a tame density with J finite it is at most C log n (log n / n)^(2/3). Here C depends on f. -/
theorem rough_classes.{u, v} : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ PrunedRule 60000 B ∧
    (∀ f, Rough f → ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ C * (Real.log n / n)^(2/3:ℝ)) ∧
    ∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], TameBins.OMinimal L → ∀ f, TameBins.DefinableFun L f →
      (∀ x, 0 ≤ f x) → MemLp f 2 (volume.restrict (Ioc 0 1)) → ∫ x in (0:ℝ)..1, f x = 1 → FiniteJ f →
      ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
        ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ C * Real.log n * (Real.log n / n)^(2/3:ℝ) := by
  obtain ⟨B, h1, h2, -, h3, h4⟩ := rough_rate le_rfl
  refine ⟨B, h1, h2, fun f hf => ?_, fun L _ hL f hf h0 h5 h6 hJ =>
    ⟨_, h3 f (tame_two_thirds L hL hf h0 h5 h6 hJ)⟩⟩
  obtain ⟨p, hp, hr⟩ := hf.rough
  exact ⟨_, h4 p hp f ⟨hf.meas, hf.nonneg, hf.mass, hf.four, hr⟩⟩

end Survey
