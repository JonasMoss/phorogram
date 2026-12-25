module

public import TameBins.Definable

/-!
# A small calculus of definable predicates and functions

A context is a finite product of copies of `ℝ`, written `ℝ`, `ℝ × ℝ`, `(ℝ × ℝ) × ℝ` and so on.
`Def L P` says that the predicate `P` on a context is definable with real parameters, and `DFun L f`
that the function `f` from a context to `ℝ` is definable. Quantifiers take the last variable away.
The tactic `definable` proves such goals from the shape of the formula.
-/

open Set FirstOrder Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins

universe u v

/-- A finite product of copies of the real line. -/
class Ctx (Γ : Type) where
  ι : Type
  fin : Finite ι
  e : Γ ≃ (ι → ℝ)

attribute [instance] Ctx.fin

instance : Ctx ℝ := ⟨Unit, inferInstance, (Equiv.funUnique Unit ℝ).symm⟩

instance {Γ : Type} [Ctx Γ] : Ctx (Γ × ℝ) where
  ι := Option (Ctx.ι Γ)
  fin := inferInstance
  e :=
    { toFun := fun p i => i.elim p.2 (Ctx.e p.1)
      invFun := fun w => (Ctx.e.symm (w ∘ some), w none)
      left_inv := fun p => Prod.ext (Ctx.e.symm_apply_apply p.1) rfl
      right_inv := fun w => funext fun i => by cases i <;> simp }

variable (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] {Γ : Type} [Ctx Γ]

/-- The predicate is definable with real parameters. -/
def Def (P : Γ → Prop) : Prop :=
  (univ : Set ℝ).Definable L {w : Ctx.ι Γ → ℝ | P (Ctx.e.symm w)}

/-- The function is definable with real parameters. -/
def DFun (f : Γ → ℝ) : Prop :=
  (univ : Set ℝ).DefinableFun L fun w : Ctx.ι Γ → ℝ => f (Ctx.e.symm w)

variable {L} {P Q : Γ → Prop} {f g : Γ → ℝ}

/-! ## Logic -/

protected theorem Def.and (hP : Def L P) (hQ : Def L Q) : Def L fun x => P x ∧ Q x := hP.inter hQ

protected theorem Def.or (hP : Def L P) (hQ : Def L Q) : Def L fun x => P x ∨ Q x := hP.union hQ

protected theorem Def.not (hP : Def L P) : Def L fun x => ¬P x := hP.compl

protected theorem Def.congr (hP : Def L P) (h : ∀ x, Q x ↔ P x) : Def L Q :=
  (funext fun x => propext (h x) : Q = P) ▸ hP

protected theorem Def.imp (hP : Def L P) (hQ : Def L Q) : Def L fun x => P x → Q x :=
  (hP.not.or hQ).congr fun _ => imp_iff_not_or

protected theorem Def.ex {P : Γ → ℝ → Prop} (h : Def L fun p : Γ × ℝ => P p.1 p.2) :
    Def L fun x => ∃ y, P x y := by
  have h1 := Set.Definable.image_comp h (some : Ctx.ι Γ → Option (Ctx.ι Γ))
  unfold Def
  convert h1 using 1
  ext w
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨fun i => i.elim y w, hy, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u none, hu⟩

protected theorem Def.all {P : Γ → ℝ → Prop} (h : Def L fun p : Γ × ℝ => P p.1 p.2) :
    Def L fun x => ∀ y, P x y :=
  (Def.ex (P := fun x y => ¬P x y) h.not).not.congr fun x => by simp

/-! ## Functions -/

theorem DFun.of_graph (h : Def L fun p : Γ × ℝ => f p.1 = p.2) : DFun L f := by
  unfold DFun Set.DefinableFun
  unfold Def at h
  convert h using 1
  ext w
  simp only [Function.tupleGraph, Ctx.e, Function.comp_def, mem_ofPred_eq]
  exact Iff.rfl

protected theorem DFun.const (c : ℝ) : DFun L fun _ : Γ => c :=
  L.definableFun_const _ (mem_univ c)

protected theorem DFun.last : DFun L fun p : Γ × ℝ => p.2 :=
  Set.DefinableFun.proj L (i := (none : Option (Ctx.ι Γ)))

protected theorem DFun.up (h : DFun L f) : DFun L fun p : Γ × ℝ => f p.1 :=
  Set.DefinableFun.comp (g := fun w : Option (Ctx.ι Γ) → ℝ => w ∘ some)
    (fun i => Set.DefinableFun.proj L (i := some i)) h

protected theorem DFun.var : DFun L fun x : ℝ => x :=
  Set.DefinableFun.proj L (i := ())

protected theorem DFun.comp {f : ℝ → ℝ} (hf : DFun L f) (hg : DFun L g) : DFun L fun x => f (g x) :=
  Set.DefinableFun.comp (g := fun (w : Ctx.ι Γ → ℝ) (_ : Unit) => g (Ctx.e.symm w))
    (fun _ => hg) hf

/-- Substitution of two functions in a relation. -/
protected theorem Def.subst {R : ℝ → ℝ → Prop}
    (hR : (univ : Set ℝ).Definable L {w : Fin 2 → ℝ | R (w 0) (w 1)})
    (hf : DFun L f) (hg : DFun L g) : Def L fun x => R (f x) (g x) :=
  Set.Definable.preimage_map
    (F := fun (w : Ctx.ι Γ → ℝ) => ![f (Ctx.e.symm w), g (Ctx.e.symm w)])
    (fun i => by fin_cases i; exacts [hf, hg]) hR

/-- Substitution of two functions in an operation. -/
theorem DFun.subst {R : ℝ → ℝ → ℝ}
    (hR : (univ : Set ℝ).Definable L {w : Fin 3 → ℝ | R (w 0) (w 1) = w 2})
    (hf : DFun L f) (hg : DFun L g) : DFun L fun x => R (f x) (g x) := by
  refine .of_graph (Set.Definable.preimage_map
    (F := fun (w : Option (Ctx.ι Γ) → ℝ) =>
      ![f (Ctx.e.symm (w ∘ some)), g (Ctx.e.symm (w ∘ some)), w none])
    (fun i => ?_) hR)
  fin_cases i
  exacts [hf.up, hg.up, DFun.last]

protected theorem Def.eq (hf : DFun L f) (hg : DFun L g) : Def L fun x => f x = g x :=
  Set.DefinableFun.ofPred_eq hf hg

section
variable (hL : OMinimal L)
include hL

protected theorem Def.lt (hf : DFun L f) (hg : DFun L g) : Def L fun x => f x < g x :=
  Def.subst (R := (· < ·)) hL.lt hf hg

protected theorem Def.le (hf : DFun L f) (hg : DFun L g) : Def L fun x => f x ≤ g x :=
  (Def.lt hL hg hf).not.congr fun _ => not_lt.symm

protected theorem DFun.add (hf : DFun L f) (hg : DFun L g) : DFun L fun x => f x + g x :=
  DFun.subst (R := (· + ·)) hL.add hf hg

protected theorem DFun.mul (hf : DFun L f) (hg : DFun L g) : DFun L fun x => f x * g x :=
  DFun.subst (R := (· * ·)) hL.mul hf hg

protected theorem DFun.neg (hf : DFun L f) : DFun L fun x => -f x := by
  simpa using DFun.mul hL (.const (-1)) hf

protected theorem DFun.sub (hf : DFun L f) (hg : DFun L g) : DFun L fun x => f x - g x := by
  simpa [sub_eq_add_neg] using DFun.add hL hf (.neg hL hg)

protected theorem DFun.sq (hf : DFun L f) : DFun L fun x => f x ^ 2 := by
  simpa [pow_two] using DFun.mul hL hf hf

protected theorem DFun.inv (hf : DFun L f) : DFun L fun x => (f x)⁻¹ := by
  refine .of_graph (Def.congr (((Def.eq hf.up (.const 0)).and (.eq .last (.const 0))).or
    (.eq (.mul hL hf.up .last) (.const 1))) fun p => ?_)
  constructor
  · intro h
    rcases eq_or_ne (f p.1) 0 with h0 | h0
    · exact Or.inl ⟨h0, by rw [← h, h0, inv_zero]⟩
    · exact Or.inr (by rw [← h, mul_inv_cancel₀ h0])
  · rintro (⟨h1, h2⟩ | h)
    · rw [h1, h2, inv_zero]
    · exact (eq_inv_of_mul_eq_one_right h).symm

protected theorem DFun.div (hf : DFun L f) (hg : DFun L g) : DFun L fun x => f x / g x := by
  simpa [div_eq_mul_inv] using DFun.mul hL hf (.inv hL hg)

protected theorem DFun.abs (hf : DFun L f) : DFun L fun x => |f x| := by
  refine .of_graph (Def.congr (((Def.le hL (.const 0) hf.up).and (.eq hf.up .last)).or
    ((Def.lt hL hf.up (.const 0)).and (.eq (.neg hL hf.up) .last))) fun p => ?_)
  rcases le_or_gt 0 (f p.1) with h | h
  · simp [abs_of_nonneg h, h, h.not_gt]
  · simp [abs_of_neg h, h, h.not_ge]

end

/-! ## The tactic -/

/-- Proves `Def L P` and `DFun L f` by the shape of `P` and `f`. -/
macro "definable" : tactic => `(tactic| repeat' first
  | assumption
  | exact DFun.const _
  | exact DFun.var
  | exact DFun.last
  | exact DFun.up DFun.var
  | exact DFun.up DFun.last
  | exact DFun.up (DFun.up DFun.var)
  | exact DFun.up (DFun.up DFun.last)
  | exact DFun.up (DFun.up (DFun.up DFun.var))
  | exact DFun.up (DFun.up (DFun.up DFun.last))
  | exact DFun.up (DFun.up (DFun.up (DFun.up DFun.var)))
  | exact DFun.up (DFun.up (DFun.up (DFun.up DFun.last)))
  | exact DFun.up (DFun.up (DFun.up (DFun.up (DFun.up DFun.var))))
  | refine Def.lt (by assumption) ?_ ?_
  | refine Def.le (by assumption) ?_ ?_
  | refine Def.eq ?_ ?_
  | refine Def.and ?_ ?_
  | refine Def.or ?_ ?_
  | refine Def.not ?_
  | refine Def.ex ?_
  | refine Def.all ?_
  | refine Def.imp ?_ ?_
  | refine DFun.add (by assumption) ?_ ?_
  | refine DFun.sub (by assumption) ?_ ?_
  | refine DFun.mul (by assumption) ?_ ?_
  | refine DFun.div (by assumption) ?_ ?_
  | refine DFun.neg (by assumption) ?_
  | refine DFun.inv (by assumption) ?_
  | refine DFun.sq (by assumption) ?_
  | refine DFun.abs (by assumption) ?_
  | refine DFun.comp ?_ ?_)

/-! ## The derivative -/

theorem hasDerivAt_iff_forall {f : ℝ → ℝ} {x y : ℝ} : HasDerivAt f y x ↔ ∀ ε, 0 < ε →
    ∃ δ, 0 < δ ∧ ∀ h, |h| < δ → |f (x + h) - f x - h * y| ≤ ε * |h| := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  refine forall_congr' fun ε => imp_congr_right fun _ => ?_
  rw [Metric.eventually_nhds_iff]
  simp only [dist_zero_right, Real.norm_eq_abs, smul_eq_mul]

section
variable (hL : OMinimal L) {f : ℝ → ℝ}
include hL

protected theorem Def.hasDerivAt (hf : DFun L f) : Def L fun p : ℝ × ℝ => HasDerivAt f p.2 p.1 := by
  refine Def.congr ?_ fun p => hasDerivAt_iff_forall
  definable

protected theorem Def.differentiableAt (hf : DFun L f) : Def L fun x => DifferentiableAt ℝ f x :=
  (Def.ex (P := fun x y => HasDerivAt f y x) (Def.hasDerivAt hL hf)).congr fun _ =>
    ⟨fun h => ⟨_, h.hasDerivAt⟩, fun ⟨_, h⟩ => h.differentiableAt⟩

protected theorem DFun.deriv (hf : DFun L f) : DFun L (deriv f) := by
  have h1 := Def.hasDerivAt hL hf
  have h2 : Def L fun p : ℝ × ℝ => ∃ y, HasDerivAt f y p.1 := by
    refine Def.congr ?_ fun p => exists_congr fun y => hasDerivAt_iff_forall
    definable
  refine .of_graph (Def.congr (h1.or (h2.not.and (.eq .last (.const 0)))) fun p => ?_)
  by_cases h : DifferentiableAt ℝ f p.1
  · have h3 : ∃ y, HasDerivAt f y p.1 := ⟨_, h.hasDerivAt⟩
    simp only [h3, not_true_eq_false, false_and, or_false]
    exact ⟨fun h' => h' ▸ h.hasDerivAt, fun h' => h'.deriv⟩
  · have h3 : ¬∃ y, HasDerivAt f y p.1 := fun ⟨_, h'⟩ => h h'.differentiableAt
    have h4 : ¬HasDerivAt f p.2 p.1 := fun h' => h h'.differentiableAt
    simp only [h3, h4, not_false_eq_true, true_and, false_or, deriv_zero_of_not_differentiableAt h]
    exact eq_comm

end

/-- The logarithm is definable if the exponential function is. -/
protected theorem DFun.log (hL : OMinimal L) (he : DFun L Real.exp) : DFun L Real.log := by
  refine .of_graph (Def.congr (P := fun p : ℝ × ℝ =>
    (p.1 = 0 ∧ p.2 = 0) ∨ (¬p.1 = 0 ∧ Real.exp p.2 = |p.1|)) (by definable) fun p => ?_)
  rcases eq_or_ne p.1 0 with h | h
  · simp [h, eq_comm]
  · simp only [h, false_and, false_or, not_false_eq_true, true_and]
    constructor
    · intro h'; rw [← h', Real.exp_log_eq_abs h]
    · intro h'; rw [← Real.log_abs, ← h', Real.log_exp]

/-! ## The link to the statements -/

theorem DefinableFun.dfun {f : ℝ → ℝ} (h : DefinableFun L f) : DFun L f := by
  have := Set.Definable.preimage_comp (fun i : Fin 2 => if i = 0 then some () else none) h
  exact .of_graph this

theorem DFun.definableFun {f : ℝ → ℝ} (h : DFun L f) : DefinableFun L f := by
  have := Set.Definable.preimage_comp
    (fun i : Option Unit => (if i = none then 1 else 0 : Fin 2)) h
  unfold DefinableFun
  convert this using 1
  ext w
  exact Iff.rfl

theorem Def.definable₁ {P : ℝ → Prop} (h : Def L P) :
    (univ : Set ℝ).Definable₁ L {x | P x} :=
  Set.Definable.preimage_comp (fun _ : Unit => (0 : Fin 1)) h

end TameBins
