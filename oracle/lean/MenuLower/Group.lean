module

public import MeshExcess.LowerMain

/-! # Unequal groups of standard normal variables

`gaussLaw_gap`: sums over consecutive groups of any sizes, scaled to variance one, are again
independent standard normal variables. So the path at the points of an uneven mesh of multiples of d
has the law of the path on the mesh with cells of width d, seen at these points. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.MenuLower
open SharpRisk MeshExcess

variable {q : ℕ → ℕ}

/-- Scaled sums over the groups q l, …, q (l+1) - 1. -/
def gapSum (q : ℕ → ℕ) (g : ℕ → ℝ) (l : ℕ) : ℝ :=
  (√(q (l+1) - q l : ℕ))⁻¹ * ∑ r : Fin (q (l+1) - q l), g (q l + r)

theorem gapSum_measurable (q : ℕ → ℕ) : Measurable (gapSum q) := by
  unfold gapSum; fun_prop

theorem gaussLaw_gap (hq : StrictMono q) : gaussLaw.map (gapSum q) = gaussLaw := by
  have hinj : Function.Injective fun p : (l : ℕ) × Fin (q (l+1) - q l) => q p.1 + p.2 := by
    rintro ⟨a, r⟩ ⟨b, s⟩ h
    dsimp only at h
    have hr := r.isLt
    have hs := s.isLt
    have hab : a = b := by
      rcases lt_trichotomy a b with h1 | h1 | h1
      · have := hq.monotone (show a+1 ≤ b from h1); omega
      · exact h1
      · have := hq.monotone (show b+1 ≤ a from h1); omega
    subst hab
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => gaussianReal 0 1) hinj
  have h2 := Measure.infinitePi_map_piCurry (X := fun (l : ℕ) (_ : Fin (q (l+1) - q l)) => ℝ)
    fun _ _ => gaussianReal 0 1
  have h3 := Measure.infinitePi_map_pi
    (μ := fun l : ℕ => Measure.infinitePi fun _ : Fin (q (l+1) - q l) => gaussianReal 0 1)
    (f := fun l y => (√(q (l+1) - q l : ℕ))⁻¹ * ∑ r : Fin (q (l+1) - q l), y r)
    (fun _ => by fun_prop)
  have h4 (l : ℕ) : (Measure.infinitePi fun _ : Fin (q (l+1) - q l) => gaussianReal 0 1).map
      (fun y => (√(q (l+1) - q l : ℕ))⁻¹ * ∑ r : Fin (q (l+1) - q l), y r) =
        gaussianReal 0 1 := by
    have hl : 0 < q (l+1) - q l := Nat.sub_pos_of_lt (hq (Nat.lt_succ_self l))
    set w := q (l+1) - q l
    have h := gauss_sum (Finset.univ : Finset (Fin w))
    rw [show (fun y : Fin w → ℝ => (√w)⁻¹ * ∑ r : Fin w, y r) =
      (fun x => (√w)⁻¹ * x) ∘ fun y => ∑ r : Fin w, y r from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), h.map_eq, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      have : (w:ℝ) ≠ 0 := by positivity
      simp [this]
  simp only [h4] at h3
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h3
  exact h3

/-- The uneven mesh with points q l d. -/
def gapMesh (q : ℕ → ℕ) (d : ℝ) (l : ℕ) : ℝ := evenMesh d (q l)

/-- The path on the uneven mesh is the path on the even mesh at its points. -/
theorem path_gap (hq : StrictMono q) (h0 : q 0 = 0) {d : ℝ} (hd : 0 < d) (g : ℕ → ℝ) (l : ℕ) :
    path (gapMesh q d) (gapSum q g) l = path (evenMesh d) g (q l) := by
  have e (l : ℕ) : path (evenMesh d) g l = √d * ∑ i ∈ Finset.range l, g i := by
    simp only [path, evenMesh_gap, Finset.mul_sum]
  induction l with
  | zero => simp [path, h0]
  | succ l ih =>
    have hl := hq (Nat.lt_succ_self l)
    have hw : 0 < q (l+1) - q l := Nat.sub_pos_of_lt hl
    have hw' : (0:ℝ) < (q (l+1) - q l : ℕ) := by exact_mod_cast hw
    have hg : gapMesh q d (l+1) - gapMesh q d l = (q (l+1) - q l : ℕ) * d := by
      rw [Nat.cast_sub hl.le]; simp only [gapMesh, evenMesh]; ring
    have hs : ∑ r : Fin (q (l+1) - q l), g (q l + r) = ∑ i ∈ Finset.Ico (q l) (q (l+1)), g i := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_range]
    rw [path_succ, ih, hg, gapSum, hs, e, e, Real.sqrt_mul hw'.le,
      ← Finset.sum_range_add_sum_Ico _ hl.le]
    have : √((q (l+1) - q l : ℕ):ℝ) ≠ 0 := (Real.sqrt_pos.2 hw').ne'
    field_simp

/-- Bin costs of the uneven mesh in terms of the model. -/
theorem binCost_gap (hq : StrictMono q) (h0 : q 0 = 0) {d : ℝ} (hd : 0 < d) (g : ℕ → ℝ) {i j : ℕ}
    (h : i < j) : binCost (gapMesh q d) (path (gapMesh q d) (gapSum q g)) i j =
      modelCost 1 1 d g (q i) (q j) := by
  rw [← binCost_even hd g (hq h), binCost, binCost, path_gap hq h0 hd, path_gap hq h0 hd]
  rfl

end OracleCount.MenuLower
