module
public import HaarRisk.Truncate
public import HaarRisk.Refine
public import HaarRisk.FiniteTrees
public import HaarRisk.TreeBias
public import HaarRisk.Fractions
import Mathlib.Tactic

/-! Finite approximation of the recursive oracle, pathwise in the noise primitive. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk

variable {η d b : ℝ} {D : ℝ → ℝ → Finset ℝ} {f g : ℝ → ℝ}

def objective (f B : ℝ → ℝ) (m : ℝ) (T : Tree) :=
  T.fold (fun _ _ _ => 0) (treeCost f B m) 0 1

theorem floor_min (D : ℝ → ℝ → Finset ℝ) (η : ℝ) {a : ℝ} (ha : 0 < a)
    (hw : a ≤ 1) (cost : Tree → ℝ) :
    ∃ U ∈ floorTrees D η a 0 1, ∀ T ∈ floorTrees D η a 0 1, cost U ≤ cost T := by
  classical
  have h := floorTrees_finite D η ha 0 1
  have hl : Tree.leaf ∈ floorTrees D η a 0 1 :=
    ⟨zero_lt_one,trivial,by simpa [Tree.bins] using hw⟩
  obtain ⟨U,hU,hu⟩ := Finset.exists_min_image h.toFinset cost
    ⟨Tree.leaf,h.mem_toFinset.mpr hl⟩
  exact ⟨U,h.mem_toFinset.mp hU,fun T ht => hu T (h.mem_toFinset.mpr ht)⟩

/-- Every minimizer over the finite class competes against all finite trees. -/
theorem floor_competes (hD : SobolevSignal f g) (B : ℝ → ℝ) (m : ℝ)
    (hη : 0 < η) (hw : η*d ≤ 1) {U T : Tree}
    (ho : ∀ V ∈ floorTrees D η (η*d) 0 1, objective f B m U ≤ objective f B m V)
    (hv : T.Valid η 0 1) (ha : T.Allowed D 0 1) :
    objective f B m U ≤ objective f B m T + treeEnergy g m d 0 1 := by
  obtain ⟨V,_,hv',ha',hf,hc⟩ := truncate_tree hη (by simpa using hw : η*d ≤ 1-0) hv ha
  exact (ho V ⟨hv',ha',hf⟩).trans (hc (treeCost f B m) (treeEnergy g m d)
    (fun _ _ _ h _ => treeEnergy_nonneg h.le)
    (fun l t r _ _ _ _ => (treeEnergy_add hD l t r).symm)
    (fun _ _ _ _ _ _ h _ hd => treeCost_short hD B h hd))

/-- The additional noise charge is a single disjoint family, even when the
comparison ranges over all unrestricted competitors. -/
theorem band_competes (hD : SobolevSignal f g) (B : ℝ → ℝ) (m : ℝ)
    (hη : 0 < η) (hd : 0 < d) (hw : η*d ≤ 1) (hb : d ≤ b)
    (hs : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ t ∈ D x y,
      x < t ∧ t < y ∧ η*(y-x) ≤ t-x ∧ η*(y-x) ≤ y-t) :
    ∃ U ∈ floorTrees D η (η*d) 0 1, (∀ e ∈ U.bins 0 1, e.2-e.1 ≤ b) ∧
      ∃ J : Bins, J ⊆ U.bins 0 1 ∧ (∀ e ∈ J, η*b ≤ e.2-e.1 ∧ e.2-e.1 ≤ b) ∧
      ∀ T : Tree, T.Valid η 0 1 → T.Allowed D 0 1 →
        objective f B m U ≤ objective f B m T + treeEnergy g m d 0 1 +
          ∑ e ∈ J, (B e.2 - B e.1)^2/(e.2-e.1) := by
  obtain ⟨V,⟨hv,ha,hf⟩,ho⟩ := floor_min D η (mul_pos hη hd) hw (objective f B m)
  obtain ⟨U,_,hu,hu',hw',J,hJ,hJ',hc⟩ :=
    refine_band hη (hd.trans_le hb) (mul_le_mul_of_nonneg_left hb hη.le) hs
      le_rfl le_rfl hv ha hf
  refine ⟨U,⟨hu,hu',fun e he => (hw' e he).1⟩,fun e he => (hw' e he).2,J,hJ,hJ',?_⟩
  intro T ht ht'
  have h := hc (fun x y => m^2 * bias f x y) (fun x y => (B y-B x)^2/(y-x))
    (fun x t y _ h1 h2 _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (bias_split_le hD.cont h1 h2) (sq_nonneg m))
    (fun x y _ h _ => div_nonneg (sq_nonneg _) (sub_nonneg.mpr h.le))
  exact h.trans (add_le_add (floor_competes hD B m hη hw ho ht ht') le_rfl)

end OracleCount.HaarRisk
