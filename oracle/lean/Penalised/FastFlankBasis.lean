module
public import Penalised.FastFlankTree
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! The finite Haar columns form an orthonormal basis. Order by depth to reveal coarser nodes first. See oracle/notes/response-tubes.md, Dyadic rotation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankBasis
open Real Set RefreshFrame FlankWave FlankTree
open scoped Classical

variable {n K m : ℕ} (hm : m = n*2^K)

include hm in
theorem against_flat (c : Fin n) (i : Fin K) (j : Fin (2^i.val)) :
    inner ℝ (wave m (start c i j) (half i)) (flat m (FlankTree.base K c) (2^K)) = 0 := by
  refine orthogonal (inside c i j hm) (c := 1) ?_
  intro k hk
  rw [two] at hk
  exact ite_eq_left ⟨(begins c i j).trans hk.1,hk.2.trans_le (FlankTree.fits c i j)⟩

include hm in
theorem finer_wave (c : Fin n) (i : Fin K) (j : Fin (2^i.val))
    (a : Fin K) (b : Fin (2^a.val)) (h : a < i) :
    inner ℝ (wave m (start c i j) (half i)) (wave m (start c a b) (half a)) = 0 := by
  have hh := finer i h
  have hs := aligned c i j
  have ha := (show width i ∣ width a by rw [← two a]; exact dvd_mul_of_dvd_right hh _).trans
    (aligned c a b)
  refine orthogonal (inside c i j hm) (c := FlankWave.strip (start c a b) (half a) (start c i j) -
    FlankWave.strip (start c a b+half a) (half a) (start c i j)) ?_
  intro k hk
  rw [two] at hk
  exact congrArg₂ (· - ·) (FlankWave.const hs ha hh hk) (FlankWave.const hs (dvd_add ha hh) hh hk)

include hm in
theorem different {u v : Label n K} (hne : u ≠ v) : inner ℝ (vector m u) (vector m v) = 0 := by
  rcases lt_trichotomy u.1 v.1 with h|h|h
  · exact FlankWave.disjoint (support m u) (support m v) (Or.inl (FlankTree.separated u.1 h K))
  · rcases u with ⟨c,x⟩
    rcases v with ⟨d,y⟩
    change c = d at h
    subst d
    rcases x with _|⟨i,j⟩ <;> rcases y with _|⟨a,b⟩
    · exact (hne rfl).elim
    · rw [real_inner_comm]; exact against_flat hm c a b
    · exact against_flat hm c i j
    rcases lt_trichotomy a i with hl|hl|hl
    · exact finer_wave hm c i j a b hl
    · subst a
      refine FlankWave.disjoint (wave_on m (start c i j) (half i)) (wave_on m (start c i b) (half i)) ?_
      rcases lt_trichotomy j b with hj|hj|hj
      · exact Or.inl (distinct c i j hj)
      · exact (hne (by rw [hj])).elim
      exact Or.inr (distinct c i b hj)
    rw [real_inner_comm]
    exact finer_wave hm c a b i j hl
  exact FlankWave.disjoint (support m u) (support m v) (Or.inr (FlankTree.separated v.1 h K))

def unit (m : ℕ) (u : Label n K) := NormedSpace.normalize (vector m u)

include hm in
theorem orthonormal : Orthonormal ℝ (unit (n := n) (K := K) m) := by
  refine ⟨fun u => NormedSpace.norm_normalize (nonzero hm u),?_⟩
  intro u v h
  unfold unit NormedSpace.normalize
  rw [real_inner_smul_left,real_inner_smul_right,different hm h]
  simp

structure System (m n K : ℕ) where
  R : Rotation m
  order : Fin m ≃ Label n K
  sorted : Monotone (depth ∘ order)
  column : ∀ i, R ((EuclideanSpace.basisFun (Fin m) ℝ) i) = unit m (order i)

include hm in
theorem exists_system (h : 0 < m) : Nonempty (System m n K) := by
  let f := (Fintype.equivFinOfCardEq ((FlankTree.card n K).trans hm.symm)).symm
  let e := (Tuple.sort (depth ∘ f)).trans f
  have ho := (orthonormal hm).comp e e.injective
  let _ : Nonempty (Fin m) := ⟨⟨0,h⟩⟩
  let b := OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin,finrank_euclideanSpace_fin])).ge
  let a := EuclideanSpace.basisFun (Fin m) ℝ
  refine ⟨⟨a.equiv b (Equiv.refl _),e,Tuple.monotone_sort (depth ∘ f),?_⟩⟩
  intro i
  rw [OrthonormalBasis.equiv_apply_basis]
  simp [b,OrthonormalBasis.coe_mk]

end OracleCount.Penalised.Extreme.Fast.FlankBasis
