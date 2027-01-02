module
public import Penalised.FastCombFine
public import Penalised.FastRigidityConcentration
import Mathlib.Tactic

/-! Pass from affine bridge increments to the constrained score frame. Shared path anchors follow from the zero sums on each coarse cell. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombFrame
open Real Set PressureGrid PressureGaussian CombMesh CombSignal RigidityConcentration
open scoped Classical

variable {m n q : ℕ} {G : Grid m} {T : Vec n → Vec m} {l r t : ℝ}

/-- The revealed inputs are fixed here. The columns of the bridge map
can be any contraction with the indicated support and coarse sums. -/
structure Family (G : Grid m) (q : ℕ) (T : Vec n → Vec m) (l r : ℝ) : Prop where
  count : 0 < q
  coarse : step q G.step ≤ 1/2
  lo : 0 ≤ l
  hi : r ≤ m*G.step
  order : l ≤ r
  affine : ∃ V : Fin m → Vec n, ∀ i z z', T z i - T z' i = ∑ j, V i j*(z j-z' j)
  fine : ∀ z z', CombFine.Local q G.step l r (T z-T z')
  cost : ∀ z z', PressureGaussian.energy (T z-T z') ≤ PressureGaussian.energy (z-z')

theorem Family.translate (h : Family G q T l r) (v : Vec m) :
    Family G q (fun z => T z + v) l r := by
  refine ⟨h.count,h.coarse,h.lo,h.hi,h.order,?_,?_,?_⟩
  · obtain ⟨V,hv⟩ := h.affine
    exact ⟨V,fun i z z' => by simpa using hv i z z'⟩
  · intro z z'
    simpa using h.fine z z'
  intro z z'
  simpa using h.cost z z'

theorem Family.affine_path (h : Family G q T l r) (t : ℝ) : AffinePath (paths G T t) := by
  obtain ⟨V,hv⟩ := h.affine
  refine ⟨fun u j => t * signal G.step (fun i => V i j) u,?_⟩
  intro u z z'
  rw [paths,paths,RefreshPrune.path_eq,RefreshPrune.path_eq,add_sub_add_left_eq_sub,← mul_sub]
  change t*(signal G.step (T z) u - signal G.step (T z') u) = _
  rw [CombFine.sub]
  simp only [signal,Pi.sub_apply,hv, mul_assoc,← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

theorem Family.frame (h : Family G q T l r) (t : ℝ) : Frame G T l r (step q G.step) t := by
  refine ⟨h.affine_path t,?_,h.cost⟩
  intro z z'
  have hv := h.fine z z'
  have hs (u : ℝ) : RigidityBridge.diff G (T z) (T z') u =
      signal G.step (T z-T z') u := CombFine.sub G.step u (T z) (T z')
  refine ⟨h.lo,h.hi,h.order,⟨(pos h.count G.pos).le,h.coarse⟩,?_,fun u hu =>
    (hs u).trans (hv.outside hu)⟩
  rintro u ⟨i,rfl⟩
  obtain ⟨h₁,h₂⟩ := cover h.count G.pos i.val
  refine ⟨CombMesh.base q G.step i.val,⟨i.val/q*q,rfl⟩,h₁,?_,(hs _).trans
    (CombFine.at_anchor hv.bridge G.pos h.count _)⟩
  change (i.val:ℝ)*G.step - CombMesh.base q G.step i.val ≤ _
  linarith [G.pos]

end OracleCount.Penalised.Extreme.Fast.CombFrame
