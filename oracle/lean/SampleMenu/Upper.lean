module

public import SampleMenu.Bins

/-! # The upper bound for one sample

The least loss on the menu is at most a sum over the blocks. In a block the chain may use bins
between the first knots after the points of an equal grid (`crude_block`), or a given window of
knots and one more bin (`fine_block`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {n G N B m : ℕ} {X : Fin n → ℝ} {p : ℕ → ℝ} {w v u h : ℝ}

theorem firstAt_zero (hp : Mesh p G) : firstAt p G 0 = 0 :=
  Nat.le_zero.1 (firstAt_le hp zero_le_one (by rw [hp.first]))

theorem firstAt_one (hp : Mesh p G) : firstAt p G 1 = G := by
  obtain ⟨h1, h2, -⟩ := firstAt_spec hp le_rfl
  refine h1.antisymm (not_lt.1 fun h3 => ?_)
  have := hp.lt _ _ h3 le_rfl
  rw [hp.last] at this
  linarith

/-- The cells of the mesh between the first knots after y and z. -/
def part (f : ℝ → ℝ) (X : Fin n → ℝ) (p : ℕ → ℝ) (G : ℕ) (y z : ℝ) : ℝ :=
  opt (meshCost f X (shiftMesh p (firstAt p G y))) (firstAt p G z - firstAt p G y)

theorem parts_le (hf : Continuous f) (hp : Mesh p G) (hN : 0 < N) :
    n * knotLoss f X (meshSet p G) ≤
      ∑ J ∈ Finset.range N, part f X p G ((J:ℝ)/N) (((J:ℝ)+1)/N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h1 := opt_parts (meshCost f X p) (k := fun J => firstAt p G ((J:ℝ)/N))
    (by simp [firstAt_zero hp]) N fun J hJ => firstAt_mono hp (by push_cast; gcongr; linarith)
      ((div_le_one hN').2 (by exact_mod_cast hJ))
  simp only [div_self hN'.ne', firstAt_one hp] at h1
  rw [mesh_loss_eq hf X hp]
  refine h1.trans_eq (Finset.sum_congr rfl fun J _ => ?_)
  rw [part]
  push_cast
  rfl

section
variable (hp : Mesh p G) (hg : ∀ i < G, p (i+1) - p i ≤ w) (hw : 0 < w)
include hp hg hw

/-- One bin between the first knots after y and z. -/
theorem part_one {χ x y z : ℝ} (hy : 0 ≤ y) (hyz : y + 2*w ≤ z) (hz : z ≤ 1) (hxy : x ≤ y)
    (hzx : z ≤ x + 7*w) (hχ : BinBd f g n w x χ X) : part f X p G y z ≤ χ + winBias g n w x := by
  have h1 := firstAt_spec hp (show y ≤ 1 by linarith)
  have h2 := firstAt_spec hp hz
  have h3 := firstAt_gap hp hg hw.le hy (show y ≤ 1 by linarith)
  have h4 := firstAt_gap hp hg hw.le (show 0 ≤ z by linarith) hz
  have h5 : p (firstAt p G y) < p (firstAt p G z) := by linarith [h2.2.1]
  have h6 : firstAt p G y < firstAt p G z := by
    by_contra h7
    exact absurd h5 (not_lt.2 (hp.win_all.le (not_lt.1 h7) h1.1))
  refine (opt_le_one _ (Nat.sub_pos_of_lt h6)).trans ?_
  simp only [meshCost, shiftMesh, add_zero, Nat.add_sub_cancel' h6.le]
  exact hχ _ _ (hxy.trans h1.2.1) (by linarith [h2.2.1])
    (le_min (hp.win_all.mem h2.1).2 (by linarith))

/-- **A block with bins of ordinary length.** -/
theorem crude_block {χ : ℕ → ℝ} (hu : 0 ≤ u) (hv : 2*w ≤ v) (hv' : v ≤ 4*w)
    (hh : B * v = h) (h1 : u + h ≤ 1) (hχ : ∀ t < B, BinBd f g n w (u + t*v) (χ t) X) :
    part f X p G u (u+h) ≤ ∑ t ∈ Finset.range B, (χ t + winBias g n w (u + t*v)) := by
  have hv0 : 0 < v := by linarith
  let k (t : ℕ) : ℕ := firstAt p G (u + t*v)
  have hle (t : ℕ) (ht : t ≤ B) : u + t*v ≤ 1 := by
    have : (t:ℝ)*v ≤ B*v := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hv0.le
    linarith
  have hk (t : ℕ) (ht : t < B) : k t ≤ k (t+1) :=
    firstAt_mono hp (by push_cast; linarith) (hle _ ht)
  have hk0 (t : ℕ) (ht : t ≤ B) : k 0 ≤ k t := by
    refine firstAt_mono hp ?_ (hle t ht)
    have : 0 ≤ (t:ℝ)*v := by positivity
    simpa using this
  have h2 := opt_parts (meshCost f X (shiftMesh p (k 0))) (k := fun t => k t - k 0)
    (Nat.sub_self _) B fun t ht => Nat.sub_le_sub_right (hk t ht) _
  have e0 : k 0 = firstAt p G u := by simp [k]
  have eB : k B = firstAt p G (u+h) := by simp only [k]; rw [hh]
  have e1 : part f X p G u (u+h) = opt (meshCost f X (shiftMesh p (k 0))) (k B - k 0) := by
    rw [part, e0, eB]
  rw [e1]
  refine h2.trans (Finset.sum_le_sum fun t ht => ?_)
  have ht' := Finset.mem_range.1 ht
  have h3 := part_one (f := f) (g := g) (X := X) hp hg hw (x := u + t*v) (y := u + t*v)
    (z := u + ((t+1:ℕ):ℝ)*v) (by positivity) (by push_cast; linarith) (hle _ ht') le_rfl
    (by push_cast; linarith) (hχ t ht')
  refine le_trans (le_of_eq ?_) h3
  rw [part]
  have e2 : k (t+1) - k 0 - (k t - k 0) = k (t+1) - k t := by
    have := hk0 t ht'.le; omega
  rw [e2]
  refine opt_congr fun i j _ _ => ?_
  have e3 (i : ℕ) : k 0 + (k t - k 0 + i) = k t + i := by have := hk0 t ht'.le; omega
  simp only [meshCost, shiftMesh, e3]
  rfl

/-- **A block with a window of m knots.** The window ends between 2 w and 7 w before the end of the
block. -/
theorem fine_block {χ : ℝ} (hu : 0 ≤ u) (h0 : 0 ≤ h) (h1 : u + h ≤ 1)
    (hm : firstAt p G u + m ≤ G) (h2 : u + h - 7*w ≤ p (firstAt p G u + m))
    (h3 : p (firstAt p G u + m) ≤ u + h - 2*w) (hχ : BinBd f g n w (u+h-7*w) χ X) :
    part f X p G u (u+h) ≤ opt (meshCost f X (shiftMesh p (firstAt p G u))) m +
      (χ + winBias g n w (u+h-7*w)) := by
  set k := firstAt p G u
  have h4 := firstAt_spec hp h1
  have h5 := firstAt_gap hp hg hw.le (add_nonneg hu h0) h1
  set k' := firstAt p G (u+h)
  have h6 : k + m < k' := by
    by_contra h7
    have := hp.win_all.le (not_lt.1 h7) hm
    linarith [h4.2.1]
  have h7 := opt_add (meshCost f X (shiftMesh p k)) m (k' - k - m)
  rw [show m + (k' - k - m) = k' - k by omega] at h7
  rw [part]
  refine h7.trans (add_le_add le_rfl ((opt_le_one _ (by omega)).trans ?_))
  simp only [meshCost, shiftMesh, add_zero]
  rw [show k + (m + (k' - k - m)) = k' by omega]
  exact hχ _ _ h2 (by linarith [h4.2.1]) (le_min (hp.win_all.mem h4.1).2 (by linarith))

end

end OracleCount.SampleMenu
