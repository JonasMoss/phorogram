import Greedy.Geometry

/-! # The starts 1, 3, 5, ... -/

open Filter GreedyLimits GreedyGeometry GreedyStarts
open scoped Topology
namespace GreedyOdds

def first (k : ℕ) := (List.range k).map (fun i => 2*i+1)

private theorem erase {l : List ℕ} (h : l.Nodup) : l.eraseDups = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp h
    rw [List.eraseDups_cons, List.filter_eq_self.mpr, ih hn]
    intro a ha
    have : a ≠ x := fun e => hx (e ▸ ha)
    simp [this]

theorem count (k : ℕ) : ((first k).map oddPart).eraseDups.length = k := by
  have h : (first k).map oddPart = first k := by
    unfold first
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    have ht := Nat.trailingZeros_eq_zero_of_mod_eq (n := 2*x+1) (by omega)
    simp [Function.comp,oddPart,ht]
  have hn : (first k).Nodup :=
    List.nodup_range.map (by intro i j hij; dsimp at hij; omega)
  rw [h,erase hn]
  simp [first]

/-- No particular divergence rate of the number of odd starts is needed. -/
theorem menu {K : ℕ → ℕ} (hk : Tendsto K atTop atTop)
    (hs : Tendsto (fun n => (K n : ℝ)/scale n) atTop (𝓝 0)) :
    Small (fun n => first (K n)) ∧ Diverse (fun n => first (K n)) ∧
    ∀ᶠ n in atTop, 1 ∈ first (K n) := by
  refine ⟨?_,by simpa [Diverse,count] using hk,?_⟩
  · intro L hL
    filter_upwards [hs.eventually_lt_const (by positivity : 0 < 1/(2*L)),
      eventually_gt_atTop 0] with n ht hn
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have := List.mem_range.mp hi
    have he : ((2*i+1:ℕ):ℝ) ≤ 2*K n := by exact_mod_cast (by omega : 2*i+1 ≤ 2*K n)
    have he' := (div_lt_div_iff₀ (scale_pos hn) (by positivity)).mp ht
    exact ⟨by omega, (mul_le_mul_of_nonneg_left he hL.le).trans (by linarith only [he'])⟩
  · filter_upwards [hk.eventually_gt_atTop 0] with n hn
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr hn,rfl⟩

end GreedyOdds
