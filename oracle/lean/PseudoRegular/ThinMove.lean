module

public import PseudoRegular.ThinLower
import Mathlib.Tactic

open Set Filter TopologicalSpace
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {A D : Set ℝ} {x y z x' y' z' c s ε : ℝ} {n : ℕ} {K L : Compacts ℝ}

/-- One bin expands by at most twice the endpoint error. Giving every
bin the same bound on the *absolute* cube error would lose a factor
equal to the number of bins. Instead keep its new squared length. -/
theorem thin_cube_move (hε : 0 ≤ ε) (ha : 0 ≤ x) (hb : 0 ≤ y) (hv : y ≤ x+2*ε) :
    y^3/12 ≤ x^3/12 + ε*y^2/2 := by
  rcases le_total y x with hy|hx
  · exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hb hy 3)
      (by norm_num : (0:ℝ) ≤ 12)).trans (le_add_of_nonneg_right (by positivity))
  have h1 := mul_le_mul_of_nonneg_right (show y-x ≤ 2*ε by linarith) (sq_nonneg y)
  have h2 := mul_nonneg (sq_nonneg (y-x)) (show 0 ≤ 2*y+x by linarith)
  linarith only [h1,h2]

/-- Clamp a perturbed interior knot to the new endpoints. -/
theorem thin_move_knot (h1 : x ≤ z) (h2 : z ≤ y) (hl : x' ∈ D) (hr : y' ∈ D)
    (h' : x' ≤ y') (hx : |x'-x| ≤ ε) (hy : |y'-y| ≤ ε)
    (hz : ∃ u ∈ D, |u-z| ≤ ε) :
    ∃ u ∈ D, x' ≤ u ∧ u ≤ y' ∧ |u-z| ≤ ε := by
  obtain ⟨u,hu,hz⟩ := hz
  rw [abs_le] at hx hy hz
  rcases le_total u x' with h|h
  · exact ⟨x',hl,le_rfl,h',abs_le.mpr (by constructor <;> linarith)⟩
  rcases le_total y' u with h'|h'
  · exact ⟨y',hr,by linarith,le_rfl,abs_le.mpr (by constructor <;> linarith)⟩
  exact ⟨u,hu,h,h',abs_le.mpr hz⟩

theorem ThinTrace.move (h : ThinTrace false A n x y c) (hε : 0 ≤ ε)
    (hm : ∀ z ∈ A, ∃ u ∈ D, |u-z| ≤ ε)
    (hl : x' ∈ D) (hr : y' ∈ D) (h' : x' ≤ y')
    (hx : |x'-x| ≤ ε) (hy : |y'-y| ≤ ε) (hn : n = 0 → x' = y') :
    ∃ c', ThinTrace false D n x' y' c' ∧ c' ≤ c + ε*(y'-x')^2/2 := by
  induction n generalizing x x' c with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    rw [hn rfl]
    exact ⟨0,by simp [ThinTrace]⟩
  | succ n ih =>
    obtain ⟨z,d,hs,ht⟩ := h
    have hm' : ∃ u ∈ D, x' ≤ u ∧ u ≤ y' ∧ |u-z| ≤ ε ∧ (n = 0 → u = y') := by
      by_cases hn : n = 0
      · subst n
        obtain ⟨rfl,_⟩ := ht
        exact ⟨y',hr,h',le_rfl,hy,fun _ => rfl⟩
      obtain ⟨u,hu,h1,h2,h3⟩ := thin_move_knot hs.le ht.le hl hr h' hx hy (hm z hs.right)
      exact ⟨u,hu,h1,h2,h3,fun h => (hn h).elim⟩
    obtain ⟨u,hu,h1,h2,h3,h4⟩ := hm'
    obtain ⟨c',ht',hc'⟩ := ih ht hu h2 h3 h4
    refine ⟨c' + (u-x')*(u-x')^2/12,⟨u,u-x',ThinStride.single false hl hu h1,?_⟩,?_⟩
    · rwa [add_sub_cancel_right]
    have hd : d = z-x := by linarith [hs.mode rfl]
    rw [hd] at hc'
    have h5 := thin_cube_move hε (sub_nonneg.mpr hs.le) (sub_nonneg.mpr h1)
      (by rw [abs_le] at hx h3; linarith)
    have h6 := mul_nonneg hε (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))
    linarith only [hc',h5,h6]

theorem thinRaw_bin_trace_lt (hs : 0 ≤ s) (hk : (K : Set ℝ).Nonempty)
    (h0 : s = 0 ∨ sInf (K : Set ℝ) < sSup (K : Set ℝ))
    {v : ℝ} (hv : thinRaw false s K < v) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ c : ℝ,
      ThinTrace false K n (sInf (K : Set ℝ)) (sSup (K : Set ℝ)) c ∧ c + s*n < v := by
  obtain ⟨n,c,ht,_,hc⟩ := thinRaw_trace_lt hs hv
  by_cases hn : n = 0
  · subst n
    obtain ⟨he,hc'⟩ := ht
    have hs' := h0.resolve_right he.not_lt
    refine ⟨1,one_ne_zero,0,?_,?_⟩
    · rw [he]
      exact ⟨_,_,ThinStride.single false (K.isCompact.sSup_mem hk) (K.isCompact.sSup_mem hk)
        le_rfl, by simp [ThinTrace]⟩
    simpa [hs',hc'] using hc
  exact ⟨n,hn,c,ht,hc⟩

theorem thinRaw_bin_move (hs : 0 ≤ s) (hk : (K : Set ℝ).Nonempty)
    (hl : (L : Set ℝ).Nonempty) (h0 : s = 0 ∨ sInf (K : Set ℝ) < sSup (K : Set ℝ))
    (hε : 0 ≤ ε) (hm : ∀ z ∈ (K : Set ℝ), ∃ u ∈ (L : Set ℝ), |u-z| ≤ ε)
    (hx : |sInf (L : Set ℝ)-sInf (K : Set ℝ)| ≤ ε)
    (hy : |sSup (L : Set ℝ)-sSup (K : Set ℝ)| ≤ ε) :
    thinRaw false s L ≤ thinRaw false s K + ε*(sSup (L : Set ℝ)-sInf (L : Set ℝ))^2/2 := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨n,hn,c,ht,hc⟩ := thinRaw_bin_trace_lt hs hk h0 (lt_add_of_pos_right _ hδ)
  have hu := L.isCompact.sSup_mem hl
  obtain ⟨c',ht',hc'⟩ := ht.move hε hm (L.isCompact.sInf_mem hl) hu
    (csInf_le L.isCompact.bddBelow hu) hx hy (fun h => (hn h).elim)
  exact (thinRaw_of_trace hs L.isCompact ht').trans (by linarith only [hc,hc'])

end OracleCount.PseudoRegular
