import Greedy.RoundingNet
import Greedy.Charges

/-! # Comparing two path problems with shared endpoints -/

open GreedyRounding GreedyLimits
noncomputable section
namespace GreedyRisk

/-- A grid optimum is attained on a subchain. The result is bounded by
every strictly increasing path of retained knots in the net. -/
structure Paths (n : ℕ) (p : Params) (N : Net p) (grid : List Site)
    (result benchmark : ℝ) : Prop where
  spaced : grid.Pairwise (fun u v => p.Δ ≤ v.x-u.x)
  nearest : ∀ u ∈ grid, Nearest p N u
  left : 0 ∈ N.points
  right : scale n ∈ N.points
  optimum : ∃ (a b : Site) (xs : List Site), (a :: xs).Sublist grid ∧
    a.x = 0 ∧ (a :: xs).getLast? = some b ∧ b.x = scale n ∧
    chainCost (original p) (a :: xs) / scale n ≤ benchmark
  refit : ∀ (a b : Site) (xs : List Site), a.s = 0 → (a :: xs).getLast? = some b →
    b.s = scale n → (∀ u ∈ a :: xs, u.s ∈ N.points ∧ u.y = N.value u.s) →
    (a :: xs).Pairwise (fun u v => p.r ≤ v.s-u.s) →
    result ≤ chainCost (rounded p) (a :: xs) / scale n

theorem Paths.majorizes {n : ℕ} {p : Params} {N : Net p} {grid : List Site} {r b : ℝ}
    (h : Paths n p N grid r b) : Majorizes n p grid r b := by
  have hord : grid.Pairwise (Ordered p) := h.spaced.imp_of_mem
    (fun hu hv => ordered_of_nearest p (h.nearest _ hu) (h.nearest _ hv))
  obtain ⟨a,z,xs,hsub,hzero,hend,hlast,hcost⟩ := h.optimum
  refine ⟨hord,a::xs,hsub,hcost,?_⟩
  obtain ⟨d,ys,hs,hpw,hd,_,hz,hc⟩ := remove_repetitions p (hord.sublist hsub)
  have ha := h.nearest a (hsub.subset (List.mem_cons_self ..))
  have hz' := h.nearest z (hsub.subset (List.mem_of_getLast? hend))
  rw [← hc]
  refine h.refit d z ys ?_ (hz.trans hend) ?_ ?_ hpw
  · rw [hd,fixed_site p ha (hzero.symm ▸ h.left),hzero]
  · rw [fixed_site p hz' (hlast.symm ▸ h.right),hlast]
  · intro u hu
    have hn := h.nearest u (hsub.subset (hs.subset hu))
    exact ⟨hn.1,hn.2.1⟩

end GreedyRisk
