import Greedy.PoolRule
import Greedy.Paths
import Greedy.RoundingThin
import SharpRisk.GridStep
import Penalised.FastShapePatch
import ClassRule.Trees

/-!
# Histograms as chains of sites

A histogram on the pooled cuts, or on a regular grid, is a path through sites. Its loss, in units of
n^(-2/3), is the cost of the path divided by n^(1/3).
-/

open MeasureTheory Set OracleCount OracleCount.SharpRisk GreedyStuck GreedyAffine GreedyLimits GreedyRounding
open scoped List
noncomputable section
namespace GreedyPool

variable {n : ℕ} {b : ℝ} {X : Fin n → ℝ} {p : Params}

/-- The centred count at a cut, in rescaled units. -/
abbrev noiseAt (b : ℝ) (c : Cut (List.ofFn X)) : ℝ := GreedyAffine.residual b (scale n) n (pt c)

/-- The scaled loss of one bin. -/
theorem bin_cost (hn : 0 < n) (hc : p.c = b^2/12) {l r : Cut (List.ofFn X)} (h : l.x < r.x) :
    (n:ℝ) * GreedyStuck.loss (line b) l [] r =
      GreedyRounding.cost p (scale n * r.x - scale n * l.x) (noiseAt b r - noiseAt b l) := by
  rw [← binLoss_pt]
  refine (GreedyAffine.scaled_binLoss (l := pt l) (r := pt r) (scale_pos hn) (GreedyEmpirical.cube n).symm b h).trans ?_
  rw [GreedyRounding.cost, hc, ← mul_sub]
  change b^2 * (scale n * (r.x - l.x))^3 / 12 + (noiseAt b r - noiseAt b l)^2 / (scale n * (r.x - l.x)) = _
  ring

/-- A path through retained positions is a histogram on the corresponding cuts. -/
theorem chain_loss (hn : 0 < n) (hc : p.c = b^2/12) {S : Set (Cut (List.ofFn X))}
    (hS : ∀ c ∈ S, 0 < c.x ∧ c.x < 1) {N : Net p}
    (hN : ∀ t ∈ N.points, ∃ c : Cut (List.ofFn X), (c ∈ S ∨ c = left _ ∨ c = right _) ∧
      scale n * c.x = t ∧ N.value t = noiseAt b c) :
    ∀ (xs : List Site) (a u v : Site) (l : Cut (List.ofFn X)), 0 ≤ l.x → scale n * l.x = a.s →
      a.y = noiseAt b l → (a :: u :: xs).getLast? = some v → v.s = scale n →
      (∀ w ∈ u :: xs, w.s ∈ N.points ∧ w.y = N.value w.s) →
      (a :: u :: xs).Pairwise (fun u v => p.r ≤ v.s - u.s) →
      ∃ cs, Cuts l cs (right _) ∧ (∀ c ∈ cs, c ∈ S) ∧
        (n:ℝ) * GreedyStuck.loss (line b) l cs (right _) = chainCost (rounded p) (a :: u :: xs) := by
  have ht := scale_pos hn
  have hr := p.hr
  have hright : (right (List.ofFn X)).x = 1 := rfl
  have hleft : (left (List.ofFn X)).x = 0 := rfl
  intro xs
  induction xs with
  | nil =>
    intro a u v l h0 hla hya hlast hv hw hpw
    obtain rfl : u = v := by simpa using hlast
    have h1 : a.s < u.s := by
      have := (List.pairwise_cons.mp hpw).1 u (by simp); linarith
    obtain ⟨hu, hyu⟩ := hw u (by simp)
    obtain ⟨c, hcS, hcx, hcy⟩ := hN _ hu
    have hc1 : c.x = 1 := by
      rw [hv] at hcx; exact (mul_eq_left₀ ht.ne').mp hcx
    have hcr : c = right _ := by
      rcases hcS with h | h | h
      · exact absurd hc1 (hS c h).2.ne
      · rw [h, hleft] at hc1; norm_num at hc1
      · exact h
    subst hcr
    have h2 : l.x < (right (List.ofFn X)).x := by
      rw [← hla, ← hcx] at h1; exact (mul_lt_mul_iff_right₀ ht).mp h1
    refine ⟨[], increasing_nil.mpr h2, by simp, ?_⟩
    rw [bin_cost hn hc h2, chainCost, chainCost, add_zero, rounded, hyu, hcy, hya, ← hla, ← hcx]
  | cons w ws ih =>
    intro a u v l h0 hla hya hlast hv hw hpw
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hpw
    have h1 : a.s < u.s := by have := hp1 u (by simp); linarith
    obtain ⟨hu, hyu⟩ := hw u (by simp)
    obtain ⟨c, hcS, hcx, hcy⟩ := hN _ hu
    rw [List.getLast?_cons_cons] at hlast
    have h3 : u.s < scale n := by
      rw [← hv]
      have : v ∈ w :: ws := by
        rw [List.getLast?_cons_cons] at hlast; exact List.mem_of_getLast? hlast
      have := (List.pairwise_cons.mp hp2).1 v this
      linarith
    have h2 : l.x < c.x := by
      rw [← hla, ← hcx] at h1; exact (mul_lt_mul_iff_right₀ ht).mp h1
    have h4 : c.x < 1 := by
      rw [← hcx] at h3; exact (mul_lt_iff_lt_one_right ht).mp h3
    have hc' : c ∈ S := by
      rcases hcS with h | h | h
      · exact h
      · rw [h, hleft] at h2; exact absurd h2 h0.not_gt
      · rw [h, hright] at h4; exact absurd h4 (lt_irrefl _)
    obtain ⟨cs, h5, h6, h7⟩ := ih u w v c (h0.trans h2.le) hcx (hyu.trans hcy) hlast hv
      (fun z hz => hw z (List.mem_cons_of_mem _ hz)) hp2
    refine ⟨c :: cs, increasing_cons.mpr ⟨h2, h5⟩, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc'
      · exact h6 d hd
    · have h8 := loss_append (cs := []) (line_cont b) (increasing_nil.mpr h2) h5
      rw [List.nil_append] at h8
      rw [h8, mul_add, h7, bin_cost hn hc h2]
      conv_rhs => rw [chainCost]
      rw [rounded, hyu, hcy, hya, ← hla, ← hcx]

/-- A partition on the grid i/G is an increasing chain of indices. -/
theorem grid_chain {G : ℕ} (hG : 0 < G) (st : ℕ → Site) (V : Site → Site → ℝ) (ψ : ℝ → ℝ → ℝ)
    (hψ : ∀ i j, i < j → j ≤ G → ψ ((i:ℝ)/G) ((j:ℝ)/G) = V (st i) (st j)) (C : Bins) :
    ∀ i, i < G → Patch (OnGrid G) ((i:ℝ)/G) 1 C → ∃ j js,
      (i :: j :: js) <+ List.range' i (G+1-i) ∧ (i :: j :: js).getLast? = some G ∧
      ∑ e ∈ C, ψ e.1 e.2 = chainCost V ((i :: j :: js).map st) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  induction C using Finset.strongInductionOn with
  | _ C ih =>
  intro i hi hC
  have h1 : (i:ℝ)/G < 1 := (div_lt_one hG').mpr (by exact_mod_cast hi)
  obtain ⟨t, ht, hlt, htr, hF⟩ := Penalised.Extreme.Fast.ShapePatch.peel hC h1
  obtain ⟨j, hj, rfl⟩ := (hC.knots _ ht).2
  have hij : i < j := by
    have := (div_lt_div_iff_of_pos_right hG').mp hlt; exact_mod_cast this
  rw [← Finset.add_sum_erase _ _ ht, hψ i j hij hj]
  have hrange : List.range' i (G+1-i) = i :: List.range' (i+1) (G-i) := by
    rw [show G+1-i = (G-i)+1 by omega, List.range'_succ]
  rcases hj.eq_or_lt with rfl | hj'
  · have he : C.erase ((i:ℝ)/j, (j:ℝ)/j) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
      obtain ⟨ha, hb, hc⟩ := hF.proper _ he
      rw [div_self hG'.ne'] at ha
      exact (ha.trans_lt hb).not_ge hc
    refine ⟨j, [], ?_, by simp, by simp [he, chainCost]⟩
    rw [hrange]
    refine List.Sublist.cons_cons _ (List.singleton_sublist.mpr ?_)
    simp only [List.mem_range'_1]; omega
  · obtain ⟨m, js, h2, h3, h4⟩ := ih _ (Finset.erase_ssubset ht) j hj' hF
    refine ⟨j, m :: js, ?_, by rw [List.getLast?_cons_cons]; exact h3, ?_⟩
    · rw [hrange]
      refine List.Sublist.cons_cons _ (h2.trans ?_)
      have := List.range'_append (s := i+1) (m := j-(i+1)) (n := G+1-j) (step := 1)
      rw [show i+1+1*(j-(i+1)) = j by omega, show j-(i+1)+(G+1-j) = G-i by omega] at this
      rw [← this]
      exact List.sublist_append_right _ _
    · rw [h4]; simp only [List.map_cons, chainCost]

/-- With the counts of [l,r) the loss of a bin is the same in both notations. -/
theorem binLossOf_eq {f : ℝ → ℝ} (hn : 0 < n) {l r : Cut (List.ofFn X)} (h : l.x ≤ r.x)
    (hl : (n:ℝ) * leftCDF X l.x = l.k) (hr : (n:ℝ) * leftCDF X r.x = r.k) :
    binLossOf f X l.x r.x = GreedyStuck.loss f l [] r := by
  rw [binLossOf_cost h hl hr hn]
  simp only [GreedyStuck.cost, GreedyStuck.loss, hist, height, List.length_ofFn]

theorem leftCDF_cutAt (hn : 0 < n) (x : ℝ) :
    (n:ℝ) * leftCDF X x = (GreedyStuck.cutAt (List.ofFn X) x).k := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  change _ = ((List.countP (fun y => y < x) (List.ofFn X) : ℕ) : ℝ)
  rw [countP_card, leftCDF, mul_div_cancel₀ _ hn', Finset.sum_boole]

theorem leftCDF_right (hn : 0 < n) (hX : ∀ i, X i < 1) :
    (n:ℝ) * leftCDF X 1 = (right (List.ofFn X)).k := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  change _ = ((List.countP (fun y => y ≤ 1) (List.ofFn X) : ℕ) : ℝ)
  rw [countP_card, leftCDF, mul_div_cancel₀ _ hn', Finset.sum_boole]
  congr 2
  exact Finset.filter_congr fun i _ => ⟨fun h => h.le, fun _ => hX i⟩

/-- The best histogram on the grid i/G is a chain of sites whose cost is the loss. -/
theorem grid_optimum (hb : 0 ≤ b) (hb' : b ≤ 2) (hn : 0 < n) (hc : p.c = b^2/12) {G : ℕ} (hG : 0 < G)
    (hX : ∀ i, X i < 1) (st : ℕ → Site)
    (h1 : ∀ i < G, (st i).x = scale n * ((i:ℝ)/G) ∧
      (st i).z = noiseAt b (GreedyStuck.cutAt (List.ofFn X) ((i:ℝ)/G)))
    (h2 : (st G).x = scale n ∧ (st G).z = noiseAt b (right (List.ofFn X))) :
    ∃ j js, ((0 :: j :: js).map st) <+ (List.range (G+1)).map st ∧
      ((0 :: j :: js).map st).getLast? = some (st G) ∧
      chainCost (original p) ((0 :: j :: js).map st) = n * gridLoss (line b) X G := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have : Nonempty ↥(gridPartitions G) := ⟨⟨_, mem_gridPartitions.mpr (unit_partition hG)⟩⟩
  obtain ⟨⟨C, hC⟩, hmin⟩ := exists_eq_ciInf_of_finite
    (f := fun C : ↥(gridPartitions G) => histLoss (line b) X C.val)
  have hC' := mem_gridPartitions.mp hC
  have hp : Patch (OnGrid G) (((0:ℕ):ℝ)/G) 1 C := by
    rw [Nat.cast_zero, zero_div]; exact ⟨hC'.proper, hC'.knots, hC'.sep, hC'.covers⟩
  let q (i : ℕ) : Cut (List.ofFn X) := if i = G then right _ else GreedyStuck.cutAt _ ((i:ℝ)/G)
  have qx (i : ℕ) : (q i).x = (i:ℝ)/G := by
    unfold q; split
    · next h => rw [h, div_self hG'.ne']; rfl
    · rfl
  have qk (i : ℕ) : (n:ℝ) * leftCDF X (q i).x = (q i).k := by
    rw [qx]; unfold q; split
    · next h => rw [h, div_self hG'.ne']; exact leftCDF_right hn hX
    · exact leftCDF_cutAt hn _
  have qs (i : ℕ) (hi : i ≤ G) : (st i).x = scale n * (q i).x ∧ (st i).z = noiseAt b (q i) := by
    rcases hi.eq_or_lt with rfl | hi
    · rw [qx, div_self hG'.ne', mul_one]; simpa [q] using h2
    · rw [qx]; simpa [q, hi.ne] using h1 i hi
  obtain ⟨j, js, h3, h4, h5⟩ := grid_chain hG st (original p)
    (fun u v => (n:ℝ) * binLossOf (line b) X u v) (fun i j hij hj => by
      have hlt : (q i).x < (q j).x := by rw [qx, qx]; gcongr
      rw [← qx, ← qx, binLossOf_eq hn hlt.le (qk i) (qk j), bin_cost hn hc hlt, original,
        (qs i (hij.le.trans hj)).1, (qs i (hij.le.trans hj)).2, (qs j hj).1, (qs j hj).2]) C 0 hG hp
  refine ⟨j, js, ?_, by rw [List.getLast?_map, h4]; rfl, ?_⟩
  · refine List.Sublist.map _ ?_
    rw [List.range_eq_range']; exact h3
  · rw [← h5, ← Finset.mul_sum, gridLoss, ← hmin]
    exact congrArg _ (ClassRule.histLoss_free (GreedyAffine.density hb hb') X hC'.free).symm

end GreedyPool
