import Greedy.Rounding

/-!
# From nearest retained positions to a strictly ordered rounded path

The net can use any consistent assignment of the process value at each
retained position. Nearest-point ties can be resolved arbitrarily.
-/

namespace GreedyRounding

noncomputable section

variable (p : Params)

/-- A separated net, with exactly one assigned value at each location. -/
structure Net where
  points : Set ℝ
  value : ℝ → ℝ
  sep : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → p.r ≤ |y-x|

/-- The distortion test only concerns retained positions within the
specified radius of the original site. -/
def Nearest (N : Net p) (a : Site) : Prop :=
  a.s ∈ N.points ∧ a.y = N.value a.s ∧
  (∀ t ∈ N.points, a.e ≤ |t-a.x|) ∧
  (∀ t ∈ N.points, |t-a.x| ≤ radius p a → (N.value t - a.y)^2 ≤ a.osc^2)

/-- A pool witness within distance D of the grid site gives a retained
image within D+r, provided the thinning covers the pool at radius r. -/
theorem displacement {N : Net p} {a : Site} (ha : Nearest p N a)
    {pool : Set ℝ} (hcover : ∀ t ∈ pool, ∃ s ∈ N.points, |s-t| ≤ p.r)
    {t D : ℝ} (ht : t ∈ pool) (hD : |t-a.x| ≤ D) : a.e ≤ D + p.r := by
  obtain ⟨s,hs,he⟩ := hcover t ht
  exact (ha.2.2.1 s hs).trans ((abs_sub_le s t a.x).trans (by linarith only [he,hD]))

/-- A retained endpoint is fixed by the nearest-image rule. -/
theorem fixed_site {N : Net p} {a : Site} (ha : Nearest p N a) (hx : a.x ∈ N.points) :
    a.s = a.x := by
  have h := ha.2.2.1 a.x hx
  simpa [Site.e, sub_eq_zero] using h

theorem ordered_of_nearest {N : Net p} {a b : Site} (ha : Nearest p N a)
    (hb : Nearest p N b) (hx : p.Δ ≤ b.x-a.x) : Ordered p a b := by
  have h1 : |a.s-a.x| ≤ |b.s-a.x| := ha.2.2.1 b.s hb.1
  have h2 : |b.s-b.x| ≤ |a.s-b.x| := hb.2.2.1 a.s ha.1
  have hle : a.s ≤ b.s := by
    by_contra! hrev
    have h3 : (a.s-a.x)^2 ≤ (b.s-a.x)^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 : (b.s-b.x)^2 ≤ (a.s-b.x)^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith only [h3,h4,mul_pos (sub_pos.mpr hrev) (p.hΔ.trans_le hx)]
  refine ⟨hx,?_,?_,?_⟩
  · rcases hle.eq_or_lt with h|h
    · exact Or.inl ⟨h, by rw [ha.2.1,h,hb.2.1]⟩
    · have hsep := N.sep a.s ha.1 b.s hb.1 h.ne
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsep
      exact Or.inr hsep
  · intro h
    rw [hb.2.1]
    exact ha.2.2.2 b.s hb.1 h
  · intro h
    rw [ha.2.1]
    exact hb.2.2.2 a.s ha.1 h

/-- Remove repetitions from a nonempty path, keeping the last site in
each run. Both terminal positions and assigned values are preserved. -/
theorem remove_repetitions {a : Site} {xs : List Site}
    (h : (a :: xs).Pairwise (Ordered p)) :
    ∃ b ys, (b :: ys).Sublist (a :: xs) ∧
      (b :: ys).Pairwise (fun u v => p.r ≤ v.s-u.s) ∧
      b.s = a.s ∧ b.y = a.y ∧ (b :: ys).getLast? = (a :: xs).getLast? ∧
      chainCost (rounded p) (b :: ys) = chainCost (rounded p) (a :: xs) := by
  induction xs generalizing a with
  | nil => exact ⟨a, [], List.Sublist.refl _, by simp, rfl, rfl, rfl, rfl⟩
  | cons t ts ih =>
    obtain ⟨hat,ht⟩ := List.pairwise_cons.mp h
    obtain ⟨b,ys,hsub,hpw,hs,hy,hl,hcost⟩ := ih ht
    rcases (hat t (.head _)).2.1 with ⟨hst,hyt⟩|hgap
    ·
      refine ⟨b,ys,hsub.cons a,hpw,hs.trans hst.symm,hy.trans hyt.symm,?_,?_⟩
      · rw [List.getLast?_cons_cons]
        exact hl
      · rw [hcost]
        conv_rhs => rw [chainCost]
        simp [rounded,cost,hst]
    · refine ⟨a,b::ys,hsub.cons_cons a,List.pairwise_cons.mpr ⟨?_,hpw⟩,rfl,rfl,?_,?_⟩
      · intro u hu
        have htu : t.s ≤ u.s := by
          rcases List.mem_cons.mp (hsub.subset hu) with rfl|hu'
          · exact le_rfl
          · rcases ((List.pairwise_cons.mp ht).1 u hu').2.1 with h'|h'
            · exact h'.1.le
            · linarith only [h',p.hr]
        linarith only [htu,hgap]
      · rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
        exact hl
      · conv_lhs => rw [chainCost]
        conv_rhs => rw [chainCost]
        rw [hcost]
        simp only [rounded,hs,hy]

/-- Direct version of the deterministic transfer theorem with a
strictly separated image chain and no zero-width summands. -/
theorem strict_transfer {N : Net p} {grid : List Site} {a : Site} {xs : List Site}
    (hgrid : grid.Pairwise (fun u v => p.Δ ≤ v.x-u.x))
    (hnet : ∀ u ∈ grid, Nearest p N u) (hsub : (a :: xs).Sublist grid) :
    ∃ b ys, (b :: ys).Sublist (a :: xs) ∧
      (b :: ys).Pairwise (fun u v => p.r ≤ v.s-u.s) ∧
      b.s = a.s ∧ b.y = a.y ∧ (b :: ys).getLast? = (a :: xs).getLast? ∧
      chainCost (rounded p) (b :: ys) ≤ factor p * chainCost (original p) (a :: xs) +
        2 * (grid.map (charge p)).sum := by
  have h : grid.Pairwise (Ordered p) :=
    hgrid.imp_of_mem (fun hu hv => ordered_of_nearest p (hnet _ hu) (hnet _ hv))
  obtain ⟨b,ys,hs,hpw,hx,hy,hl,hc⟩ := remove_repetitions p (h.sublist hsub)
  exact ⟨b,ys,hs,hpw,hx,hy,hl,hc.trans_le (transfer p h hsub)⟩

#print axioms strict_transfer

end
end GreedyRounding
