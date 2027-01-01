import TameRate.Pole

/-! # Definable densities

A definable function f has one of the three cases of `TameRate.Sides` on each side of each point, since a definable
condition holds for all small distances or for none. So the order Mₙ holds for every definable density in L² that is not
piecewise constant (`tame_order`). -/

open MeasureTheory Set Filter FirstOrder TameBins
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

universe u v
variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {f : ℝ → ℝ} {s : Bool} {p R r y : ℝ}

/-- **Each side is fine.** -/
theorem fine_tame (hL : OMinimal L) (hf : DFun L f) (h : L2Dens f) (hP : Pieces f) (hR : 0 < R)
    (h0 : 0 ≤ lft s p 0 R) (h1 : rgt s p 0 R ≤ 1) : Fine (cut f) s p := by
  have hS := Infinite.cut_sDens h
  obtain ⟨r, hr, -, hq⟩ := piece_near (pieces_cut hP) hR h0 h1
  have hside : Side (𝓝[>] (0:ℝ)) := Or.inr ⟨0, Or.inl rfl⟩
  have hp : DFun L (pt s p) := by
    cases s
    · change DFun L fun y : ℝ => p-y
      definable
    · change DFun L fun y : ℝ => p+y
      definable
  have hd := hf.deriv hL
  have hF : DFun L fun y => f (pt s p y) := hf.comp hp
  have hG : DFun L fun y => deriv f (pt s p y) := hd.comp hp
  have d1 : Def L fun y => 0 < f (pt s p y) := by definable
  have d2 : Def L fun y => y*|deriv f (pt s p y)| ≤ f (pt s p y)/5 := by definable
  have d3 : Def L fun y => y*|deriv f (pt s p y)| ≤ f (pt s p y) := by definable
  have he {t : ℝ} (ht : Piece (cut f) s p t) {y : ℝ} (hy : y ∈ Ioo 0 t) :
      cut f (pt s p y) = f (pt s p y) ∧ deriv (cut f) (pt s p y) = deriv f (pt s p y) := by
    have h2 : pt s p y ∈ Ioo (lft s p 0 t) (rgt s p 0 t) := pt_mem.mpr hy
    have h3 := Infinite.cut_near (f := f) ⟨ht.left.trans_lt h2.1, h2.2.trans_le ht.right⟩
    exact ⟨h3.eq_of_nhds, h3.deriv_eq⟩
  rcases d1.side hL hside with c1 | c1
  · rcases d2.side hL hside with c2 | c2
    · obtain ⟨t, ht, htr, h2⟩ := small c2 hr
      have hq := hq.shrink ht htr
      exact hq.fine_slow hS fun y hy => by rw [(he hq hy).1, (he hq hy).2]; exact h2 y hy
    · rcases d3.side hL hside with c3 | c3
      · obtain ⟨t, ht, htr, h2⟩ := small (c1.and (c2.and c3)) hr
        have hq := hq.shrink ht htr
        refine hq.fine_steady hS (k := 1/5) (by norm_num) (by norm_num) (fun y hy => ?_) fun y hy => ?_
        · rw [(he hq hy).1]; exact (h2 y hy).1
        · rw [(he hq hy).1, (he hq hy).2]
          exact ⟨by linarith [not_le.mp (h2 y hy).2.1], (h2 y hy).2.2⟩
      · obtain ⟨t, ht, htr, h2⟩ := small (c1.and c3) hr
        have hq := hq.shrink ht htr
        refine hq.fine_fast hS (fun y hy => ?_) fun y hy => ?_
        · rw [(he hq hy).1]; exact (h2 y hy).1
        · rw [(he hq hy).1, (he hq hy).2]; exact not_le.mp (h2 y hy).2
  · obtain ⟨t, ht, htr, h2⟩ := small c1 hr
    have hq := hq.shrink ht htr
    refine hq.flat hS ht le_rfl (H := fun _ => 0) intervalIntegrable_const fun y hy => ?_
    have h3 : f (pt s p y) = 0 := le_antisymm (not_lt.mp (h2 y hy)) (h.nonneg _)
    rw [TameRisk.rate, (he hq hy).1, h3, zero_mul, Real.zero_rpow (by norm_num)]

/-- **The loss of the best bins for a definable density.** -/
theorem tame_order (hL : OMinimal L) (hf : DefinableFun L f) (h0 : ∀ x, 0 ≤ f x) (h2 : MemLp f 2 unitVol)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hne : ¬ PiecewiseConstant f) : HasOrder f := by
  obtain ⟨hm, hP, -⟩ := tamePieces L hL f hf
  have h : L2Dens f := ⟨hm, h0, h2, h1⟩
  refine order_of_fine h hP hne (fun p hp => ?_) fun p hp => ?_
  · exact fine_tame hL hf.dfun h hP (R := 1-p) (by linarith [hp.2]) (by simpa [lft] using hp.1) (by simp [rgt])
  · exact fine_tame hL hf.dfun h hP (R := p) hp.1 (by simp [lft]) (by simpa [rgt] using hp.2)

end OracleCount.TameRate
