module
public import HistogramAIC.LikelihoodGateBound
public import HistogramAIC.LikelihoodSparseRate
import Mathlib.Tactic
/-! A common derivative bound for the scheduled short motion at all draw sizes.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.Tuning

open Rate PoissonGrid Broad MeasureTheory MotionTest MotionTest.Choices Rule.Change
namespace LocalBound
variable {n m : ℕ} {X Y : Sample m}

theorem pick_range (a : Transport.Selector m n) (h : ∀ j, X j ∈ Ioo (0:ℝ) 1) (j : Fin n) :
    Transport.pick a X j ∈ Icc (0:ℝ) 2 := by
  unfold Transport.pick
  cases a j with
  | none => norm_num
  | some k => exact ⟨(h k).1.le,(h k).2.le.trans (by norm_num)⟩

theorem close (a : Transport.Selector m n) (hx : ∀ j, X j ∈ Ioo (0:ℝ) 1)
    (hy : ∀ j, Y j ∈ Ioo (0:ℝ) 1) :
    Close (Transport.pick a X) (Transport.pick a Y) ‖Y-X‖ := by
  refine ⟨norm_nonneg _,pick_range a hx,pick_range a hy,?_⟩
  intro j
  rw [abs_sub_comm,← Real.norm_eq_abs,← Pi.sub_apply]
  apply (norm_le_pi_norm _ j).trans
  simpa using (Transport.pick_lip a).norm_sub_le Y X

theorem derivative [NeZero n] (A : Config n) (i : Activation.Block n) (m : ℕ) :
    ∀ᵐ X ∂iid m, ‖fderiv ℝ (MotionTest.velocity A 1 i) X‖ ≤
      cellCost (ScorePair.cell A) n (n*step n A.E) := by
  let g := ScorePair.cell A
  have hw := A.h.size_pos.le.trans A.h.step_bounds.1
  have hc : 0 ≤ cellCost g n (n*step n A.E) :=
    mul_nonneg (sq_nonneg _) (cost_nonneg g hw)
  filter_upwards [Choices.cover (m:=m) A 1 i] with X hx
  obtain ⟨D,a,ha⟩ := hx
  have hx : X ∈ Choices.fibre A 1 i D a := interior_subset ha
  apply norm_fderiv_le_of_lip' ℝ hc
  filter_upwards [mem_interior_iff_mem_nhds.mp ha,Metric.ball_mem_nhds X g.pos] with Y hy hb
  have hy : Y ∈ Choices.fibre A 1 i D a := hy
  have hd : ‖Y-X‖ ≤ g.δ := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hb).le
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))).mpr
  intro j
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm,MotionTest.velocity,MotionTest.velocity,hy.2.2.2,← hx.2.2.2]
  have h := close a hx.1 hy.1
  rw [hx.2.2.1,hy.2.2.1] at h
  have hj : |X j-Y j| ≤ ‖Y-X‖ := by
    rw [abs_sub_comm]
    exact norm_le_pi_norm (Y-X) j
  exact h.velocity hd (layout (E:=A.E) i) hw (fun k => by rw [Short.length]) hj

end LocalBound


namespace LocalBound
open Growth

def Poly (f : ℕ → ℝ) := ∃ q : ℝ, Bound f 0 q
variable {f g : ℕ → ℝ}

theorem Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨max p q,(hp.fit (.inr ⟨rfl,le_max_left ..⟩)).add (hq.fit (.inr ⟨rfl,le_max_right ..⟩))⟩

theorem Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,(hp.mul hq).fit (by simp)⟩

theorem Poly.sq (hf : Poly f) : Poly (fun n => f n ^ 2) := by
  simp only [pow_two]
  exact hf.mul hf

theorem fixed (x : ℝ) : Poly (fun _ => x) := ⟨0,Growth.const x⟩

theorem limit_poly (E : ℕ) : Poly (fun n => (limit n E:ℝ)) := by
  refine ⟨E,((logPower E).scale 4).smaller ?_⟩
  filter_upwards [Growth.pos] with n hn
  have := hn.2
  exact ⟨Nat.cast_nonneg _,Nat.floor_le (by unfold size; positivity)⟩

theorem width_poly {E : ℕ} (he : 2 ≤ E) : Poly (fun n => n * step n E) := by
  refine ⟨E,((logPower E).scale (11/10)).smaller ?_⟩
  filter_upwards [scales he] with n h
  exact ⟨h.size_pos.le.trans h.step_bounds.1,h.step_bounds.2⟩

theorem logs : Poly (fun n => log (3*(n:ℝ))) := by
  have h : Poly (fun n => log (n:ℝ)) := ⟨1,by simpa using logPower 1⟩
  obtain ⟨q,hq⟩ := (fixed (log 3)).add h
  refine ⟨q,hq.rewrite ?_⟩
  filter_upwards [Growth.pos] with n hn
  exact (log_mul (by norm_num) hn.1.ne').symm

end LocalBound


variable {c M : ℝ} (T : Tuning c M)

open LocalBound in
theorem short_derivative : T.ShortDerivative := by
  have H : Poly (fun n => size n (T.D+4)) := ⟨_,Growth.logPower _⟩
  have I : Poly (fun n => size n T.P) := ⟨_,Growth.logPower _⟩
  have L := limit_poly T.E
  have W := width_poly (show 2 ≤ T.E by have := T.hE; omega)
  have S := LocalBound.fixed Rule.Change.slope
  have J := logs.add H
  have D := ((LocalBound.fixed 12).mul H).add (LocalBound.fixed 6)
  have U := (((L.sq.mul S).mul ((LocalBound.fixed 2).mul D)).mul I).add ((L.mul S).mul I)
  have V := (((U.add (S.mul D)).add S).add S).add (S.mul (LocalBound.fixed 4))
  have G := (((L.sq.mul S).mul (LocalBound.fixed 2)).mul I).add ((V.add S).add (S.mul (LocalBound.fixed 3)))
  have B := ((LocalBound.fixed 12).mul W).add (J.mul ((LocalBound.fixed 4).add ((LocalBound.fixed 16).mul S)))
  obtain ⟨q,hq⟩ := L.sq.mul (((G.mul J).mul W).add B)
  refine ⟨_,q,hq,?_⟩
  filter_upwards with n
  intro inst h ne i m
  let A := config h T.D T.C T.P ne
  have hi : invWidth n (ScorePair.cell A) = size n T.P := by
    have hn := h.base.pos
    change ((n:ℝ)*(1/size n T.P/n))⁻¹ = _
    rw [mul_div_cancel₀ _ hn.ne',one_div,inv_inv]
  have hd := LocalBound.derivative A i m
  unfold cellCost pulseCost gateCost selectCost at hd
  rw [hi] at hd
  exact hd

theorem of_broad_trace (hc : 0 < c) (hcM : c ≤ M) (hb : T.BroadTrace) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) :=
  T.of_split hc hcM T.short_derivative hb

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.Tuning
