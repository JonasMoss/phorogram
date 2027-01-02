module

public import TwoNormal.LinesZone
public import TwoNormal.LinesEvent
import Mathlib.Tactic

/-!
# The lines on which the knots lie

`flatLines : FlatLines`. For most samples all count errors are at most `Q √n`, and those close to
the ends and to the middle of the flat intervals are much smaller. Each best core has a knot very
close to each end (`edge_near`), so the deviations at the ends are small. The same holds at the ends
of the zone around the bump if there is a knot in the zone, since the zone is short. So `lines_det`
applies.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Lines
open TameBins TameBins.FlatPiece
open FreeCuts (Knot below)
open Gap (IsBest knots)

variable {h f : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {D D' : Set ℝ} {X : Fin n → ℝ}
  {x y S e ρ ρ' ω : ℝ}

theorem knots_sub (hD : D' ⊆ D) {z : Knot} (hz : z ∈ knots D' X) : z ∈ knots D X :=
  ⟨hD hz.1, hz.2⟩

theorem small_mono {s : List Knot} {e' : ℝ} (h : Small f X s x e) (he : e ≤ e') :
    Small f X s x e' :=
  ⟨h.1.trans he, fun u v h1 h2 h3 => (h.2 u v h1 h2 h3).trans he⟩

theorem err_sub {lo hi lo' hi' : ℝ} (hE : Err f n D X lo hi S) (hD : D' ⊆ D) (h1 : lo ≤ lo')
    (h2 : hi' ≤ hi) : Err f n D' X lo' hi' S := fun z hz z' hz' g1 g2 g3 =>
  hE z (knots_sub hD hz) z' (knots_sub hD hz') (h1.trans g1) g2 (g3.trans h2)

/-- The events for the three places in each flat interval. -/
theorem likely_near (hh : Level h) (hJ : Flats h J) {ω ρ₀ ε : ℝ} (hω : 0 < ω) (hρ₀ : 0 < ρ₀)
    (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ Likely h J ε fun n X => ∀ k,
      Err (bumped h J n) n (Icc 0 1) X (sInf (J k) - ρ) (sInf (J k) + ρ) (ω * √n + 1) ∧
      Err (bumped h J n) n (Icc 0 1) X (mid (J k) - ρ) (mid (J k) + ρ) (ω * √n + 1) ∧
      Err (bumped h J n) n (Icc 0 1) X (sSup (J k) - ρ) (sSup (J k) + ρ) (ω * √n + 1) := by
  obtain ⟨ρ, h1, h2, H⟩ := err_near hω hρ₀ (show 0 < ε / (K + 1) / 3 by positivity)
  refine ⟨ρ, h1, h2, Likely.all hε.le fun k => ?_⟩
  have one (x : ℝ) : Likely h J (ε / (K + 1) / 3) fun n X =>
      Err (bumped h J n) n (Icc 0 1) X (x - ρ) (x + ρ) (ω * √n + 1) := by
    filter_upwards [Bump.ready hh hJ] with n hR
    exact H _ _ x (hR.twin hh hJ).density (le_two hR hh hJ) n (zero_lt_one.trans hR.one)
  exact ((one _).and ((one _).and (one _))).mono (by linarith) (.of_forall fun n X hX => hX)

/-- All count errors, and no observation at the ends of the intervals and of the zones. -/
theorem likely_all (hh : Level h) (hJ : Flats h J) {ε : ℝ} (hε : 0 < ε) : ∃ Q : ℝ, 1 ≤ Q ∧
    Likely h J ε fun n X => (∀ z ∈ knots (Icc 0 1) X, ∀ z' ∈ knots (Icc 0 1) X, z.1 < z'.1 →
      |dv (bumped h J n) n z z'| ≤ Q * √n) ∧ ∀ k i, X i ≠ sInf (J k) ∧
        X i ≠ zoneL (J k) n ((law h).real (J k)) ∧ X i ≠ zoneR (J k) n ((law h).real (J k)) ∧
        X i ≠ sSup (J k) := by
  obtain ⟨Q, hQ, H⟩ := err_all hε
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [Bump.ready hh hJ] with n hR
  have hd := (hR.twin hh hJ).density
  have := hd.prob_samples n
  obtain ⟨S, -, s2, s3⟩ := H _ (Icc 0 1) hd n hR.one
  refine exists_event s2 ?_
  have ne x := samples_ne hd n x
  filter_upwards [ae_all_iff.2 fun k => ne (sInf (J k)), ae_all_iff.2 fun k => ne (sSup (J k)),
    ae_all_iff.2 fun k => ne (zoneL (J k) n ((law h).real (J k))),
    ae_all_iff.2 fun k => ne (zoneR (J k) n ((law h).real (J k)))] with X h1 h2 h3 h4 hX
  exact ⟨s3 X hX, fun k i => ⟨h1 k i, h3 k i, h4 k i, h2 k i⟩⟩

/-- A knot closer than `ρ²` gives a small deviation. -/
theorem small_at (hE : Err f n (Icc 0 1) X (y - ρ') (y + ρ') ω) (hT : ∀ z ∈ knots (Icc 0 1) X,
    ∀ z' ∈ knots (Icc 0 1) X, z.1 < z'.1 → |dv f n z z'| ≤ S) (h0 : 0 ≤ S) (hω : 0 ≤ ω) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hxy : |x - y| + ρ ≤ ρ') (hD : D ⊆ Icc 0 1) (hx : x ∈ D) {s : List Knot}
    (h : IsBest f D X s) (hk : ∃ p ∈ s, |p.1 - x| ≤ ρ ^ 2) (he : ω + ρ * S ≤ e) :
    Small f X s x e := by
  have := abs_le.1 (by linarith : |x - y| ≤ ρ' - ρ)
  exact small_mono (small_near (err_sub hE hD (by linarith) (by linarith))
    (fun z hz z' hz' => hT z (knots_sub hD hz) z' (knots_sub hD hz')) h0 hω hρ hρ1 hx h hk) he

/-- **The lines.** -/
theorem flatLines : FlatLines := by
  intro h K J hh hJ η hη
  have hd := hh.shape.density
  obtain ⟨Q, hQ, E1⟩ := likely_all hh hJ (_root_.half_pos hη)
  have hρ₀ : 0 < min 1 (η / (16 * Q)) := by positivity
  obtain ⟨ρ, r0, r1, E2⟩ := likely_near hh hJ (show 0 < η / 16 by positivity) hρ₀ (_root_.half_pos hη)
  have r2 : ρ ≤ 1 := r1.trans (min_le_left _ _)
  have r3 : ρ * Q ≤ η / 16 := by
    calc ρ * Q ≤ η / (16 * Q) * Q := by gcongr; exact r1.trans (min_le_right _ _)
      _ = _ := by field_simp
  have hL (k : Fin K) : 0 < sSup (J k) - sInf (J k) := sub_pos.2 (Bump.flat_level hh hJ k).1
  -- the knots near the ends
  let δ (k : Fin K) : ℝ := min (ρ ^ 2) ((sSup (J k) - sInf (J k)) / 4)
  have hδ (k : Fin K) : 0 < δ k := lt_min (by positivity) (by linarith [hL k])
  choose κ₁ k1 M1 using fun k => edge_near hd.integrable (edges hh.shape hh.domain hJ k).1
    bddBelow_Icc bddAbove_Icc (hδ k)
  choose κ₂ k2 M2 using fun k => edge_near hd.integrable (edges hh.shape hh.domain hJ k).2
    bddBelow_Icc bddAbove_Icc (hδ k)
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [E1.and E2, Bump.ready hh hJ, gate hh hJ,
    zone_small h J (show 0 < (ρ / 2) ^ 2 / 2 by positivity),
    eventually_all.2 fun k => (tendsto_half h J k).eventually_le_const
      (show 0 < (sSup (J k) - sInf (J k)) / 4 by linarith [hL k]),
    eventually_all.2 fun k => close h J (k1 k), eventually_all.2 fun k => close h J (k2 k),
    eventually_all.2 fun k => hsq.eventually_gt_atTop (Q / κ₁ k),
    eventually_all.2 fun k => hsq.eventually_gt_atTop (Q / κ₂ k),
    hsq.eventually_ge_atTop (16 / η)] with n ⟨T, t1, t2, t3⟩ hR hG g1 g2 c1 c2 b1 b2 b3
  refine ⟨T, t1, t2.trans_eq (by ring), fun X hX s hs k => ?_⟩
  obtain ⟨⟨hT, hne⟩, hE⟩ := t3 X hX
  obtain ⟨hE1, hE2, hE3⟩ := hE k
  have hn : 0 < n := zero_lt_one.trans hR.one
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hs2 : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
  have hf := (hR.twin hh hJ).density.integrable
  obtain ⟨e1, e2⟩ := zone_eq hh hJ n k
  have hw := half_pos hR hh hJ k
  have hw1 := g1 k
  have hw2 := g2 k
  have hGk := hG k
  have d1 : δ k ≤ ρ ^ 2 := min_le_left _ _
  have d2 : δ k ≤ (sSup (J k) - sInf (J k)) / 4 := min_le_right _ _
  have hS0 : 0 ≤ Q * √n := by positivity
  have hω0 : 0 ≤ η / 16 * √n + 1 := by positivity
  have hbig {κ : ℝ} (hκ : 0 < κ) (hb : Q / κ < √n) : Q * √n < κ * n := by
    rw [div_lt_iff₀ hκ] at hb
    calc Q * √n < √n * κ * √n := by gcongr
      _ = κ * (√n * √n) := by ring
      _ = _ := by rw [hs2]
  have he {r : ℝ} (hr : r ≤ ρ) : η / 16 * √n + 1 + r * (Q * √n) ≤ η / 4 * √n := by
    have i1 : 1 ≤ η / 16 * √n := by rw [div_le_iff₀ hη] at b3; linarith
    have i2 : r * (Q * √n) ≤ η / 16 * √n := by
      calc r * (Q * √n) ≤ ρ * (Q * √n) := by gcongr
        _ = ρ * Q * √n := by ring
        _ ≤ _ := by gcongr
    have : 0 ≤ η * √n := by positivity
    linarith
  have hmid : mid (J k) = (sInf (J k) + sSup (J k)) / 2 := rfl
  have key := lines_det hf hn hGk (hne k) hs (E := η * √n) (e := η / 4 * √n) (by linarith) ?_ ?_
  · exact key
  · intro D' hD' s' hs' hP
    have hD : D' ⊆ Icc 0 1 := by
      rcases hD' with rfl | rfl
      · exact subset_rfl
      · exact holed_sub
    have hw' {x : ℝ} (hx : x + δ k ≤ mid (J k) - half h J n k ∨ mid (J k) + half h J n k ≤ x - δ k) :
        Icc 0 1 ∩ Icc (x - δ k) (x + δ k) ⊆ D' := by
      rcases hD' with rfl | rfl
      · exact inter_subset_left
      · rintro y ⟨y1, y2⟩
        refine ⟨y1, fun y3 => ?_⟩
        rw [e1, e2] at y3
        rcases hx with hx | hx <;> linarith [y2.1, y2.2, y3.1, y3.2]
    have wα := hw' (x := sInf (J k)) (.inl (by linarith))
    have wβ := hw' (x := sSup (J k)) (.inr (by linarith))
    have hT' : ∀ z ∈ knots D' X, ∀ z' ∈ knots D' X, z.1 < z'.1 →
        |dv (bumped h J n) n z z'| ≤ Q * √n := fun z hz z' hz' =>
      hT z (knots_sub hD hz) z' (knots_sub hD hz')
    obtain ⟨p, p1, p2⟩ := M1 k _ hf (c1 k) D' hD wα n X _ s' hn hS0 hT' (hbig (k1 k) (b1 k)) hs' hP
    obtain ⟨q, q1, q2⟩ := M2 k _ hf (c2 k) D' hD wβ n X _ s' hn hS0 hT' (hbig (k2 k) (b2 k)) hs' hP
    have h0 := hδ k
    have l0 := hL k
    exact ⟨small_at hE1 hT hS0 hω0 r0 r2 (by simp) hD
        (wα ⟨hGk.sub ⟨le_rfl, by linarith⟩, by linarith, by linarith⟩) hs' ⟨p, p1, p2.trans d1⟩
        (he le_rfl),
      small_at hE3 hT hS0 hω0 r0 r2 (by simp) hD
        (wβ ⟨hGk.sub ⟨by linarith, le_rfl⟩, by linarith, by linarith⟩) hs' ⟨q, q1, q2.trans d1⟩
        (he le_rfl)⟩
  · rintro s' hs' ⟨z, hz, z1, z2⟩
    have m1 := hGk.sub ⟨hGk.lt₁.le, (hGk.lt₂.trans hGk.lt₃).le⟩
    have m2 := hGk.sub ⟨(hGk.lt₁.trans hGk.lt₂).le, hGk.lt₃.le⟩
    rw [e1] at z1 m1
    rw [e2] at z2 m2
    have w2 : half h J n k ≤ ρ / 2 := by nlinarith
    rw [e1, e2]
    exact ⟨small_at (ρ := ρ / 2) hE2 hT hS0 hω0 (by positivity) (by linarith)
        (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hw]; linarith) subset_rfl m1 hs'
        ⟨z, hz, abs_le.2 ⟨by linarith, by linarith⟩⟩ (he (by linarith)),
      small_at (ρ := ρ / 2) hE2 hT hS0 hω0 (by positivity) (by linarith)
        (by rw [add_sub_cancel_left, abs_of_pos hw]; linarith) subset_rfl m2 hs'
        ⟨z, hz, abs_le.2 ⟨by linarith, by linarith⟩⟩ (he (by linarith))⟩

end TwoNormal.Lines
