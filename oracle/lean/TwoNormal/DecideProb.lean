module

public import TwoNormal.LinesEvent
public import TwoNormal.LinesZone
import Mathlib.Tactic

/-!
# Likely events for the decision

For most samples from the density with bumps all count errors are at most `Q √n` (`likely_all`), the
errors close to one given place for each flat interval are a small multiple of `√n` (`likely_near`),
and finitely many given places are not observations (`likely_nice`). `events` puts these together:
small windows at both ends of each flat interval on two scales, the zone around the bump, and a knot
of each best core near both ends.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open TameBins TameBins.FlatPiece
open Gap (IsBest knots)

variable {h f : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {D : Set ℝ} {X : Fin n → ℝ}

/-- **All count errors** are of the order `√n`. -/
theorem likely_all (hh : Level h) (hJ : Flats h J) {η : ℝ} (hη : 0 < η) : ∃ Q : ℝ, 1 ≤ Q ∧
    Lines.Likely h J η fun n X => ∀ z ∈ knots (Icc (0 : ℝ) 1) X, ∀ z' ∈ knots (Icc (0 : ℝ) 1) X,
      z.1 < z'.1 → |dv (bumped h J n) n z z'| ≤ Q * √n := by
  obtain ⟨Q, hQ, H⟩ := Lines.err_all hη
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [Bump.ready hh hJ] with n hR
  exact H _ _ (hR.twin hh hJ).density n hR.one

/-- **The errors close to a place** in or near each flat interval are small. The distance `ρ` does
not depend on the places. -/
theorem likely_near (hh : Level h) (hJ : Flats h J) {η ω ρ₀ : ℝ} (hη : 0 < η) (hω : 0 < ω)
    (hρ₀ : 0 < ρ₀) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ x : Fin K → ℝ, Lines.Likely h J η fun n X => ∀ k,
      Err (bumped h J n) n (Icc 0 1) X (x k - ρ) (x k + ρ) (ω * √n + 1) := by
  obtain ⟨ρ, h1, h2, H⟩ := Lines.err_near hω hρ₀ (show 0 < η / (K + 1) by positivity)
  refine ⟨ρ, h1, h2, fun x => Lines.Likely.all hη.le fun k => ?_⟩
  filter_upwards [Bump.ready hh hJ] with n hR
  exact H _ _ (x k) (hR.twin hh hJ).density (Lines.le_two hR hh hJ) n (zero_lt_one.trans hR.one)

/-- The observations are different, and they are not at given places. -/
theorem likely_nice (hh : Level h) (hJ : Flats h J) {η : ℝ} (hη : 0 ≤ η) (t : ℕ → Finset ℝ) :
    Lines.Likely h J η fun n X => Function.Injective X ∧ ∀ x ∈ t n, ∀ i, X i ≠ x := by
  filter_upwards [Bump.ready hh hJ] with n hR
  have hd := (hR.twin hh hJ).density
  have := hd.prob_samples n
  refine Lines.exists_event (B := ∅) (by simpa using hη) ?_
  filter_upwards [samples_inj hd n,
    (t n).eventually_all.2 fun x _ => samples_ne hd n x] with X h1 h2 _
  exact ⟨h1, h2⟩

/-- What the decision needs from the sample near the flat interval `J k`: small errors in windows of
length `g` and `δ` at both ends and in the zone, and knots near both ends. -/
structure Good (h : ℝ → ℝ) (J : Fin K → Set ℝ) (n : ℕ) (X : Fin n → ℝ) (ε₁ g ε₀ δ : ℝ)
    (k : Fin K) : Prop where
  no : ∀ i, X i ≠ sInf (J k) ∧ X i ≠ zoneL (J k) n ((law h).real (J k)) ∧
    X i ≠ zoneR (J k) n ((law h).real (J k)) ∧ X i ≠ sSup (J k)
  left₁ : Err (bumped h J n) n (Icc 0 1) X (sInf (J k) - g) (sInf (J k) + g) (ε₁ * √n)
  right₁ : Err (bumped h J n) n (Icc 0 1) X (sSup (J k) - g) (sSup (J k) + g) (ε₁ * √n)
  left₀ : Err (bumped h J n) n (Icc 0 1) X (sInf (J k) - δ) (sInf (J k) + δ) (ε₀ * √n)
  right₀ : Err (bumped h J n) n (Icc 0 1) X (sSup (J k) - δ) (sSup (J k) + δ) (ε₀ * √n)
  zone : Err (bumped h J n) n (Icc 0 1) X (zoneL (J k) n ((law h).real (J k)))
    (zoneR (J k) n ((law h).real (J k))) (ε₀ * √n)
  near : ∀ s, IsBest (bumped h J n) (Icc 0 1) X s → Padded (Icc 0 1) s →
    (∃ p ∈ s, |p.1 - sInf (J k)| ≤ δ) ∧ ∃ q ∈ s, |q.1 - sSup (J k)| ≤ δ

theorem Err.mono {lo hi lo' hi' S S' : ℝ} (hE : Err f n D X lo hi S) (h1 : lo ≤ lo')
    (h2 : hi' ≤ hi) (h3 : S ≤ S') : Err f n D X lo' hi' S' := fun z hz z' hz' g1 g2 g3 =>
  (hE z hz z' hz' (h1.trans g1) g2 (g3.trans h2)).trans h3

theorem tendsto_root : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- **Knots near the ends**, if the count errors are at most `Q √n`. -/
theorem near_ends (hh : Level h) (hJ : Flats h J) (Q : ℝ) (hQ : 0 ≤ Q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ,
      (∀ z ∈ knots (Icc (0 : ℝ) 1) X, ∀ z' ∈ knots (Icc (0 : ℝ) 1) X, z.1 < z'.1 →
        |dv (bumped h J n) n z z'| ≤ Q * √n) → ∀ k s, IsBest (bumped h J n) (Icc 0 1) X s →
          Padded (Icc 0 1) s →
            (∃ p ∈ s, |p.1 - sInf (J k)| ≤ δ) ∧ ∃ q ∈ s, |q.1 - sSup (J k)| ≤ δ := by
  have hi := hh.shape.density.integrable
  have one (x : ℝ) (hE : Edge h (Icc 0 1) x) : ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ,
      (∀ z ∈ knots (Icc (0 : ℝ) 1) X, ∀ z' ∈ knots (Icc (0 : ℝ) 1) X, z.1 < z'.1 →
        |dv (bumped h J n) n z z'| ≤ Q * √n) → ∀ s, IsBest (bumped h J n) (Icc 0 1) X s →
          Padded (Icc 0 1) s → ∃ p ∈ s, |p.1 - x| ≤ δ := by
    obtain ⟨κ, hκ, H⟩ := Lines.edge_near hi hE bddBelow_Icc bddAbove_Icc hδ
    filter_upwards [Bump.ready hh hJ, Lines.close h J hκ,
      tendsto_root.eventually_gt_atTop (Q / κ)] with n hR hc hb X hT s hs hP
    have hn : 0 < n := zero_lt_one.trans hR.one
    have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    refine H _ (hR.twin hh hJ).density.integrable hc _ subset_rfl inter_subset_left n X _ s hn
      (by positivity) hT ?_ hs hP
    rw [div_lt_iff₀ hκ] at hb
    calc Q * √n < √n * κ * √n := by gcongr
      _ = κ * (√n * √n) := by ring
      _ = _ := by rw [Real.mul_self_sqrt n.cast_nonneg]
  have he k := edges hh.shape hh.domain hJ k
  filter_upwards [eventually_all.2 fun k => one _ (he k).1, eventually_all.2 fun k =>
    one _ (he k).2] with n h1 h2 X hT k s hs hP
  exact ⟨h1 k X hT s hs hP, h2 k X hT s hs hP⟩

/-- **The events for the decision.** The bound `R` depends only on `η` and the density. The window
`g` is chosen after `ε₁`, and the window `δ` after `g` and `ε₀`. -/
theorem events (hh : Level h) (hJ : Flats h J) {η : ℝ} (hη : 0 < η) : ∃ R : ℝ, 1 ≤ R ∧
    ∀ ε₁ : ℝ, 0 < ε₁ → ∀ g₀ : ℝ, 0 < g₀ → ∃ g : ℝ, 0 < g ∧ g ≤ g₀ ∧
      ∀ ε₀ : ℝ, 0 < ε₀ → ∀ δ₀ : ℝ, 0 < δ₀ → ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
        Lines.Likely h J η fun n X => Function.Injective X ∧
          (∀ z ∈ knots (Icc (0 : ℝ) 1) X, ∀ z' ∈ knots (Icc (0 : ℝ) 1) X, z.1 < z'.1 →
            |dv (bumped h J n) n z z'| ≤ R * √n) ∧ ∀ k, Good h J n X ε₁ g ε₀ δ k := by
  classical
  have h7 : 0 < η / 7 := by positivity
  obtain ⟨R, hR1, E⟩ := likely_all hh hJ h7
  refine ⟨R, hR1, fun ε₁ he₁ g₀ hg₀ => ?_⟩
  obtain ⟨g, g1, g2, G⟩ := likely_near hh hJ h7 (_root_.half_pos he₁) hg₀
  refine ⟨g, g1, g2, fun ε₀ he₀ δ₀ hδ₀ => ?_⟩
  obtain ⟨δ, d1, d2, H⟩ := likely_near hh hJ h7 (_root_.half_pos he₀) hδ₀
  refine ⟨δ, d1, d2, ?_⟩
  have N := likely_nice hh hJ h7.le fun n => Finset.univ.biUnion fun k : Fin K =>
    {sInf (J k), zoneL (J k) n ((law h).real (J k)), zoneR (J k) n ((law h).real (J k)), sSup (J k)}
  have big {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ε / 2 * √n + 1 ≤ ε * √n := by
    filter_upwards [tendsto_root.eventually_ge_atTop (2 / ε)] with n hn
    rw [div_le_iff₀ hε] at hn
    linarith
  refine ((N.and E).and (((G fun k => sInf (J k)).and (G fun k => sSup (J k))).and
    ((H fun k => sInf (J k)).and ((H fun k => sSup (J k)).and (H fun k => mid (J k)))))).mono
      (by linarith) ?_
  filter_upwards [big he₁, big he₀, Lines.zone_small h J d1,
    near_ends hh hJ R (by linarith) d1] with n b1 b0 hz hn X
      ⟨⟨⟨hX, hno⟩, hE⟩, ⟨G1, G2⟩, H1, H2, H3⟩
  refine ⟨hX, hE, fun k => ?_⟩
  obtain ⟨e1, e2⟩ := Lines.zone_eq hh hJ n k
  have hzk := hz k
  have no {x : ℝ} (hx : x ∈ ({sInf (J k), zoneL (J k) n ((law h).real (J k)),
      zoneR (J k) n ((law h).real (J k)), sSup (J k)} : Finset ℝ)) (i : Fin n) : X i ≠ x :=
    hno x (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hx⟩) i
  exact ⟨fun i => ⟨no (by simp) i, no (by simp) i, no (by simp) i, no (by simp) i⟩,
    Err.mono (G1 k) le_rfl le_rfl b1, Err.mono (G2 k) le_rfl le_rfl b1,
    Err.mono (H1 k) le_rfl le_rfl b0, Err.mono (H2 k) le_rfl le_rfl b0,
    Err.mono (H3 k) (by linarith) (by linarith) b0, hn X hE k⟩

end TwoNormal.Decide
