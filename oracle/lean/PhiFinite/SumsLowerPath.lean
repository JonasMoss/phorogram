module

public import PhiFinite.SumsDefs
public import PhiFinite.BadRound
public import PhiFinite.LevelMeans
public import PhiFinite.MissingMain
import Mathlib.Tactic

/-! # The kinks counted by the level, from below, for one path

9.10 of `oracle/notes/phi-law-finite.md`. A good knot with a positive kink κ in an open quiet window
is mild. So the window passes u or is near u for all u between s and (1-x)κ. There is at most one
such knot in a window. The knots at the ends of the windows are counted separately. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ s σ U Y h x : ℝ} {g : ℕ → ℝ} {N m M : ℕ} {S : Set ℕ}

/-- The size of the set of the u in (s, U) that the window c passes. -/
def passVol (δ e ρ s U Y : ℝ) (S : Set ℕ) (N M c : ℕ) (g : ℕ → ℝ) : ℝ≥0∞ :=
  volume {u | u ∈ Ioo s U ∧ lev δ e ρ Y S (c*N) N M u g < high (c*N) N g}

/-- The size of the set of the u in (s, U) that the window c is near. -/
def nearVol (δ e ρ s U Y h : ℝ) (S : Set ℕ) (N M c : ℕ) (g : ℕ → ℝ) : ℝ≥0∞ :=
  volume {u | u ∈ Ioo s U ∧ lev δ e ρ Y S (c*N) N M u g ≤ high (c*N) N g + h ∧
    highEven (c*N) N g ≤ lev δ e ρ Y S (c*N) N M u g + h}

theorem vol_finite (s U : ℝ) (Q : ℝ → Prop) : volume {u | u ∈ Ioo s U ∧ Q u} ≠ ∞ := by
  have h1 : {u | u ∈ Ioo s U ∧ Q u} ⊆ Ioo s U := fun _ hu => hu.1
  exact ((measure_mono h1).trans_lt (by simp)).ne

/-- The measure of the slices of a measurable set. -/
theorem vol_measurable {A : Set (ℝ × (ℕ → ℝ))} (hA : MeasurableSet A) (s U : ℝ) :
    Measurable fun g : ℕ → ℝ => volume {u | u ∈ Ioo s U ∧ (u, g) ∈ A} := by
  have h1 : MeasurableSet ((Ioo s U ×ˢ univ) ∩ A) :=
    (measurableSet_Ioo.prod MeasurableSet.univ).inter hA
  convert measurable_measure_prodMk_right (μ := volume) h1 using 3
  ext u; simp

theorem passVol_measurable (hδ : 0 < δ) (he : 0 < e) (ρ s U Y : ℝ) (S : Set ℕ) (N M c : ℕ) :
    Measurable (passVol δ e ρ s U Y S N M c) :=
  vol_measurable (measurableSet_lt (lev_measurable hδ he ρ Y S (c*N) N M)
    ((high_measurable (c*N) N).comp measurable_snd)) s U

theorem nearVol_measurable (hδ : 0 < δ) (he : 0 < e) (ρ s U Y h : ℝ) (S : Set ℕ) (N M c : ℕ) :
    Measurable (nearVol δ e ρ s U Y h S N M c) :=
  vol_measurable ((measurableSet_le (lev_measurable hδ he ρ Y S (c*N) N M)
    (((high_measurable (c*N) N).comp measurable_snd).add_const h)).inter
      (measurableSet_le ((highEven_measurable (c*N) N).comp measurable_snd)
        ((lev_measurable hδ he ρ Y S (c*N) N M).add_const h))) s U

/-- **One knot.** The window passes u or is near u for all u between s and (1-x)κ. -/
theorem kink_vol {κ : ℝ} {c : ℕ} (hx : 0 < x) (hκ : 0 < κ) (hU : κ ≤ U) (hs : s ≤ x * κ)
    (hh : 0 ≤ h) (H : ∀ u ∈ Ioo s U, u ≤ (1-x) * κ →
      lev δ e ρ Y S (c*N) N M u g ≤ high (c*N) N g + h) :
    ENNReal.ofReal ((1-2*x) * κ) ≤
      passVol δ e ρ s U Y S N M c g + nearVol δ e ρ s U Y h S N M c g := by
  have h1 : Ioo s ((1-x)*κ) ⊆ {u | u ∈ Ioo s U ∧ lev δ e ρ Y S (c*N) N M u g < high (c*N) N g} ∪
      {u | u ∈ Ioo s U ∧ lev δ e ρ Y S (c*N) N M u g ≤ high (c*N) N g + h ∧
        highEven (c*N) N g ≤ lev δ e ρ Y S (c*N) N M u g + h} := by
    intro u hu
    have h2 : u ∈ Ioo s U := ⟨hu.1, hu.2.trans_le (by nlinarith)⟩
    rcases lt_or_ge (lev δ e ρ Y S (c*N) N M u g) (high (c*N) N g) with h3 | h3
    · exact .inl ⟨h2, h3⟩
    · have h4 : highEven (c*N) N g ≤ high (c*N) N g := topPar_le_top _ _ _ _
      exact .inr ⟨h2, H u h2 hu.2.le, by linarith⟩
  calc _ ≤ volume (Ioo s ((1-x)*κ)) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ _ := (measure_mono h1).trans (measure_union_le _ _)

/-- A sum over knots, at most one in each window. -/
theorem knotSum_windows {P : Finset ℕ} {W : ℕ → ℝ≥0∞} (hW : ∀ c, W c ≠ ∞)
    {f : ℕ → ℕ → ℕ → ℝ} {R : ℕ → Prop}
    (hf : ∀ i p j, Next P i p → Next P p j → f i p j ≤ 0 ∨
      (R p ∧ p/N < m ∧ ENNReal.ofReal (f i p j) ≤ W (p/N)))
    (hR : ∀ p q, R p → R q → p/N = q/N → p = q) :
    ENNReal.ofReal (knotSum P f) ≤ ∑ c ∈ Finset.range m, W c := by
  classical
  let A := P.filter fun p => R p ∧ p/N < m
  have h1 : knotSum P f ≤ ∑ p ∈ A, (W (p/N)).toReal := by
    refine knotSum_points (fun _ _ => ENNReal.toReal_nonneg) fun i p j k1 k2 => ?_
    refine (hf i p j k1 k2).imp id fun h => ⟨Finset.mem_filter.2 ⟨k1.2.1, h.1, h.2.1⟩, ?_⟩
    exact (ENNReal.ofReal_le_iff_le_toReal (hW _)).1 h.2.2
  have inj : Set.InjOn (fun p => p/N) A := fun p hp q hq hpq =>
    hR p q (Finset.mem_filter.1 hp).2.1 (Finset.mem_filter.1 hq).2.1 hpq
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
  simp only [ENNReal.ofReal_toReal (hW _)]
  rw [← Finset.sum_image (f := W) inj]
  refine Finset.sum_le_sum_of_subset fun c hc => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
  exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2.2

/-- Two points of the chain with long bins are not in one window. -/
theorem good_apart {P : Finset ℕ} (hδ : 0 < δ) (hN : 0 < N) (hNρ : N * δ < ρ) {p q : ℕ}
    (hp : ∃ j, Next P p j ∧ ρ ≤ δ * ((j:ℝ) - p)) (hq : ∃ j, Next P q j ∧ ρ ≤ δ * ((j:ℝ) - q))
    (h : p/N = q/N) : p = q := by
  have key {p q : ℕ} (hp : ∃ j, Next P p j ∧ ρ ≤ δ * ((j:ℝ) - p)) (hq : q ∈ P)
      (h : p/N = q/N) : ¬ p < q := fun hpq => by
    obtain ⟨j, h1, h2⟩ := hp
    have h3 := spaced_right hδ hq h1 h2 hpq
    have h4 : q ≤ p + N := by
      have h5 := Nat.div_add_mod p N
      have h6 := Nat.div_add_mod q N
      have h7 := Nat.mod_lt q hN
      rw [h] at h5; omega
    have h5 : (q:ℝ) - p ≤ N := by
      have : (q:ℝ) ≤ p + N := by exact_mod_cast h4
      linarith
    nlinarith
  obtain ⟨j, h1, h2⟩ := hp
  obtain ⟨j', h1', h2'⟩ := hq
  have k1 := key ⟨j, h1, h2⟩ h1'.1 h
  have k2 := key ⟨j', h1', h2'⟩ h1.1 h.symm
  omega

/-- What the window c counts: the u that it passes or is near, and U if it is not quiet. -/
def winCount (δ e ρ s U Y h x : ℝ) (S : Set ℕ) (N M c : ℕ) (g : ℕ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1/(1-2*x)) * (passVol δ e ρ s U Y S N M c g + nearVol δ e ρ s U Y h S N M c g) +
    ENNReal.ofReal U * {g | ¬ Quiet δ Y (c*N) g}.indicator 1 g

theorem winCount_finite (c : ℕ) : winCount δ e ρ s U Y h x S N M c g ≠ ∞ := by
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨vol_finite _ _ _, vol_finite _ _ _⟩),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩
  by_cases h : g ∈ {g | ¬ Quiet δ Y (c*N) g} <;> simp [h]

open scoped Classical in
/-- **One path.** The positive kinks, by the level. -/
theorem kinks_by_level (hδ : 0 < δ) (hN : 0 < N) (hNρ : N * δ < ρ) (hx : 0 < x) (hx1 : 2*x < 1)
    (hσ : 0 < σ) (hs : s ≤ x * σ) (hh : 0 ≤ h) (hM : M = N*m)
    (H : ∀ c < m, Quiet δ Y (c*N) g → LevelKnot δ e ρ s U Y h x S (c*N) N M g) :
    ENNReal.ofReal (kinkSum δ g (chain δ e S M g) fun i p j => 0 < kink δ g i p j) ≤
      ENNReal.ofReal (kinkSum δ g (chain δ e S M g) fun i p j =>
        ¬ GoodKnot δ ρ σ U Y g i p j) +
      (ENNReal.ofReal U * ENNReal.ofReal (knotSum (chain δ e S M g) fun i p j =>
        if p ∈ (Finset.range (m+1)).image (· * N) ∧ GoodKnot δ ρ σ U Y g i p j then 1 else 0) +
      ∑ c ∈ Finset.range m, winCount δ e ρ s U Y h x S N M c g) := by
  set P := chain δ e S M g with hP
  let A := (Finset.range (m+1)).image (· * N)
  rcases le_or_gt U 0 with hU | hU
  · -- there are no good knots
    refine le_add_of_le_of_nonneg (ENNReal.ofReal_le_ofReal (kinkSum_mono fun i p j _ hg => ?_))
      zero_le
    linarith [hg.2.2.2.2.2.1, hg.2.2.2.2.2.2]
  let f (i p j : ℕ) : ℝ := if 0 < kink δ g i p j ∧ GoodKnot δ ρ σ U Y g i p j ∧ p ∉ A
    then |kink δ g i p j| else 0
  let R (p : ℕ) : Prop := ∃ j, Next P p j ∧ ρ ≤ δ * ((j:ℝ) - p)
  have h1 : ENNReal.ofReal (knotSum P f) ≤
      ∑ c ∈ Finset.range m, winCount δ e ρ s U Y h x S N M c g := by
    refine knotSum_windows (N := N) (R := R) (fun c => winCount_finite c) (fun i p j k1 k2 => ?_)
      fun p q hp hq => good_apart hδ hN hNρ hp hq
    dsimp only [f]
    split_ifs with k3
    swap
    · exact .inl le_rfl
    obtain ⟨k3, k4, k5⟩ := k3
    have ⟨g1, g2, g3, g4, g5, g6, g7⟩ := k4
    rw [abs_of_pos k3] at g6 g7 ⊢
    have hpM : p < N*m := by
      have : j ≤ M := pts_le k2.2.1
      have := k2.2.2.1
      omega
    have hc : p/N < m := Nat.div_lt_of_lt_mul hpM
    refine .inr ⟨⟨j, k2, g2⟩, hc, ?_⟩
    by_cases hQ : Quiet δ Y (p/N*N) g
    · have h5 := Nat.div_add_mod' p N
      have h7 := Nat.mod_lt p hN
      have h6 : p/N*N ≠ p := fun h8 =>
        k5 (Finset.mem_image.2 ⟨p/N, Finset.mem_range.2 (by omega), h8⟩)
      have k6 := kink_vol (c := p/N) (g := g) hx k3 g7 (hs.trans (by gcongr)) hh
        fun u hu hu' => (H _ hc hQ i p j ⟨k1, k2, by omega, by omega, g1, g2, g3, g4, g5, k3⟩
          u hu).1 hu'
      refine le_trans ?_ (le_add_of_nonneg_right zero_le)
      have h8 : 0 < 1 - 2*x := by linarith
      calc _ = ENNReal.ofReal (1/(1-2*x)) * ENNReal.ofReal ((1-2*x) * kink δ g i p j) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
        _ ≤ _ := by gcongr
    · refine le_trans ?_ (le_add_of_nonneg_left zero_le)
      rw [indicator_of_mem (by exact hQ), Pi.one_apply, mul_one]
      exact ENNReal.ofReal_le_ofReal g7
  have h2 : kinkSum δ g P (fun i p j => 0 < kink δ g i p j) ≤
      kinkSum δ g P (fun i p j => ¬ GoodKnot δ ρ σ U Y g i p j) +
        (U * knotSum P (fun i p j => if p ∈ A ∧ GoodKnot δ ρ σ U Y g i p j then 1 else 0) +
          knotSum P f) := by
    rw [kinkSum_ifs hδ, kinkSum_ifs hδ, ← knotSum_mul, ← knotSum_add, ← knotSum_add]
    refine knotSum_le fun i p j _ _ => ?_
    have h3 := abs_nonneg (kink δ g i p j)
    by_cases k1 : GoodKnot δ ρ σ U Y g i p j <;> by_cases k2 : 0 < kink δ g i p j <;>
      by_cases k3 : p ∈ A <;> simp only [f, k1, k2, k3] <;> simp
    · exact k1.2.2.2.2.2.2
    · exact hU.le
  refine (ENNReal.ofReal_le_ofReal h2).trans (ENNReal.ofReal_add_le.trans
    (add_le_add le_rfl (ENNReal.ofReal_add_le.trans (add_le_add ?_ h1))))
  rw [ENNReal.ofReal_mul hU.le]

end OracleCount.PhiFinite
