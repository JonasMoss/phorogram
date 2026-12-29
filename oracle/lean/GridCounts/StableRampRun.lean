module
public import GridCounts.StableRampRunScale
public import GridCounts.StableRampStarts
public import GridCounts.StableRampAdjacent
public import GridCounts.StableSlideWideRun
import Mathlib.Tactic

/-! # Ramps on the spans of short portions of a path

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Charge starts near an exceptional cell using a long edge in the next run. The last incomplete cell is always exceptional. The same bound also pays for starts whose short portions can have excessive span.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_ramp_starts {R G ε q : ℝ} (hR : 1 ≤ R) (hG : 0 < G)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let B := (2:ℝ)^d
        let Z := B^16/t^2
        let H := B^10/t^4
        let S := latticeSites 0 u
        let L := (k:ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
            let I := rampOff S (u*k) (G/t^6) H Z (linePath p)
            ((rampStarts I Z y m).card:ℝ) + (wideStarts Z (2^(7*d)) y m).card ≤ ε*L*t := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨K,hK,h₁⟩ := stable_ramp hR hq'
  obtain ⟨J,hJ,h₂⟩ := stable_wide_starts hR hq'
  obtain ⟨δ,hδ,h₃⟩ := stable_long hR (half_pos hε) hq'
  have hm (l : ℕ) (hl : 1 ≤ l) : Tendsto (fun d : ℕ => l*d) atTop atTop :=
    tendsto_atTop_mono (fun d => show id d ≤ l*d by simpa using Nat.mul_le_mul_right d hl)
      tendsto_id
  have htend := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [(hm 8 (by decide)).eventually h₃,(hm 2 (by decide)).eventually longSpan_bound,
    htend.eventually_ge_atTop (8*G),htend.eventually_ge_atTop ((4*(K*G+1)+J)/(ε/2))]
    with d h₃ hP hg he
  have hR' := zero_lt_one.trans_le hR
  filter_upwards [h₁,h₂,h₃,stable_large_scale.eventually_ge_atTop (((2:ℝ)^d)^16),
    Ioo_mem_nhdsGT (by positivity : (0:ℝ) < (1/4)/(δ*R))] with u h₁ h₂ h₃ ht hu k hk hl hr
  intro t B Z H S L
  have hu' := hu.1
  have ht' : 0 < t := by unfold t; positivity
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hZ : 0 < Z := by unfold Z B; positivity
  obtain ⟨hz,hH,hγ,hg',hz'⟩ := ramp_run_scale hB hG hg ht
  have hn : (⌊u*k/Z⌋₊:ℝ)*Z ≤ u*k := (le_div_iff₀ hZ).mp (Nat.floor_le (by positivity))
  obtain ⟨E,hE,ha⟩ := h₁ k hk hl hr hZ hz hn (by positivity) hH hγ
  obtain ⟨F,hF,hb⟩ := h₂ k hk hl hr Z hZ hz
  obtain ⟨U,hU,hc⟩ := h₃ k hk hl hr
  refine ⟨(E ∪ F) ∪ U,(measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hE hF)) hU).trans_eq (by ring)),?_⟩
  intro p hp y m hy I
  simp only [Set.mem_union,not_or] at hp
  have htol : δ*L*u ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hδ.le) hu'.le).trans
      ((lt_div_iff₀' (by positivity : 0 < δ*R)).mp hu.2).le
  have ha' : (I.card:ℝ) ≤ K*(G*t/B^12)+1 := by
    have hv := ha p hp.1.1
    have hI := card_union_le (rampCells S (u*k) (G/t^6) H Z ⌊u*k/Z⌋₊ (linePath p)) {⌊u*k/Z⌋₊}
    rw [card_singleton] at hI
    refine (Nat.cast_le.mpr hI).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    refine add_le_add (hv.trans_eq ?_) le_rfl
    rw [← hg']
    ring
  let P := longSpan (2*d)
  let M : ℕ := 2^(7*d)
  have hb' := hb p hp.1.2 M (by unfold M; positivity) (hy.mono htol)
  rw [show √Z = B^8/t from hz'] at hb'
  have hc' : ((shortRuns Z P y m).card:ℝ) ≤ ε/2*L*t := by
    have h := hc p hp.2 hy
    have hZ' : Z = 2^(2*(8*d))/t^2 := by
      unfold Z B
      rw [← pow_mul,show d*16 = 2*(8*d) by omega]
    rw [hZ']
    simpa only [P,longSpan,show 4*(2*d) = 8*d by omega] using h
  have hP' : (P:ℝ)+1 ≤ B^10 := by
    unfold B
    rw [← pow_mul,show d*10 = 5*(2*d) by omega]
    exact hP
  have hM : (M:ℝ) ≤ B^7 := by
    unfold B M
    push_cast
    rw [← pow_mul,mul_comm d]
  have h₄ := ramp_run_budget hB hG ht hK hJ hP' hM he (half_pos hε)
  have h₅ := (Nat.cast_le (α:=ℝ)).mpr (hy.1.rampStarts_le I hZ P)
  push_cast at h₅
  have h₆ := (add_le_add (mul_le_mul_of_nonneg_left ha'
    (by positivity : 0 ≤ 4*((P:ℝ)+1))) hb').trans h₄
  have h₇ : ε/2*t ≤ ε/2*L*t := by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hl) ht'.le
  change ((rampStarts I Z y m).card:ℝ) + (wideStarts Z M y m).card ≤ _
  linarith only [h₅,h₆,h₇,hc']

end OracleCount.GridCone
