module

public import CantorBins.StairFull
public import TameBins.FlatTheorem
import Mathlib.Tactic

/-!
# Full best cores on a flat interval

A full best core of a density of the class has nearly the greatest number of bins on each flat
interval (`flat_full`). The first part is the counting argument for good samples (`inside_full`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace CantorBins.Stair
open TameBins
open TameBins.FlatPiece
open FreeCuts (Knot below upto)
open TameBins.Gap (IsBest knots)
open OracleCount.CLT (aff winHi)
open OracleCount (inside mem_inside iidLaw draw uniformLaw)

variable {n K : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {α β c e η ε t : ℝ}

/-- **A full best core has nearly all possible knots in a flat interval.** It follows
from `meets_on` in `TameBins/FlatMove.lean`, as `inside_ge` does, but for the core itself. Only meetings at observations can be missing, at most
two on each line. -/
theorem inside_full (hf : Integrable f) (hn : 0 < n) (hD : IsClosed D) (hS : Setup f n D X α β c)
    (hY : Nice (smp α β X))
    (he : ∀ s, IsBest f D X s → Padded D s → Small f X s α e ∧ Small f X s β e)
    (hK : 0 < K) (hε : 0 ≤ ε) (hT : FlatPiece.Stable K η ε (smp α β X))
    (hη : 4*e ≤ η * √(num' α β X))
    (h : IsBest f D X s) (hF : Full X s) :
    (ups (line 0 (num' α β X)) (smp α β X) (Ioc 0 1) : ℝ) - (3*ε*√(num' α β X) + 3*K + 1) ≤
      Rest.inside (Icc α β) s := by
  classical
  have g := sub_pos.2 hS.lt
  obtain ⟨Z, S, c', d', x, m, n2, n0, hx⟩ := meets_on hf hn hD hS hY he hK hε hT hη h
  set k := num' α β X
  set Y := smp α β X with hYdef
  -- the meetings at observations
  let G : Finset (Fin k) := (S.filter fun i => 0 < d' i).biUnion
    fun i => (toFinite (onGrid (c' i) (d' i) Y)).toFinset
  have hG : G.card ≤ 2*K := by
    refine (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ 2 fun i hi => ?_)).trans ?_
    · rw [← Set.ncard_eq_toFinset_card]
      exact hY.grid _ _ (Finset.mem_filter.1 hi).2.ne'
    · rw [smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans n2)
  let Zb := Z.filter fun κ => ∃ i, Y i = x κ
  have hZb : Zb.card ≤ 2*K := by
    refine le_trans ?_ hG
    have hb : ∀ κ ∈ Zb, ∃ i, Y i = x κ := fun κ hκ => (Finset.mem_filter.1 hκ).2
    rcases Zb.eq_empty_or_nonempty with h0 | ⟨κ₀, h0⟩
    · simp [h0]
    have : Nonempty (Fin k) := ⟨(hb κ₀ h0).choose⟩
    choose! φ hφ using hb
    refine Finset.card_le_card_of_injOn φ (fun κ hκ => ?_) fun κ hκ κ' hκ' e => ?_
    · have hκZ := (Finset.mem_filter.1 hκ).1
      refine Finset.mem_biUnion.2 ⟨m κ, Finset.mem_filter.2 ⟨(hx κ hκZ).1.1, (hx κ hκZ).1.2.1⟩, ?_⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨κ, by rw [hφ κ hκ]; exact (hx κ hκZ).1.2.2⟩
    · have h1 := (hx κ (Finset.mem_filter.1 hκ).1).2.1
      have h2 := (hx κ' (Finset.mem_filter.1 hκ').1).2.1
      rw [← hφ κ hκ, e, hφ κ' hκ', h2] at h1
      omega
  -- the other meetings are knots
  have hZ : ∀ κ ∈ Z \ Zb, κ + below X α ∈ counts (Icc α β) s := by
    intro κ hκ
    obtain ⟨hκZ, hκb⟩ := Finset.mem_sdiff.1 hκ
    have hno : ∀ i, Y i ≠ x κ := fun i hi => hκb (Finset.mem_filter.2 ⟨hκZ, i, hi⟩)
    obtain ⟨-, hbel, -, hon, hI⟩ := hx κ hκZ
    set x := x κ
    refine mem_counts.2 ⟨(aff α β x, κ + below X α), ?_, Ioo_subset_Icc_self hI, rfl⟩
    refine hon.resolve_right ?_
    rintro ⟨u, p, q, v, e1, e2, e3, e4, e5⟩
    refine hF u p q v e1 ?_ _ e2 e3 (fun i hi => ?_) (by rw [hbel]; exact e5)
    · by_contra h9
      have h9 : (q.2 : ℝ) - p.2 ≤ 0 := by
        have : (q.2 : ℝ) ≤ p.2 := by exact_mod_cast not_lt.1 h9
        linarith
      exact absurd e4 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h9 (sub_nonneg.2 (e2.trans e3).le)))
    · -- an observation there is an observation of `Y`
      simp only at hi
      let A := inside X (Ico α β)
      have h3 : i ∈ A := mem_inside.mpr (by rw [hi]; exact Ioo_subset_Ico_self hI)
      obtain ⟨j, hj⟩ : i ∈ range (A.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact h3
      refine hno j ?_
      change (X (A.orderEmbOfFin rfl j) - α)/(β-α) = x
      rw [hj, hi]; unfold aff; field_simp; ring
  have n1 : Z.card ≤ Rest.inside (Icc α β) s + 1 + 2*K := by
    have h1 : (Z \ Zb).card ≤ (counts (Icc α β) s).card :=
      Finset.card_le_card_of_injOn (fun κ => κ + below X α) (fun κ hκ => hZ κ hκ)
        fun a _ b _ hab => Nat.add_right_cancel hab
    have h2 := (inside_card (I := Icc α β) ordConnected_Icc (core_iff.1 h.1).2.1).1
    have h3 := Finset.card_le_card_sdiff_add_card (s := Z) (t := Zb)
    omega
  have n7 : (Z.card:ℝ) ≤ Rest.inside (Icc α β) s + 1 + 2*K := by exact_mod_cast n1
  linarith

/-- **On a flat interval a full best core has nearly the greatest number of bins**, for most samples
and for all such cores at once. The proof follows `flat_compare` for good samples. -/
theorem flat_full (hf : Shape f) (hD : IsDomain f D) {K' : ℕ} {J : Fin K' → Set ℝ} (hJ : Flats f J)
    (k : Fin K') {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∃ I : (Fin n → ℝ) → ℝ,
      Mean (samples f n) I δ ∧ ∀ᵐ X ∂samples f n, I X < 1 → ∀ s, IsBest f D X s → Full X s →
        onFlat winHi f (J k) n (draw n X) ≤
          Rest.inside (Icc (sInf (J k)) (sSup (J k))) s + δ * √n := by
  have hden := hf.density
  have hprob := hden.prob
  have hR (n : ℕ) := flat_restricts hden (hJ.flat k) n
  have hset (n : ℕ) := ae_setup hden hD (hJ.flat k) n
  have hhi (n : ℕ) (hn : 0 < n) := flat_hi hden (hJ.flat k) hn
  let ε : ℝ := δ/6
  have hε : 0 < ε := by positivity
  obtain ⟨K, hK, η, hgood⟩ := flat_good hf hD hJ k hε (show ε ≤ δ/5 by simp only [ε]; linarith)
  set α := sInf (J k)
  set β := sSup (J k)
  have hsq : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hgood, hsq.eventually_ge_atTop (2*(3*K+4)/δ)]
    with n hn2 ⟨I, mI, hI⟩ e1
  have hn : 0 < n := by omega
  refine ⟨I, ⟨mI.nonneg, mI.int, mI.le.trans (le_of_eq (by ring))⟩, ?_⟩
  obtain ⟨c₀, hset⟩ := hset n
  have hnice : ∀ᵐ X ∂samples f n, Nice (smp α β X) :=
    split_ae measurableSet_Ico (hR n) (p := fun _ Y => Nice Y) fun j _ => ae_nice j
  filter_upwards [hset, hnice, hI, hhi n hn] with X x1 x2 x3 x8 hI1 s hbest hF
  have hflat : (onFlat winHi f (J k) n (draw n X) : ℝ) = meetNo (smp α β X) := by rw [x8]; rfl
  rw [hflat]
  obtain ⟨-, hT, e, heη, he⟩ := x3 hI1
  have hskn : √(num' α β X : ℝ) ≤ √n := Real.sqrt_le_sqrt (by exact_mod_cast num_le α β X)
  have hKn : 3*(K:ℝ)+4 ≤ δ/2*√n := by
    rw [div_le_iff₀ hδ] at e1; linarith
  have hεn : 3*ε*√(num' α β X) ≤ δ/2*√n := by
    have : ε ≤ δ/6 := le_rfl
    calc 3*ε*√(num' α β X) ≤ 3*(δ/6)*√n := by gcongr
      _ = _ := by ring
  have h1 := inside_full hden.integrable hn hD.closed x1 x2 he hK hε.le hT heη hbest hF
  have h3 : (meetNo (smp α β X) : ℝ) ≤ ups (line 0 (num' α β X)) (smp α β X) (Ioc 0 1) + 3 := by
    exact_mod_cast meet_le x2
  linarith

end CantorBins.Stair
