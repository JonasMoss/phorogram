module

public import TwoNormal.CountUpper
import Mathlib.Tactic

/-!
# Knots near a line: at least as many bins as crossings

In each of `K` cells the data meet a line close to the given one about as often as they cross the
given line. Such a meeting is a knot, an observation, or a contact. At most two observations are on
each line, and there are at most `C` contacts (`lower`). The proof follows
`CantorBins.Stair.inside_full`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Count
open TameBins TameBins.FlatPiece
open FreeCuts (Knot below upto)
open Gap (IsCore knots)
open OracleCount.CLT (aff)
open OracleCount (inside mem_inside)

variable {n K k C : ℕ} {X : Fin n → ℝ} {D : Set ℝ} {s : List Knot} {Y : Fin k → ℝ}
  {α β u g r d e A η ε t : ℝ}

/-- One place is inside of at most one cell. -/
theorem one_cell (K : ℕ) (x : ℝ) : ((Finset.range K).filter fun m : ℕ =>
    x ∈ Ioo ((m : ℝ) * (1 / K)) (m * (1 / K) + 1 / K)).card ≤ 1 := by
  have key {i j : ℕ} (hi : x ∈ Ioo ((i : ℝ) * (1 / K)) (i * (1 / K) + 1 / K))
      (hj : x ∈ Ioo ((j : ℝ) * (1 / K)) (j * (1 / K) + 1 / K)) : ¬ i < j := fun hij => by
    have h1 : ((i : ℝ) + 1) ≤ j := by exact_mod_cast hij
    have h2 : (0 : ℝ) ≤ 1 / K := by positivity
    nlinarith [hi.2, hj.1]
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  have hi := (Finset.mem_filter.1 hi).2
  have hj := (Finset.mem_filter.1 hj).2
  exact le_antisymm (not_lt.1 (key hj hi)) (not_lt.1 (key hi hj))

/-- A meeting of the scaled data with a line, in the old coordinates. -/
theorem place (hlt : α < β) (hY : Nice (smp α β X)) {x : ℝ} {κ : ℕ} (x0 : 0 < x)
    (hκ : κ < num' α β X) (h2 : below (smp α β X) x = κ) : aff α β x ∈ Ioo α β ∧
      below X (aff α β x) = κ + below X α ∧ κ + below X α < n ∧
      ((∀ i, smp α β X i ≠ x) → ∀ i, X i ≠ aff α β x) := by
  classical
  have g := sub_pos.2 hlt
  have xl : x < 1 := by
    by_contra hx1
    have h1 : below (smp α β X) x = num' α β X := by
      rw [below_ncard]
      have : {i | smp α β X i < x} = univ := by
        ext i; simpa using (hY.mem i).2.trans_le (not_lt.1 hx1)
      rw [this, Set.ncard_univ]; simp
    omega
  have hI : aff α β x ∈ Ioo α β := by unfold aff; constructor <;> nlinarith
  have hb := below_part hlt X (t := x) ⟨x0.le, xl.le⟩
  have hne := num_eq hlt X
  have hnn := (FreeCuts.below_le_upto X β).trans (FreeCuts.upto_le X β)
  refine ⟨hI, by rw [← hb, h2], by omega, fun hno i hi => ?_⟩
  let A := inside X (Ico α β)
  have h3 : i ∈ A := mem_inside.mpr (by rw [hi]; exact Ioo_subset_Ico_self hI)
  obtain ⟨j, hj⟩ : i ∈ range (A.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact h3
  refine hno j ?_
  change (X (A.orderEmbOfFin rfl j) - α) / (β - α) = x
  rw [hj, hi]; unfold aff; field_simp; ring

/-- A point on a chord of the core is a knot, an observation, or a contact. -/
theorem on_contact {z : Knot} (h : On s z) (hx : ∀ i, X i ≠ z.1)
    (hb : below X z.1 = z.2) : z ∈ s ∨ z.1 ∈ contacts X s := by
  refine h.imp_right ?_
  rintro ⟨u, p, q, v, e1, e2, e3, e4, e5⟩
  refine ⟨hx, u, p, q, v, e1, ?_, e2, e3, by rw [hb]; exact e5⟩
  by_contra h9
  have h9 : (q.2 : ℝ) - p.2 ≤ 0 := by
    have : (q.2 : ℝ) ≤ p.2 := by exact_mod_cast not_lt.1 h9
    linarith
  exact absurd e4 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h9 (sub_nonneg.2 (e2.trans e3).le)))

/-- **At least as many bins as crossings**, up to the contacts. -/
theorem lower (hlt : α < β) (hY : Nice (smp α β X))
    (h : IsCore D X s) (hK : 0 < K) (hε : 0 ≤ ε) (hT : Firm K A η ε (smp α β X))
    (hN : Near X α β A u g) (he : e ≤ η * √(num' α β X)) (hF : Follows n α β e (line u g) s)
    (hC : NearFull C X s) :
    (ups (pull X α β u g) (smp α β X) (Ioc 0 1) : ℝ) ≤
      Rest.inside (Icc α β) s + C + 3 * ε * √(num' α β X) + 3 * K + 1 := by
  classical
  have gab := sub_pos.2 hlt
  have hs := (core_iff.1 h).2.1
  obtain ⟨t₁, t₂, H⟩ := hF.2
  set k := num' α β X with hk
  set Y := smp α β X with hYdef
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  let w : ℝ := 1 / K
  have hw : 0 < w := by positivity
  let T (t : ℝ) := (t - α) / (β - α)
  have hTT (t x y : ℝ) (h : t ∈ Ioo (aff α β x) (aff α β y)) : T t ∈ Ioo x y := by
    obtain ⟨h1, h2⟩ := h
    unfold aff at h1 h2
    exact ⟨by rw [lt_div_iff₀ gab]; linarith, by rw [div_lt_iff₀ gab]; linarith⟩
  let bad (m : ℕ) : Prop := T t₁ ∈ Ioo ((m : ℝ) * w) (m * w + w) ∨
    T t₂ ∈ Ioo ((m : ℝ) * w) (m * w + w)
  let S := (Finset.range K).filter fun m => ¬ bad m
  let B := (Finset.range K).filter bad
  have mono {x y : ℝ} (h : x < y) : aff α β x < aff α β y := by unfold aff; nlinarith
  have monole {x y : ℝ} (h : x ≤ y) : aff α β x ≤ aff α β y := by unfold aff; nlinarith
  have hB : B.card ≤ 2 := by
    have h1 := Finset.card_union_le ((Finset.range K).filter fun m : ℕ =>
      T t₁ ∈ Ioo ((m : ℝ) * w) (m * w + w)) ((Finset.range K).filter fun m : ℕ =>
        T t₂ ∈ Ioo ((m : ℝ) * w) (m * w + w))
    rw [← Finset.filter_or] at h1
    have h2 := one_cell K (T t₁)
    have h3 := one_cell K (T t₂)
    exact h1.trans (by simpa [w] using add_le_add h2 h3)
  -- the lines in the good cells
  have lines : ∀ m ∈ S, ∃ r d : ℝ, |r + d * aff α β (m * w) - line u g (aff α β (m * w))| ≤ e ∧
      |r + d * aff α β (m * w + w) - line u g (aff α β (m * w + w))| ≤ e ∧
      (0 < d → ∀ z : Knot, aff α β (m * w) < z.1 → z.1 ≤ aff α β (m * w + w) →
        (z.2 : ℝ) = r + d * z.1 → 0 < z.2 → z.2 < n → On s z) := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
    obtain ⟨c1, c2⟩ := cell_mem (Finset.mem_range.1 h1)
    have h3 := not_or.1 h2
    exact H _ _ ((aff_zero α β).symm.le.trans (monole c1)) (mono (by linarith))
      ((monole c2).trans (aff_one α β).le) (fun h => h3.1 (hTT _ _ _ h)) fun h => h3.2 (hTT _ _ _ h)
  choose! r d l1 l2 l3 using lines
  let c' (m : ℕ) : ℝ := r m + d m * α - below X α
  let d' (m : ℕ) : ℝ := d m * (β - α)
  obtain ⟨Z, z1, z2⟩ := cells_meet hY.inj hw S c' d'
  have n2 : S.card ≤ K := (Finset.card_filter_le _ _).trans (by simp)
  choose! m hm hd x x1 x2 x3 using fun κ hκ => (z2 κ hκ).2.2
  have hpl (κ : ℕ) (hκ : κ ∈ Z) := place hlt hY
    ((cell_mem (Finset.mem_range.1 (Finset.mem_filter.1 (hm κ hκ)).1)).1.trans_lt (x1 κ hκ).1)
    (z2 κ hκ).2.1 (x2 κ hκ)
  -- the meetings at observations
  let G : Finset (Fin k) := (S.filter fun i => 0 < d' i).biUnion
    fun i => (toFinite (onGrid (c' i) (d' i) Y)).toFinset
  have hG : G.card ≤ 2 * K := by
    refine (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ 2 fun i hi => ?_)).trans ?_
    · rw [← Set.ncard_eq_toFinset_card]
      exact hY.grid _ _ (Finset.mem_filter.1 hi).2.ne'
    · rw [smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans n2)
  let Zb := Z.filter fun κ => ∃ i, Y i = x κ
  have hZb : Zb.card ≤ 2 * K := by
    refine le_trans ?_ hG
    have hb : ∀ κ ∈ Zb, ∃ i, Y i = x κ := fun κ hκ => (Finset.mem_filter.1 hκ).2
    rcases Zb.eq_empty_or_nonempty with h0 | ⟨κ₀, h0⟩
    · simp [h0]
    have : Nonempty (Fin k) := ⟨(hb κ₀ h0).choose⟩
    choose! φ hφ using hb
    refine Finset.card_le_card_of_injOn φ (fun κ hκ => ?_) fun κ hκ κ' hκ' e => ?_
    · have hκZ := (Finset.mem_filter.1 hκ).1
      refine Finset.mem_biUnion.2 ⟨m κ, Finset.mem_filter.2 ⟨hm κ hκZ, hd κ hκZ⟩, ?_⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨κ, by rw [hφ κ hκ]; exact x3 κ hκZ⟩
    · rw [← x2 κ (Finset.mem_filter.1 hκ).1, ← x2 κ' (Finset.mem_filter.1 hκ').1, ← hφ κ hκ,
        ← hφ κ' hκ', e]
  -- the contacts
  let Zc := Z.filter fun κ => aff α β (x κ) ∈ contacts X s
  have hZc : Zc.card ≤ C := by
    have inj : Set.InjOn (fun κ => aff α β (x κ)) Zc := by
      intro κ hκ κ' hκ' e
      have h1 := (hpl κ (Finset.mem_filter.1 hκ).1).2.1
      have h2 := (hpl κ' (Finset.mem_filter.1 hκ').1).2.1
      simp only at e
      rw [e, h2] at h1
      omega
    have h1 : ((fun κ => aff α β (x κ)) '' (Zc : Set ℕ)).encard ≤ C := by
      refine (encard_le_encard ?_).trans hC
      rintro _ ⟨κ, hκ, rfl⟩
      exact (Finset.mem_filter.1 hκ).2
    rw [inj.encard_image, Set.encard_coe_eq_coe_finsetCard] at h1
    exact_mod_cast h1
  -- the other meetings are knots
  have hZ : ∀ κ ∈ Z \ (Zb ∪ Zc), κ + below X α ∈ counts (Icc α β) s := by
    intro κ hκ
    obtain ⟨hκZ, hκb⟩ := Finset.mem_sdiff.1 hκ
    obtain ⟨hI, hbel, hln, hob⟩ := hpl κ hκZ
    have hno := hob fun i hi => hκb (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hκZ, i, hi⟩))
    have k0 := (z2 κ hκZ).1
    have hon : On s (aff α β (x κ), κ + below X α) := by
      refine l3 (m κ) (hm κ hκZ) (pos_of_mul_pos_left (hd κ hκZ) gab.le) _ (mono (x1 κ hκZ).1)
        (monole (x1 κ hκZ).2) ?_ (by simp only; omega) hln
      have : r (m κ) + d (m κ) * aff α β (x κ) - below X α = κ := by
        rw [← line_aff]; exact x3 κ hκZ
      push_cast; linarith
    refine mem_counts.2 ⟨(aff α β (x κ), κ + below X α),
      (on_contact hon hno hbel).resolve_right fun h => ?_, Ioo_subset_Icc_self hI, rfl⟩
    exact hκb (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hκZ, h⟩))
  have n1 : Z.card ≤ Rest.inside (Icc α β) s + 1 + 2 * K + C := by
    have h1 : (Z \ (Zb ∪ Zc)).card ≤ (counts (Icc α β) s).card :=
      Finset.card_le_card_of_injOn (fun κ => κ + below X α) (fun κ hκ => hZ κ hκ)
        fun a _ b _ hab => Nat.add_right_cancel hab
    have h2 := (inside_card (I := Icc α β) ordConnected_Icc hs).1
    have h3 := Finset.card_le_card_sdiff_add_card (s := Z) (t := Zb ∪ Zc)
    have h4 := Finset.card_union_le Zb Zc
    omega
  have a0 := hN.start
  have a1 := hN.stop hlt
  have n3 : ∀ m ∈ S, (ups (pull X α β u g) Y (cellAt w m) : ℝ) ≤
      ups (line (c' m) (d' m)) Y (cellAt w m) + ε * √k / K := by
    intro m hm
    have hmK := Finset.mem_range.1 (Finset.mem_filter.1 hm).1
    have h1 := (hT m hmK _ _ a0 a1).2 (c' m) (d' m)
      (by rw [pull_sub]; exact (l1 m hm).trans he) (by rw [pull_sub]; exact (l2 m hm).trans he)
    unfold pull
    linarith [(abs_le.1 h1).1]
  have n4 : (ups (pull X α β u g) Y (Ioc 0 1) : ℝ) =
      ∑ m ∈ S, (ups (pull X α β u g) Y (cellAt w m) : ℝ) +
        ∑ m ∈ B, (ups (pull X α β u g) Y (cellAt w m) : ℝ) := by
    rw [ups_cells hK, add_comm]; push_cast
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have n5 : ∑ m ∈ B, (ups (pull X α β u g) Y (cellAt w m) : ℝ) ≤ 2 * (ε * √k) := by
    refine (Finset.sum_le_card_nsmul _ _ (ε * √k) fun m hm =>
      (hT m (Finset.mem_range.1 (Finset.mem_filter.1 hm).1) _ _ a0 a1).1).trans ?_
    rw [nsmul_eq_mul]
    have : (B.card : ℝ) ≤ 2 := by exact_mod_cast hB
    gcongr
  have n6 : ∑ m ∈ S, (ups (pull X α β u g) Y (cellAt w m) : ℝ) ≤ Z.card + K + ε * √k := by
    refine (Finset.sum_le_sum n3).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : (∑ m ∈ S, (ups (line (c' m) (d' m)) Y (cellAt w m) : ℝ)) ≤ Z.card + S.card := by
      exact_mod_cast z1
    have h2 : (S.card : ℝ) ≤ K := by exact_mod_cast n2
    have h3 : (S.card : ℝ) * (ε * √k / K) ≤ ε * √k := by
      calc _ ≤ (K : ℝ) * (ε * √k / K) := by gcongr
        _ = _ := by field_simp
    linarith
  have n7 : (Z.card : ℝ) ≤ Rest.inside (Icc α β) s + 1 + 2 * K + C := by exact_mod_cast n1
  rw [n4]; linarith

end TwoNormal.Count
