module

public import TameBins.FlatNear
public import TameBins.FlatCross
import Mathlib.Tactic

/-!
# From knots of best cores to up-crossings of the uniform sample

`Y` is the sample in the flat interval `[α,β)`, scaled to `[0,1)`, with `k` observations.
`inside_le`: the number of bins in the interval is at most 2 plus the number of up-crossings of `Y`
over one line that is close to the diagonal. `meets_on`: in all but few cells, the places where the
diagonal is crossed give knots on one line. `inside_ge`: if the numbers of up-crossings are stable
(`Stable`), then more knots in the interval give about as many bins as the diagonal has up-crossings.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open FreeCuts (Knot below upto)
open FreeCuts.Notch (Rel)
open Gap (IsBest knots)
open OracleCount.CLT (aff)
open OracleCount (inside mem_inside)

variable {n K : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {α β c e η ε t : ℝ}

/-- The number of observations in the interval. -/
abbrev num' (α β : ℝ) (X : Fin n → ℝ) : ℕ := (part α β X).1

/-- The scaled sample. -/
abbrev smp (α β : ℝ) (X : Fin n → ℝ) : Fin (num' α β X) → ℝ := (part α β X).2

theorem card_part (α β : ℝ) (X : Fin n → ℝ) (P : ℝ → Prop) :
    Set.ncard {i | P (smp α β X i)} = Set.ncard {i | X i ∈ Ico α β ∧ P ((X i - α)/(β-α))} := by
  classical
  let A := inside X (Ico α β)
  refine Set.ncard_congr (fun i _ => A.orderEmbOfFin rfl i) ?_ ?_ ?_
  · intro i hi
    exact ⟨mem_inside.mp (A.orderEmbOfFin_mem rfl i), hi⟩
  · intro i j _ _ hij; exact (A.orderEmbOfFin rfl).injective hij
  · rintro i ⟨h1, h2⟩
    have h3 : i ∈ A := mem_inside.mpr h1
    obtain ⟨j, hj⟩ : i ∈ range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact h3
    refine ⟨j, ?_, hj⟩
    change P ((X (A.orderEmbOfFin rfl j) - α)/(β-α))
    rw [hj]; exact h2

theorem below_ncard {k : ℕ} (Y : Fin k → ℝ) (t : ℝ) : below Y t = Set.ncard {i | Y i < t} := by
  classical
  rw [below, ← Set.ncard_coe_finset]; congr 1; ext i; simp

theorem upto_ncard {k : ℕ} (Y : Fin k → ℝ) (t : ℝ) : upto Y t = Set.ncard {i | Y i ≤ t} := by
  classical
  rw [upto, ← Set.ncard_coe_finset]; congr 1; ext i; simp

theorem below_part (h : α < β) (X : Fin n → ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    below (smp α β X) t + below X α = below X (aff α β t) := by
  have g := sub_pos.2 h
  have h1 : α ≤ aff α β t := by unfold aff; nlinarith [ht.1]
  have h2 : aff α β t ≤ β := by unfold aff; nlinarith [ht.2]
  rw [below_ncard, card_part α β X (· < t), below_ncard, below_ncard, ← Set.ncard_union_eq _ (toFinite _) (toFinite _)]
  · congr 1; ext i
    have e : (X i - α)/(β-α) < t ↔ X i < aff α β t := by
      rw [div_lt_iff₀ g]; unfold aff; constructor <;> intro h <;> linarith
    simp only [mem_union, mem_ofPred_eq, e, mem_Ico]
    constructor
    · rintro (⟨-, h3⟩ | h3)
      · exact h3
      · exact h3.trans_le h1
    · intro h3
      rcases lt_or_ge (X i) α with h4 | h4
      · exact .inr h4
      · exact .inl ⟨⟨h4, h3.trans_le h2⟩, h3⟩
  · rw [disjoint_left]
    rintro i ⟨⟨h3, -⟩, -⟩ h4
    exact absurd h3 (not_le.2 h4)

theorem upto_part (h : α < β) (X : Fin n → ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hβ : upto X β = below X β) : upto X (aff α β t) ≤ upto (smp α β X) t + below X α := by
  have g := sub_pos.2 h
  have h2 : aff α β t ≤ β := by unfold aff; nlinarith [ht.2]
  rw [upto_ncard, upto_ncard, card_part α β X (· ≤ t), below_ncard]
  have hb : ∀ i, X i ≠ β := by
    intro i hi
    have := below_succ (Y := X) (t := β + 1) (i := i) (by linarith)
    rw [upto_ncard, below_ncard] at hβ
    have h3 : {i | X i < β} ⊂ {i | X i ≤ β} :=
      ⟨fun j (hj : X j < β) => show X j ≤ β from hj.le,
        fun h => lt_irrefl β (by simpa [hi] using h (show i ∈ {i | X i ≤ β} from hi.le))⟩
    exact (Set.ncard_lt_ncard h3 (toFinite _)).ne' hβ
  refine (Set.ncard_le_ncard ?_ (toFinite _)).trans (Set.ncard_union_le _ _)
  intro i hi
  have hi : X i ≤ aff α β t := hi
  rcases lt_or_ge (X i) α with h4 | h4
  · exact .inr h4
  · refine .inl ⟨⟨h4, lt_of_le_of_ne (hi.trans h2) (hb i)⟩, ?_⟩
    rw [div_le_iff₀ g]; unfold aff at hi; linarith

theorem num_eq (h : α < β) (X : Fin n → ℝ) : num' α β X + below X α = below X β := by
  have h1 := below_part h X (t := 1) ⟨zero_le_one, le_rfl⟩
  have h2 : below (smp α β X) 1 = num' α β X := by
    rw [below_ncard]
    have : {i | smp α β X i < 1} = univ := by ext i; simpa using (part_mem h X i).2
    rw [this, Set.ncard_univ]; simp
  rw [h2] at h1
  rw [h1]; congr 1; unfold aff; ring

/-- A line in the new coordinates. -/
theorem line_aff (X : Fin n → ℝ) (α β r d t : ℝ) : line (r + d*α - below X α) (d*(β-α)) t =
    r + d * aff α β t - below X α := by unfold line aff; ring

theorem lam_aff (h : α < β) (X : Fin n → ℝ) (t : ℝ) :
    lam X α β (aff α β t) = num' α β X * t + below X α := by
  have h1 : (num' α β X : ℝ) + below X α = below X β := by exact_mod_cast num_eq h X
  have := (sub_pos.2 h).ne'
  rw [lam, ← h1]; unfold aff; field_simp; ring

/-- What is needed almost surely from the sample in the interval. -/
structure Nice {k : ℕ} (Y : Fin k → ℝ) : Prop where
  inj : Function.Injective Y
  mem : ∀ i, Y i ∈ Ioo (0:ℝ) 1
  grid : ∀ c d : ℝ, d ≠ 0 → (onGrid c d Y).ncard ≤ 2

/-- The conclusion of `structure_flat` at the ends. -/
theorem inside_le (hf : Integrable f) (hn : 0 < n) (hD : IsClosed D) (hS : Setup f n D X α β c)
    (hY : Nice (smp α β X))
    (he : ∀ s, IsBest f D X s → Padded D s → Small f X s α e ∧ Small f X s β e)
    (h : IsBest f D X s) : Rest.inside (Icc α β) s = 0 ∨ ∃ r d : ℝ, |r| ≤ 4*e ∧
      |r + d - num' α β X| ≤ 4*e ∧
      Rest.inside (Icc α β) s ≤ ups (line r d) (smp α β X) (Ioc 0 1) + 2 := by
  classical
  have hlt := hS.lt
  have g := sub_pos.2 hlt
  have hc := (inside_card (I := Icc α β) ordConnected_Icc (core_iff.1 h.1).2.1).2
  rcases (structure_flat hf hn hD hS he h).1 with h1 | ⟨r, d, h1, h2, h3⟩
  · left; omega
  rcases hc with hc | hc
  · exact .inl hc
  by_cases hd : d = 0
  · left
    have : (counts (Icc α β) s).card ≤ 1 := by
      refine Finset.card_le_one.2 fun k hk k' hk' => ?_
      obtain ⟨w, hw, hI, rfl⟩ := mem_counts.1 hk
      obtain ⟨w', hw', hI', rfl⟩ := mem_counts.1 hk'
      have := h3 w hw hI; have := h3 w' hw' hI'
      simp only [hd, zero_mul, add_zero] at *
      exact_mod_cast (by linarith : (w.2:ℝ) = w'.2)
    omega
  right
  set k := num' α β X
  set Y := smp α β X
  have e0 : aff α β 0 = α := by unfold aff; ring
  have e1 : aff α β 1 = β := by unfold aff; ring
  have l0 := line_aff X α β r d 0
  have l1 := line_aff X α β r d 1
  have m0 := lam_aff hlt X 0
  have m1 := lam_aff hlt X 1
  rw [e0] at l0 m0
  rw [e1] at l1 m1
  refine ⟨r + d*α - below X α, d*(β-α), ?_, ?_, ?_⟩
  · convert h1 using 2; rw [m0]; ring
  · convert h2 using 2; rw [m1]; ring
  let W : Finset Knot := (s.toFinset.filter fun z => z.1 ∈ Icc α β).image fun z =>
    ((z.1 - α)/(β-α), z.2 - below X α)
  have hz : ∀ z ∈ s, z.1 ∈ Icc α β → (z.1 - α)/(β-α) ∈ Icc (0:ℝ) 1 ∧
      aff α β ((z.1 - α)/(β-α)) = z.1 ∧ below X α ≤ z.2 := by
    intro z hz hI
    have hk := ((core_iff.1 h.1).2.2.1 z hz).2
    exact ⟨⟨div_nonneg (by linarith [hI.1]) g.le, (div_le_one g).2 (by linarith [hI.2])⟩,
      by unfold aff; field_simp; ring, (FreeCuts.below_mono X hI.1).trans hk.1⟩
  have key := knots_le_ups (c := r + d*α - below X α) (d := d*(β-α)) (I := Ioc 0 1) (W := W)
    hY.inj (fun i => ⟨(hY.mem i).1, (hY.mem i).2.le⟩) fun w hw => by
      obtain ⟨z, hz', rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨hzs, hI⟩ := Finset.mem_filter.1 hz'
      have hzs := List.mem_toFinset.1 hzs
      obtain ⟨k1, k2, k3⟩ := hz z hzs hI
      have hk := ((core_iff.1 h.1).2.2.1 z hzs).2
      have b1 := below_part hlt X k1
      have b2 := upto_part hlt X k1 hS.right
      rw [k2] at b1 b2
      change below Y _ + _ = _ at b1
      change _ ≤ upto Y _ + _ at b2
      have b3 := hk.1
      have b4 := hk.2
      refine ⟨by simp only; omega, by simp only; omega, ?_⟩
      simp only
      rw [line_aff, k2, Nat.cast_sub k3, h3 z hzs hI]
  have hW : (W.image Prod.snd).card = (counts (Icc α β) s).card := by
    refine Finset.card_bij (fun κ _ => κ + below X α) (fun κ hκ => ?_)
      (fun a _ b _ hab => Nat.add_right_cancel hab) fun κ hκ => ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hκ
      obtain ⟨z, hz', rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨hzs, hI⟩ := Finset.mem_filter.1 hz'
      have hzs := List.mem_toFinset.1 hzs
      have := (hz z hzs hI).2.2
      exact mem_counts.2 ⟨z, hzs, hI, by simp only; omega⟩
    · obtain ⟨z, hzs, hI, rfl⟩ := mem_counts.1 hκ
      have := (hz z hzs hI).2.2
      exact ⟨z.2 - below X α, Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨z, Finset.mem_filter.2
        ⟨List.mem_toFinset.2 hzs, hI⟩, rfl⟩, rfl⟩, by omega⟩
  have := hY.grid (r + d*α - below X α) (d*(β-α)) (mul_ne_zero hd g.ne')
  omega

/-- **Places where knots can be inserted.** Nearly all meetings of the diagonal with the data in the
interval have such places on at most `K` lines. -/
theorem meets_on (hf : Integrable f) (hn : 0 < n) (hD : IsClosed D) (hS : Setup f n D X α β c)
    (hY : Nice (smp α β X))
    (he : ∀ s, IsBest f D X s → Padded D s → Small f X s α e ∧ Small f X s β e)
    (hK : 0 < K) (hε : 0 ≤ ε) (hT : Stable K η ε (smp α β X)) (hη : 4*e ≤ η * √(num' α β X))
    (h : IsBest f D X s) : ∃ (Z S : Finset ℕ) (c d x : ℕ → ℝ) (m : ℕ → ℕ), S.card ≤ K ∧
      (ups (line 0 (num' α β X)) (smp α β X) (Ioc 0 1) : ℝ) - (3*ε*√(num' α β X) + K) ≤ Z.card ∧
      ∀ κ ∈ Z, (m κ ∈ S ∧ 0 < d (m κ) ∧ line (c (m κ)) (d (m κ)) (x κ) = κ) ∧
        below X (aff α β (x κ)) = κ + below X α ∧
        ((aff α β (x κ), κ + below X α) : Knot) ∈ knots D X ∧
        On s (aff α β (x κ), κ + below X α) ∧ aff α β (x κ) ∈ Ioo α β := by
  classical
  have hlt := hS.lt
  have g := sub_pos.2 hlt
  obtain ⟨t₁, t₂, H⟩ := (structure_flat hf hn hD hS he h).2
  set k := num' α β X with hk
  set Y := smp α β X with hYdef
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  let w : ℝ := 1/K
  have hw : 0 < w := by positivity
  have hKw : (K:ℝ)*w = 1 := by simp only [w]; field_simp
  let bad (m : ℕ) : Prop := t₁ ∈ Ioo (aff α β (m*w)) (aff α β (m*w+w)) ∨
    t₂ ∈ Ioo (aff α β (m*w)) (aff α β (m*w+w))
  let S := (Finset.range K).filter fun m => ¬ bad m
  let B := (Finset.range K).filter bad
  have mono {x y : ℝ} (h : x < y) : aff α β x < aff α β y := by unfold aff; nlinarith
  have monole {x y : ℝ} (h : x ≤ y) : aff α β x ≤ aff α β y := by unfold aff; nlinarith
  have a0 : aff α β 0 = α := by unfold aff; ring
  have a1 : aff α β 1 = β := by unfold aff; ring
  have cellm (m : ℕ) (hm : m < K) : (0:ℝ) ≤ m*w ∧ m*w+w ≤ 1 := by
    refine ⟨by positivity, ?_⟩
    have : ((m:ℝ)+1) ≤ K := by exact_mod_cast hm
    calc (m:ℝ)*w+w = (m+1)*w := by ring
      _ ≤ K*w := by gcongr
      _ = 1 := hKw
  -- at most two bad cells
  have hB : B.card ≤ 2 := by
    have one (x : ℝ) : ((Finset.range K).filter fun m : ℕ =>
        x ∈ Ioo (aff α β (m*w)) (aff α β (m*w+w))).card ≤ 1 := by
      have key {i j : ℕ} (hi : x ∈ Ioo (aff α β (i*w)) (aff α β (i*w+w)))
          (hj : x ∈ Ioo (aff α β (j*w)) (aff α β (j*w+w))) : ¬ i < j := fun hij => by
        have : ((i:ℝ)+1) ≤ j := by exact_mod_cast hij
        have := monole (show (i:ℝ)*w+w ≤ j*w by nlinarith)
        linarith [hi.2, hj.1]
      refine Finset.card_le_one.2 fun i hi j hj => ?_
      have hi := (Finset.mem_filter.1 hi).2
      have hj := (Finset.mem_filter.1 hj).2
      exact le_antisymm (not_lt.1 (key hj hi)) (not_lt.1 (key hi hj))
    have : B ⊆ ((Finset.range K).filter fun m : ℕ => t₁ ∈ Ioo (aff α β (m*w)) (aff α β (m*w+w))) ∪
        (Finset.range K).filter fun m : ℕ => t₂ ∈ Ioo (aff α β (m*w)) (aff α β (m*w+w)) := by
      intro m hm
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
      rcases h2 with h2 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h2⟩)
    have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have := one t₁; have := one t₂
    omega
  -- the lines in the good cells
  have lines : ∀ m ∈ S, ∃ r d : ℝ, |r + d * aff α β (m*w) - lam X α β (aff α β (m*w))| ≤ 4*e ∧
      |r + d * aff α β (m*w+w) - lam X α β (aff α β (m*w+w))| ≤ 4*e ∧
      (0 < d → ∀ z : Knot, aff α β (m*w) < z.1 → z.1 ≤ aff α β (m*w+w) → (z.2:ℝ) = r + d*z.1 →
        0 < z.2 → z.2 < n → On s z) := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
    obtain ⟨c1, c2⟩ := cellm m (Finset.mem_range.1 h1)
    have h3 := not_or.1 h2
    exact H _ _ (a0.symm.le.trans (monole c1)) (mono (by linarith)) ((monole c2).trans a1.le) h3.1 h3.2
  choose! r d l1 l2 l3 using lines
  let c' (m : ℕ) : ℝ := r m + d m * α - below X α
  let d' (m : ℕ) : ℝ := d m * (β-α)
  obtain ⟨Z, z1, z2⟩ := cells_meet hY.inj hw S c' d'
  have n2 : S.card ≤ K := (Finset.card_filter_le _ _).trans (by simp)
  choose! m hm hd x x1 x2 x3 using fun κ hκ => (z2 κ hκ).2.2
  refine ⟨Z, S, c', d', x, m, n2, ?_, fun κ hκ => ?_⟩
  swap
  · refine ⟨⟨hm κ hκ, hd κ hκ, x3 κ hκ⟩, ?_⟩
    obtain ⟨k0, kk, -⟩ := z2 κ hκ
    have hm := hm κ hκ
    have hd := hd κ hκ
    have x1 := x1 κ hκ
    have x2 := x2 κ hκ
    have x3 := x3 κ hκ
    set m := m κ
    set x := x κ
    have hmK := Finset.mem_range.1 (Finset.mem_filter.1 hm).1
    obtain ⟨c1, c2⟩ := cellm m hmK
    have x0 : 0 < x := c1.trans_lt x1.1
    have xl : x < 1 := by
      by_contra hx1
      have h1 : below Y x = k := by
        rw [below_ncard]
        have : {i | Y i < x} = univ := by
          ext i; simpa using (hY.mem i).2.trans_le (not_lt.1 hx1)
        rw [this, Set.ncard_univ]; simp [hk]
      omega
    have hI : aff α β x ∈ Ioo α β := ⟨a0.symm.trans_lt (mono x0), (mono xl).trans_eq a1⟩
    have hb := below_part hlt X (t := x) ⟨x0.le, xl.le⟩
    have hne := num_eq hlt X
    change below Y x + _ = _ at hb
    change k + _ = _ at hne
    have hnn := (FreeCuts.below_le_upto X β).trans (FreeCuts.upto_le X β)
    have hbel : below X (aff α β x) = κ + below X α := by rw [← hb, x2]
    refine ⟨hbel, ⟨hS.sub (Ioo_subset_Icc_self hI), ?_⟩, ?_, hI⟩
    · exact ⟨hbel.le, hbel.ge.trans (FreeCuts.below_le_upto _ _)⟩
    · refine l3 m hm (pos_of_mul_pos_left hd g.le) _ (mono x1.1) (monole x1.2) ?_ (by simp only; omega)
        (by simp only; omega)
      have : r m + d m * aff α β x - below X α = κ := by rw [← line_aff]; exact x3
      push_cast; linarith
  -- the count
  have n3 : ∀ m ∈ S, (ups (line 0 k) Y (cellAt w m) : ℝ) ≤
      ups (line (c' m) (d' m)) Y (cellAt w m) + ε*√k/K := by
    intro m hm
    have hmK := Finset.mem_range.1 (Finset.mem_filter.1 hm).1
    have h1 := (hT m hmK).2 (c' m) (d' m) (by
      refine le_trans (le_of_eq ?_) ((l1 m hm).trans hη)
      rw [line_aff, lam_aff hlt]; congr 1; ring) (by
      refine le_trans (le_of_eq ?_) ((l2 m hm).trans hη)
      rw [line_aff, lam_aff hlt]; congr 1; ring)
    linarith [(abs_le.1 h1).1]
  have n4 : (ups (line 0 k) Y (Ioc 0 1) : ℝ) =
      ∑ m ∈ S, (ups (line 0 k) Y (cellAt w m) : ℝ) + ∑ m ∈ B, (ups (line 0 k) Y (cellAt w m) : ℝ) := by
    have h1 := ups_sum (line 0 k) Y hw.le K
    rw [hKw] at h1
    rw [h1, add_comm]; push_cast
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have n5 : ∑ m ∈ B, (ups (line 0 k) Y (cellAt w m) : ℝ) ≤ 2*(ε*√k) := by
    refine (Finset.sum_le_card_nsmul _ _ (ε*√k) fun m hm =>
      (hT m (Finset.mem_range.1 (Finset.mem_filter.1 hm).1)).1).trans ?_
    rw [nsmul_eq_mul]
    have : (B.card:ℝ) ≤ 2 := by exact_mod_cast hB
    gcongr
  have n6 : ∑ m ∈ S, (ups (line 0 k) Y (cellAt w m) : ℝ) ≤ Z.card + K + ε*√k := by
    refine (Finset.sum_le_sum n3).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : (∑ m ∈ S, (ups (line (c' m) (d' m)) Y (cellAt w m) : ℝ)) ≤ Z.card + S.card := by
      exact_mod_cast z1
    have h2 : (S.card:ℝ) ≤ K := by exact_mod_cast n2
    have h3 : (S.card:ℝ) * (ε*√k/K) ≤ ε*√k := by
      calc _ ≤ (K:ℝ)*(ε*√k/K) := by gcongr
        _ = _ := by field_simp
    linarith
  rw [n4]; linarith

/-- **More knots in the interval.** -/
theorem inside_ge (hf : Integrable f) (hn : 0 < n) (hD : IsClosed D) (hS : Setup f n D X α β c)
    (hY : Nice (smp α β X))
    (he : ∀ s, IsBest f D X s → Padded D s → Small f X s α e ∧ Small f X s β e)
    (hK : 0 < K) (hε : 0 ≤ ε) (hT : Stable K η ε (smp α β X)) (hη : 4*e ≤ η * √(num' α β X))
    (h : IsBest f D X s) : ∃ s', IsBest f D X s' ∧ (∀ z ∈ s, z ∈ s') ∧
      (∀ z ∈ s', z ∉ s → z.1 ∈ Ioo α β) ∧
      (ups (line 0 (num' α β X)) (smp α β X) (Ioc 0 1) : ℝ) - (3*ε*√(num' α β X) + K + 1) ≤
        Rest.inside (Icc α β) s' := by
  classical
  obtain ⟨Z, _, _, _, x, _, _, n0, hx⟩ := meets_on hf hn hD hS hY he hK hε hT hη h
  let Z' : Finset Knot := Z.image fun κ => (aff α β (x κ), κ + below X α)
  have hZ : ∀ z ∈ Z', z ∈ knots D X ∧ On s z ∧ z.1 ∈ Ioo α β := by
    intro z hz
    obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 hz
    exact (hx κ hκ).2.2
  obtain ⟨s', s1, s2⟩ := free_fill hf hn Z' h fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.1⟩
  refine ⟨s', s1, fun z hz => (s2 z).2 (.inl hz), fun z hz hzs =>
    (hZ z (((s2 z).1 hz).resolve_left hzs)).2.2, ?_⟩
  have n1 : Z.card ≤ Rest.inside (Icc α β) s' + 1 := by
    refine le_trans ?_ (inside_card ordConnected_Icc (core_iff.1 s1.1).2.1).1
    refine Finset.card_le_card_of_injOn (fun κ => κ + below X α) (fun κ hκ => ?_)
      fun a _ b _ hab => Nat.add_right_cancel hab
    have hz := Finset.mem_image_of_mem (fun κ => ((aff α β (x κ), κ + below X α) : Knot)) hκ
    exact mem_counts.2 ⟨_, (s2 _).2 (.inr hz), Ioo_subset_Icc_self (hZ _ hz).2.2, rfl⟩
  have n7 : (Z.card:ℝ) ≤ Rest.inside (Icc α β) s' + 1 := by exact_mod_cast n1
  linarith

end TameBins.FlatPiece
