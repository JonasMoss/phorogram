module

public import RegularSecond.GoalsLineExact

/-! # Bin assignments after aligning the phase representatives

A change of bin on [−R,R] forces the observation into one of finitely
many short intervals about the edges of the first grid. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ}


variable {G H : ℝ × ℝ} {m R r d F : ℝ}

/-- Align the phases by the nearest integer shift. If the origins are both
zero then the shift is zero. -/
def labelShift (G H : ℝ × ℝ) : ℤ := round (G.2 / G.1 - H.2 / H.1)

/-- Empirical fraction of observations whose bin changes after the shift. -/
def share (G H : ℝ × ℝ) (X : Fin n → ℝ) : ℝ :=
  (∑ i, if bin G.1 G.2 (X i) + labelShift G H = bin H.1 H.2 (X i)
    then (0:ℝ) else 1) / n

def labels (M : ℝ) : Finset ℤ := Finset.Icc (-⌈M⌉) ⌈M⌉

theorem mem_labels {k : ℤ} {M : ℝ} (h : |(k:ℝ)| ≤ M) : k ∈ labels M := by
  rw [labels,Finset.mem_Icc]
  exact_mod_cast abs_le.mp (h.trans (Int.le_ceil M))

theorem card_labels {M : ℝ} (h : 0 ≤ M) : ((labels M).card:ℝ) ≤ 2*M+3 := by
  have := Int.ceil_nonneg h
  rw [labels,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.ceil_lt_add_one M]

private theorem edge_between {u v : ℝ} (h : ⌈u⌉ ≠ ⌈v⌉) :
    ∃ k : ℤ, |u - k| ≤ |u-v| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · refine ⟨⌈u⌉,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (Int.le_ceil u))]
    linarith [Int.lt_ceil.mp hlt,neg_abs_le (u-v)]
  · refine ⟨⌈v⌉,?_⟩
    rw [abs_of_pos (sub_pos.mpr (Int.lt_ceil.mp hgt))]
    linarith [Int.le_ceil v, le_abs_self (u-v)]

/-- A short interval around an edge, with tails excluded. -/
def strip (R r z : ℝ) : Set ℝ := {x | |x| ≤ R ∧ |x-z| ≤ r}

theorem edge_of_change (hm : 1 ≤ m) (hR : 1 ≤ R) (hr : 0 < r) (hd : 0 < d)
    (hd1 : d * (R+1) ≤ 1) (hdr : d * (R+1) ≤ r * (m/2))
    (hμ : m/2 ≤ 1/G.1 ∧ 1/G.1 ≤ 2*m) (hg : gridDist G H ≤ d)
    {x : ℝ} (hx : |x| ≤ R) (hne : bin G.1 G.2 x + labelShift G H ≠ bin H.1 H.2 x) :
    ∃ j ∈ labels (2*m*R+2), x ∈ strip R r ((j + Int.fract (G.2/G.1)) / (1/G.1)) := by
  let u := (x-G.2)/G.1
  let v := (x-H.2)/H.1 + (-(labelShift G H:ℝ))
  have hn : ⌈u⌉ ≠ ⌈v⌉ := by
    unfold v
    rw [← Int.cast_neg,Int.ceil_add_intCast]
    change ⌈u⌉ - 1 + labelShift G H ≠ ⌈(x-H.2)/H.1⌉ - 1 at hne
    omega
  have hμ0 : 0 < 1/G.1 := by linarith [hμ.1]
  have hR0 : 0 < R := by linarith
  have h1 := max_le_iff.mp hg
  have huv : |u-v| ≤ d*(R+1) := by
    have e : u-v = (1/G.1-1/H.1)*x - (G.2/G.1-H.2/H.1-labelShift G H) := by
      unfold u v; ring
    rw [e,mul_add d,mul_one]
    refine (abs_sub _ _).trans (add_le_add ?_ h1.2)
    rw [abs_mul]
    exact mul_le_mul h1.1 hx (abs_nonneg _) hd.le
  obtain ⟨k,hk⟩ := edge_between hn
  let j := k + ⌊G.2/G.1⌋
  have he : |1/G.1*x - (j + Int.fract (G.2/G.1))| ≤ d*(R+1) := by
    rw [show 1/G.1*x - (j + Int.fract (G.2/G.1)) = u-k by
      unfold u j; push_cast; rw [add_assoc,Int.floor_add_fract]; ring]
    exact hk.trans huv
  refine ⟨j,mem_labels ?_,hx,?_⟩
  · have ht : |1/G.1*x| ≤ 2*m*R := by
      rw [abs_mul,abs_of_pos hμ0]
      exact mul_le_mul hμ.2 hx (abs_nonneg _) (by positivity)
    obtain ⟨h2,h3⟩ := abs_le.mp (he.trans hd1)
    obtain ⟨h4,h5⟩ := abs_le.mp ht
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg (G.2/G.1),Int.fract_lt_one (G.2/G.1)]
  · apply le_of_mul_le_mul_left _ hμ0
    rw [← abs_of_pos hμ0,← abs_mul,mul_sub,abs_of_pos hμ0,mul_div_cancel₀ _ hμ0.ne']
    exact he.trans (hdr.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hμ.1 hr.le))

open Classical in
def hits (A : Set ℝ) (X : Fin n → ℝ) : ℝ := ∑ i, if X i ∈ A then (1:ℝ) else 0

def outside (R : ℝ) := {x : ℝ | R < |x|}

theorem share_bound (hm : 1 ≤ m) (hR : 1 ≤ R) (hr : 0 < r) (hd : 0 < d)
    (hd1 : d * (R+1) ≤ 1) (hdr : d * (R+1) ≤ r * (m/2))
    (hμ : m/2 ≤ 1/G.1 ∧ 1/G.1 ≤ 2*m) (hg : gridDist G H ≤ d)
    {X : Fin n → ℝ} {a b : ℝ} (hb : 0 ≤ b) (hn : 0 < n)
    (hX : hits (outside R) X ≤ a*n) (hY : ∀ z, hits (strip R r z) X ≤ b*n) :
    share G H X ≤ a + (4*R+7)*m*b := by
  classical
  let L := labels (2*m*R+2)
  let S (j : ℤ) := strip R r ((j + Int.fract (G.2/G.1)) / (1/G.1))
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have hc : (L.card:ℝ) ≤ (4*R+7)*m := by
    refine (card_labels (by positivity)).trans ?_
    linarith
  rw [share,div_le_iff₀ h0]
  calc _ ≤ hits (outside R) X + ∑ j ∈ L, hits (S j) X := by
        unfold hits
        rw [Finset.sum_comm (s := L),← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have hpos (j : ℤ) (_ : j ∈ L) : (0:ℝ) ≤ if X i ∈ S j then 1 else 0 := by
          split <;> norm_num
        have hz := Finset.sum_nonneg hpos
        split
        · exact add_nonneg (by split <;> norm_num) hz
        next hne =>
          by_cases hi : X i ∈ outside R
          · rw [ite_eq_left hi]
            exact le_add_of_nonneg_right hz
          · have hx := le_of_not_gt (show ¬R < |X i| from hi)
            obtain ⟨j,hj,hij⟩ := edge_of_change hm hR hr hd hd1 hdr hμ hg hx hne
            have hh := Finset.single_le_sum hpos hj
            rw [ite_eq_left (show X i ∈ S j from hij)] at hh
            rwa [ite_eq_right hi,zero_add]
    _ ≤ a*n + ∑ _j ∈ L, b*n := add_le_add hX (Finset.sum_le_sum fun _ _ => hY _)
    _ = a*n + L.card * (b*n) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ a*n + ((4*R+7)*m) * (b*n) := by gcongr
    _ = _ := by ring

end OracleCount.RegularSecond.Continuous
