module

public import GridCounts.ConePath

/-!
# A cheap path through the tip

For oracle/notes/ratio-one-general.md, §3, Lemma 1, the two central edges
cost about 1/48 together. Cross the two buffers in steps between 10⁻¹¹
and 10⁻¹⁰. A short remainder is absorbed by a central edge. The grid can
be uneven. The proof needs a nearby grid site in each buffer but does
not require the buffer endpoints themselves to be grid sites.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {F : ℝ → ℝ → ℝ} {t p q z w u : ℝ}

/-- A comparison path from p to q passing through t, with cost at most w. -/
def ViaTip (S : Set ℝ) (F : ℝ → ℝ → ℝ) (t p q w : ℝ) : Prop :=
  ∃ (x : ℕ → ℝ) (n : ℕ), x 0 = p ∧ x n = q ∧
    (∀ i ≤ n, x i ∈ S) ∧ (∀ i < n, x i < x (i+1)) ∧
    (∃ i ≤ n, x i = t) ∧ pathCost F x 0 n ≤ w

private theorem ViaTip.mono (h : ViaTip S F t p q w) (hu : w ≤ u) :
    ViaTip S F t p q u := by
  obtain ⟨x,n,hp,hq,hm,hi,ht,hw⟩ := h
  exact ⟨x,n,hp,hq,hm,hi,ht,hw.trans hu⟩

private theorem ViaTip.prepend (h : ViaTip S F t z q w) (hp : p ∈ S)
    (hz : p < z) (hc : F p z ≤ u) :
    ViaTip S F t p q (w+u) := by
  obtain ⟨x,n,rfl,hq,hm,hi,⟨i,hin,hit⟩,hw⟩ := h
  let y : ℕ → ℝ := fun k => if k = 0 then p else x (k-1)
  have hy (k : ℕ) : y (k+1) = x k := by simp [y]
  refine ⟨y,n+1,by simp [y],(hy n).trans hq,?_,?_,⟨i+1,by omega,(hy i).trans hit⟩,?_⟩
  · rintro (_|k) hk
    · simpa [y] using hp
    rw [hy]
    exact hm k (by omega)
  · rintro (_|k) hk
    · simpa [y] using hz
    rw [hy, hy]
    exact hi k (by omega)
  · simp only [pathCost, ← Finset.range_eq_Ico] at hw ⊢
    rw [Finset.sum_range_succ']
    simp only [hy, show y 0 = p by simp [y]]
    exact add_le_add hw hc

private theorem ViaTip.append (h : ViaTip S F t p z w) (hq : q ∈ S)
    (hz : z < q) (hc : F z q ≤ u) :
    ViaTip S F t p q (w+u) := by
  obtain ⟨x,n,hp,rfl,hm,hi,⟨i,hin,hit⟩,hw⟩ := h
  let y : ℕ → ℝ := fun k => if k ≤ n then x k else q
  have hy (k : ℕ) (hk : k ≤ n) : y k = x k := by simp [y, hk]
  have he : y (n+1) = q := by simp [y]
  refine ⟨y,n+1,(hy 0 (Nat.zero_le n)).trans hp,he,?_,?_,⟨i,by omega,(hy i hin).trans hit⟩,?_⟩
  · intro k hk
    by_cases hkn : k ≤ n
    · rw [hy k hkn]
      exact hm k hkn
    rw [show k = n+1 by omega,he]
    exact hq
  · intro k hk
    by_cases hkn : k < n
    · rw [hy k hkn.le, hy (k+1) hkn]
      exact hi k hkn
    rw [show k = n by omega, he, hy n le_rfl]
    exact hz
  · simp only [pathCost, ← Finset.range_eq_Ico] at hw ⊢
    rw [Finset.sum_range_succ, he, hy n le_rfl]
    refine add_le_add (le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hw) hc
    intro k hk
    have hkn := Finset.mem_range.mp hk
    rw [hy k hkn.le, hy (k+1) hkn]

private theorem ViaTip.two (hp : p ∈ S) (hq : q ∈ S) (ht : t ∈ S)
    (hl : p < t) (hr : t < q) (h : F p t + F t q ≤ w) :
    ViaTip S F t p q w := by
  have base : ViaTip S F t t t 0 :=
    ⟨fun _ => t, 0, rfl, rfl, fun _ _ => ht, by simp, ⟨0,le_rfl,rfl⟩, by simp [pathCost]⟩
  exact ((base.prepend hp hl le_rfl).append hq hr le_rfl).mono (by simpa using h)


/-- The normalized buffers, excluding the central unit interval except
for its endpoints. -/
def buffers : Set ℝ := Icc (-256) 0 ∪ Icc 1 257

/-- Only the upper bound on a single edge enters the comparator.
W is the noise path used in this cost bound. -/
structure ComparatorData (S : Set ℝ) (F : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (t price : ℝ) : Prop where
  tip : t ∈ S
  place : |t - 1/2| ≤ 1/10^11
  height : W t ∈ Icc (1/10^5) (101/10^7)
  dense : ∀ x ∈ buffers, ∃ z ∈ S, |z-x| ≤ 1/10^11
  flat : ∀ x ∈ S, x ∈ buffers → |W x| ≤ 1/10^18
  cheap : price ≤ 1/10^26
  edge : ∀ x ∈ S, ∀ y ∈ S, x < y →
    F x y ≤ (W y-W x)^2/(y-x) + (1+1/10^12)*(y-x)^3/12 + price

namespace ComparatorData

variable {W : ℝ → ℝ} {price : ℝ}

private theorem bound {a b l v : ℝ} (h : ComparatorData S F W t price)
    (hp : p ∈ S) (hq : q ∈ S) (hl : 0 < a) (hlo : a ≤ q-p)
    (hhi : q-p ≤ b) (hW : |W q-W p| ≤ l) (hv : l^2/a + (1+1/10^12)*b^3/12 + 1/10^26 ≤ v) :
    F p q ≤ v := by
  have hpq : p < q := by linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hW 2
  rw [sq_abs] at hs
  have hn : (W q-W p)^2/(q-p) ≤ l^2/a :=
    (div_le_div_of_nonneg_right hs (hl.le.trans hlo)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hl hlo)
  have hb := pow_le_pow_left₀ (hl.le.trans hlo) hhi 3
  linarith only [h.edge p hp q hq hpq, hn, hb, h.cheap, hv]

private theorem short (h : ComparatorData S F W t price)
    (hp : p ∈ S) (hq : q ∈ S) (hpb : p ∈ buffers) (hqb : q ∈ buffers)
    (hl : 1/10^11 ≤ q-p) (hu : q-p ≤ 1/10^10) :
    F p q ≤ 1/10^24 := by
  refine h.bound (l := 2/10^18) hp hq (by norm_num) hl hu ?_ (by norm_num)
  exact (abs_sub _ _).trans (by linarith [h.flat p hp hpb, h.flat q hq hqb])

private theorem central (h : ComparatorData S F W t price)
    (hp : p ∈ S) (hq : q ∈ S)
    (hpb : p ∈ Icc (-256) 0) (hqb : q ∈ Icc 1 257)
    (hl : -4/10^11 ≤ p) (hr : q ≤ 1+4/10^11) :
    ViaTip S F t p q (1/48 + 6/10^10) := by
  have ht := abs_le.mp h.place
  have h0 := hpb.2
  have h1 := hqb.1
  have hu := h.height
  have hwp := abs_le.mp (h.flat p hp (Or.inl hpb))
  have hwq := abs_le.mp (h.flat q hq (Or.inr hqb))
  have left : F p t ≤ 1/96 + 3/10^10 := by
    refine h.bound (a := 49/100) (b := 1/2+5/10^11) (l := 11/10^6)
      hp h.tip (by norm_num) (by linarith) (by linarith) ?_ (by norm_num)
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  have right : F t q ≤ 1/96 + 3/10^10 := by
    refine h.bound (a := 49/100) (b := 1/2+5/10^11) (l := 11/10^6)
      h.tip hq (by norm_num) (by linarith) (by linarith) ?_ (by norm_num)
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  exact ViaTip.two hp hq h.tip (by linarith) (by linarith) (by linarith)


/-- The integer budget bounds the total number of short buffer steps.
Each such step reduces the remaining distance by at least 10⁻¹¹. -/
private theorem construct (h : ComparatorData S F W t price) (n : ℕ)
    (hp : p ∈ S) (hq : q ∈ S)
    (hpb : p ∈ Icc (-256) 0) (hqb : q ∈ Icc 1 257)
    (hn : q-p-1 ≤ (n:ℝ)/10^11) :
    ViaTip S F t p q (1/48 + 6/10^10 + (n:ℝ)/10^24) := by
  induction n using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    have hpl := hpb.1
    have hpr := hpb.2
    have hql := hqb.1
    have hqr := hqb.2
    by_cases hp4 : -4/10^11 ≤ p
    · by_cases hq4 : q ≤ 1+4/10^11
      · exact (h.central hp hq hpb hqb hp4 hq4).mono (le_add_of_nonneg_right (by positivity))
      have hn0 : 0 < n := by
        by_contra! hzero
        rw [show n = 0 by omega, Nat.cast_zero] at hn
        linarith
      have hn' : ((n-1 : ℕ) : ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub hn0, Nat.cast_one]
      obtain ⟨z,hz,hd⟩ := h.dense (q-3/10^11) (Or.inr ⟨by linarith,by linarith⟩)
      obtain ⟨hd1,hd2⟩ := abs_le.mp hd
      have hzb : z ∈ Icc 1 257 := ⟨by linarith,by linarith⟩
      have hs := h.short hz hq (Or.inr hzb) (Or.inr hqb) (by linarith) (by linarith)
      have hpath := ih (n-1) (by omega) hp hz hpb hzb (by rw [hn']; linarith)
      exact (hpath.append hq (by linarith) hs).mono (by rw [hn']; linarith)
    · have hn0 : 0 < n := by
        by_contra! hzero
        rw [show n = 0 by omega, Nat.cast_zero] at hn
        linarith
      have hn' : ((n-1 : ℕ) : ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub hn0, Nat.cast_one]
      obtain ⟨z,hz,hd⟩ := h.dense (p+3/10^11) (Or.inl ⟨by linarith,by linarith⟩)
      obtain ⟨hd1,hd2⟩ := abs_le.mp hd
      have hzb : z ∈ Icc (-256) 0 := ⟨by linarith,by linarith⟩
      have hs := h.short hp hz (Or.inl hpb) (Or.inl hzb) (by linarith) (by linarith)
      have hpath := ih (n-1) (by omega) hz hq hzb hqb (by rw [hn']; linarith)
      exact (hpath.prepend hp (by linarith) hs).mono (by rw [hn']; linarith)

/-- The explicit comparator works for arbitrary grid endpoints in the two
buffers, even if either endpoint is extremely close to 0 or 1. -/
theorem via_tip (h : ComparatorData S F W t price)
    (hp : p ∈ S) (hq : q ∈ S)
    (hpb : p ∈ Icc (-256) 0) (hqb : q ∈ Icc 1 257) :
    ViaTip S F t p q (1/48 + 8/10^10) := by
  refine (h.construct (512 * 10^11) hp hq hpb hqb ?_).mono ?_
  · push_cast
    linarith [hpb.1,hqb.2]
  · norm_num

end ComparatorData

/-- The segment of any optimum between arbitrary buffer knots obeys the
same upper bound as the path passing through t. -/
theorem BestPath.comparator {x : ℕ → ℝ} {n i j : ℕ} {W : ℝ → ℝ} {price : ℝ}
    (hx : BestPath S F x n) (h : ComparatorData S F W t price)
    (hij : i ≤ j) (hjn : j ≤ n) (hi : x i ∈ Icc (-256) 0) (hj : x j ∈ Icc 1 257) :
    pathCost F x i j ≤ 1/48 + 8/10^10 := by
  obtain ⟨y,m,h0,h1,hm,hy,_,hc⟩ :=
    h.via_tip (hx.mem i (hij.trans hjn)) (hx.mem j hjn) hi hj
  exact (hx.segment hij hjn y m h0 h1 hm hy).trans hc

end OracleCount.GridCone
