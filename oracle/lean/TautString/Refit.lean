module

public import TautString.Exists
public import TautString.Penalty

/-! # The string and its histogram from the slopes between the observations

Let y be 0, the observations in order, 1. If s i is the slope of the string on [y i, y(i+1)), then
[y j, y k) is a bin iff s is constant from j to k-1 and changes at j and k (`Order.mem_iff`). So the
histogram is a finite sum over j and k with explicit conditions on s (`Order.hist_eq`). -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {n i j k : ℕ} {X : Fin n → ℝ} {ε x : ℝ} {y s : ℕ → ℝ} {B : Bins} {v : ℝ × ℝ → ℝ}

/-- The slope s is constant exactly on the cells j, …, k-1. -/
def Block (n : ℕ) (s : ℕ → ℝ) (j k : ℕ) : Prop :=
  (∀ i, j ≤ i → i < k → s i = s j) ∧ (j = 0 ∨ s (j-1) ≠ s j) ∧ (k = n+1 ∨ s k ≠ s j)

/-- The height of the histogram on [y j, y k). -/
def blockHeight (X : Fin n → ℝ) (y s : ℕ → ℝ) (j k : ℕ) : ℝ := by
  classical exact
  ((∑ a, if X a ∈ Icc (y j) (y k) ∧ ∀ j' k', j' < k' ∧ k' ≤ n+1 ∧ Block n s j' k' →
    X a ∈ Icc (y j') (y k') → s j' ≤ s j then (1:ℝ) else 0) / n) / (y k - y j)

/-- The histogram. -/
def blockSum (X : Fin n → ℝ) (y s : ℕ → ℝ) (x : ℝ) : ℝ := by
  classical exact
  ∑ j ∈ Finset.range (n+2), ∑ k ∈ Finset.range (n+2),
    if j < k ∧ Block n s j k then (Ico (y j) (y k)).indicator (fun _ => blockHeight X y s j k) x else 0

variable (hO : Order X y) (hs : IsString X ε B v) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
  (hε : 0 ≤ ε)
include hO hs hX hn hε

/-- The ends of a bin are terms of y. -/
theorem Order.ends {e : ℝ × ℝ} (he : e ∈ B) : ∃ j k, j < k ∧ k ≤ n+1 ∧ e = (y j, y k) := by
  obtain ⟨m, t, ht, hB, hB'⟩ := hs.taut hX hn hε
  have key (i) (hi : i ≤ m) : ∃ j ≤ n+1, t i = y j := by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact ⟨0, by omega, ht.zero.trans hO.zero.symm⟩
    rcases hi.eq_or_lt with rfl | h1
    · exact ⟨n+1, le_rfl, ht.one.trans hO.one.symm⟩
    obtain ⟨l, rfl⟩ : ∃ l, i = l+1 := ⟨i-1, by omega⟩
    obtain ⟨a, ha⟩ := hs.vertex (hB l (by omega)) (hB (l+1) h1) rfl
    obtain ⟨j, hj, h2⟩ := hO.obs a
    exact ⟨j+1, by omega, ha.symm.trans h2⟩
  obtain ⟨i, hi, rfl⟩ := hB' e he
  obtain ⟨j, hj, h1⟩ := key i hi.le
  obtain ⟨k, hk, h2⟩ := key (i+1) hi
  refine ⟨j, k, hO.mono.lt_iff_lt.mp ?_, hk, by rw [h1, h2]⟩
  rw [← h1, ← h2]; exact ht.lt i hi

variable (hsl : ∀ i ≤ n, stepFn B v (y i) = s i)
include hsl

omit hO hX hn hε in
theorem slope_of_bin (hi : i ≤ n) (he : (y j, y k) ∈ B) (hm : StrictMono y) (h1 : j ≤ i) (h2 : i < k) :
    s i = v (y j, y k) := by
  rw [← hsl i hi]; exact stepFn_eq hs.part v he ⟨hm.monotone h1, hm h2⟩

theorem Order.block_of_bin (hk : k ≤ n+1) (he : (y j, y k) ∈ B) : j < k ∧ Block n s j k := by
  have hm := hO.mono
  have hjk : j < k := hm.lt_iff_lt.mp (hs.part.proper _ he).2.1
  have h0 (i) (h1 : j ≤ i) (h2 : i < k) : s i = v (y j, y k) :=
    slope_of_bin hs hsl (by omega) he hm h1 h2
  have h01 (i) (hi : i ≤ n) : y i ∈ Ico (0:ℝ) 1 :=
    ⟨hO.zero ▸ hm.monotone (Nat.zero_le i), hO.one ▸ hm (by omega)⟩
  refine ⟨hjk, fun i h1 h2 => (h0 i h1 h2).trans (h0 j le_rfl hjk).symm, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos j with h | hj
    · exact .inl h
    right
    obtain ⟨e, he', hxe⟩ := hs.part.covers _ (h01 (j-1) (by omega))
    obtain ⟨a, b, hab, hb, rfl⟩ := hO.ends hs hX hn hε he'
    have h1 : a ≤ j-1 := hm.le_iff_le.mp hxe.1
    have h2 : j-1 < b := hm.lt_iff_lt.mp hxe.2
    have h3 : b = j := by
      rcases hs.part.sep _ he' _ he with h | h | h
      · have := hm.injective (Prod.ext_iff.mp h).1; omega
      · have := hm.le_iff_le.mp h; omega
      · have := hm.le_iff_le.mp h; omega
    subst h3
    rw [slope_of_bin hs hsl (by omega) he' hm h1 h2, h0 b le_rfl hjk]
    exact (hs.turn _ he' _ he rfl).elim (fun h => h.1.ne) fun h => h.1.ne'
  · rcases hk.eq_or_lt with h | hk
    · exact .inl h
    right
    obtain ⟨e, he', hxe⟩ := hs.part.covers _ (h01 k (by omega))
    obtain ⟨a, b, hab, hb, rfl⟩ := hO.ends hs hX hn hε he'
    have h1 : a ≤ k := hm.le_iff_le.mp hxe.1
    have h2 : k < b := hm.lt_iff_lt.mp hxe.2
    have h3 : a = k := by
      rcases hs.part.sep _ he' _ he with h | h | h
      · have := hm.injective (Prod.ext_iff.mp h).2; omega
      · have := hm.le_iff_le.mp h; omega
      · have := hm.le_iff_le.mp h; omega
    subst h3
    rw [slope_of_bin hs hsl (by omega) he' hm h1 h2, h0 j le_rfl hjk]
    exact (hs.turn _ he _ he' rfl).elim (fun h => h.1.ne') fun h => h.1.ne

/-- The bins are the blocks of s. -/
theorem Order.mem_iff (hjk : j < k) (hk : k ≤ n+1) : (y j, y k) ∈ B ↔ Block n s j k := by
  have hm := hO.mono
  refine ⟨fun he => (hO.block_of_bin hs hX hn hε hsl hk he).2, fun ⟨h1, h2, h3⟩ => ?_⟩
  obtain ⟨e, he, hxe⟩ := hs.part.covers (y j)
    ⟨hO.zero ▸ hm.monotone (Nat.zero_le j), hO.one ▸ hm (by omega)⟩
  obtain ⟨a, b, hab, hb, rfl⟩ := hO.ends hs hX hn hε he
  have h4 : a ≤ j := hm.le_iff_le.mp hxe.1
  have h5 : j < b := hm.lt_iff_lt.mp hxe.2
  obtain ⟨-, c1, c2, c3⟩ := hO.block_of_bin hs hX hn hε hsl hb he
  have ha : a = j := by
    by_contra hne
    refine (h2.resolve_left (by omega)) ?_
    rw [c1 (j-1) (by omega) (by omega), c1 j h4 h5]
  subst ha
  have hbk : b = k := by
    rcases lt_trichotomy b k with h | h | h
    · exact absurd (h1 b (by omega) h) (c3.resolve_left (by omega))
    · exact h
    · exact absurd (c1 k (by omega) h) (h3.resolve_left (by omega))
  rwa [hbk] at he

/-- **The taut string histogram in terms of the slopes between the observations.** -/
theorem Order.hist_eq (x : ℝ) : tautHist X B v x = blockSum X y s x := by
  classical
  have hm := hO.mono
  have hmem {j k : ℕ} := hO.mem_iff (j := j) (k := k) hs hX hn hε hsl
  have hslope {j k : ℕ} (hjk : j < k) (hk : k ≤ n+1) (he : (y j, y k) ∈ B) : v (y j, y k) = s j :=
    (slope_of_bin hs hsl (by omega) he hm le_rfl hjk).symm
  have hmass {j k : ℕ} (hjk : j < k) (hk : k ≤ n+1) (he : (y j, y k) ∈ B) :
      tallMass X B v (y j, y k) / (y k - y j) = blockHeight X y s j k := by
    unfold tallMass blockHeight
    congr 2
    refine Finset.sum_congr rfl fun a _ => if_congr (and_congr_right fun _ => ?_) rfl rfl
    constructor
    · rintro h j' k' ⟨h1, h2, h3⟩ ha
      have he' := (hmem h1 h2).mpr h3
      rw [← hslope h1 h2 he', ← hslope hjk hk he]
      exact h _ he' ha
    · rintro h e' he' ha
      obtain ⟨j', k', h1, h2, rfl⟩ := hO.ends hs hX hn hε he'
      rw [hslope h1 h2 he', hslope hjk hk he]
      exact h j' k' ⟨h1, h2, (hmem h1 h2).mp he'⟩ ha
  unfold tautHist stepFn blockSum
  rw [← Finset.sum_product', ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun p _ => (y p.1, y p.2)) (fun p hp => ?_) (fun p _ q _ h => ?_)
    (fun e he => ?_) fun p hp => ?_
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact (hmem hp.2.1 (by omega)).mpr hp.2.2
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    exact Prod.ext (hm.injective h1) (hm.injective h2)
  · obtain ⟨j, k, h1, h2, rfl⟩ := hO.ends hs hX hn hε he
    exact ⟨(j, k), by simpa using ⟨⟨by omega, by omega⟩, h1, (hmem h1 h2).mp he⟩, rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only
    rw [hmass hp.2.1 (by omega) ((hmem hp.2.1 (by omega)).mpr hp.2.2)]

end OracleCount.TautString
