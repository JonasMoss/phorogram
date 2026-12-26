module

public import GridPilot.Shift

/-! # Most sites are tame

e is the error of the slope pilot, up to a constant, and B is a fit. The site i is tame if e varies
little on a window of k cells and on every bin of B near i, relative to the length of the bin, and if
i is not an end of a bin of more than M cells. The bins of B are disjoint, so few sites are not tame.
This replaces a maximal inequality. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridPilot
open GeneralPilot SharpRisk GridGeneral
variable {e v : ℝ → ℝ} {G M k i : ℕ} {B : Bins}

/-- On the window of k cells on each side of i, e changes by at most 1/k cell lengths. -/
def Win (k G i : ℕ) (e : ℝ → ℝ) : Prop :=
  ∀ y ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, gp G (i-k) ≤ y → y ≤ gp G (i+k) →
    gp G (i-k) ≤ z → z ≤ gp G (i+k) → |e y - e z| ≤ 1/(k*G)

structure Tame (M k G i : ℕ) (e : ℝ → ℝ) (B : Bins) : Prop where
  small : ∀ y ∈ Icc (0:ℝ) 1, |e y| ≤ 1/k
  win : Win k G i e
  bins : ∀ a b, (gp G a, gp G b) ∈ B → a ≤ i+k → i ≤ b+k → ∀ y ∈ Icc (gp G a) (gp G b),
    ∀ z ∈ Icc (gp G a) (gp G b), |e y - e z| ≤ (gp G b - gp G a)/k
  ends : ∀ a b, (gp G a, gp G b) ∈ B → i = a ∨ i = b → b ≤ a + M

/-- v is increasing on [0,1] and controls the changes of e. -/
structure Controls (v e : ℝ → ℝ) : Prop where
  mono : MonotoneOn v (Icc 0 1)
  le : ∀ y ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, y ≤ z → |e y - e z| ≤ v z - v y

theorem Controls.osc (h : Controls v e) {a b y z : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) : |e y - e z| ≤ v b - v a := by
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨ha.trans hy.1, hy.2.trans hb⟩
  have hz' : z ∈ Icc (0:ℝ) 1 := ⟨ha.trans hz.1, hz.2.trans hb⟩
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha, hy.1.trans hy'.2⟩
  have hb' : b ∈ Icc (0:ℝ) 1 := ⟨hy'.1.trans hy.2, hb⟩
  have a1 := h.mono ha' hy' hy.1
  have a2 := h.mono ha' hz' hz.1
  have a3 := h.mono hy' hb' hy.2
  have a4 := h.mono hz' hb' hz.2
  rcases le_total y z with hyz | hyz
  · linarith [h.le y hy' z hz' hyz]
  · rw [abs_sub_comm]; linarith [h.le z hz' y hy' hyz]

/-! ### Windows -/

theorem window_sum {F : ℕ → ℝ} (hF : Monotone F) {V : ℝ} (hV : ∀ i, F i - F 0 ≤ V) (G k : ℕ) :
    ∑ i ∈ Finset.range G, (F (i+k) - F (i-k)) ≤ 2*k*V := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∑ i ∈ Finset.range G, (F (i+1+k) - F (i+k)) ≤ V := by
      rw [Finset.sum_range_sub (fun i => F (i+k))]
      linarith [hV (G+k), hF (Nat.zero_le (0+k))]
    have h2 : ∑ i ∈ Finset.range G, (F (i+1-(k+1)) - F (i-(k+1))) ≤ V := by
      rw [Finset.sum_range_sub (fun i => F (i-(k+1)))]
      linarith [hV (G-(k+1)), hF (Nat.zero_le (0-(k+1)))]
    have h3 : ∑ i ∈ Finset.range G, (F (i+(k+1)) - F (i-(k+1))) =
        ∑ i ∈ Finset.range G, (F (i+1+k) - F (i+k)) + ∑ i ∈ Finset.range G, (F (i+k) - F (i-k)) +
          ∑ i ∈ Finset.range G, (F (i+1-(k+1)) - F (i-(k+1))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show i+(k+1) = i+1+k by omega, show i+1-(k+1) = i-k by omega]; ring
    rw [h3]; rw [Nat.cast_succ]; linarith

/-- Markov's inequality for a finite sum. -/
theorem card_markov {ι : Type*} (s : Finset ι) (F : ι → ℝ) (hF : ∀ i ∈ s, 0 ≤ F i) {t : ℝ}
    (P : ι → Prop) [DecidablePred P] (h : ∀ i ∈ s, P i → t ≤ F i) :
    ((s.filter P).card:ℝ) * t ≤ ∑ i ∈ s, F i := by
  rw [← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ F t fun i hi => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => hF i hi)
  exact h i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2

/-- min(i,G)/G, so that windows may stick out on the right. -/
def cp (G i : ℕ) : ℝ := gp G (min i G)

theorem cp_mem (hG : 0 < G) (i : ℕ) : cp G i ∈ Icc (0:ℝ) 1 :=
  ⟨gp_nonneg _ _, (gp_le_one hG).2 (min_le_right _ _)⟩

theorem cp_mono (hG : 0 < G) : Monotone (cp G) := fun _ _ h =>
  (gp_le hG).2 (min_le_min_right _ h)

open scoped Classical in
theorem win_card (hG : 0 < G) (hk : 0 < k) (h : Controls v e) :
    ((Finset.range G).filter fun i => ¬ Win k G i e).card ≤
      2*(k:ℝ)^2*(v 1 - v 0)*G := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hF : Monotone fun i => v (cp G i) := fun _ _ hij =>
    h.mono (cp_mem hG _) (cp_mem hG _) (cp_mono hG hij)
  have h0 : cp G 0 = 0 := by simp [cp, gp]
  have h1 := window_sum hF (V := v 1 - v 0) (fun i => by
    rw [h0]
    linarith [h.mono (cp_mem hG i) (right_mem_Icc.2 zero_le_one) (cp_mem hG i).2]) G k
  have h2 := card_markov (Finset.range G) (fun i => v (cp G (i+k)) - v (cp G (i-k)))
    (fun i _ => sub_nonneg.2 (hF (by omega))) (t := 1/(k*G)) (fun i => ¬ Win k G i e) (fun i hi hne => ?_)
  · have h3 := h2.trans h1
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h3
    linarith
  · by_contra hlt
    refine hne fun y hy z hz a1 a2 a3 a4 => ?_
    have hi := Finset.mem_range.1 hi
    have b1 : cp G (i-k) = gp G (i-k) := by rw [cp, min_eq_left (by omega)]
    have b2 (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) (hy' : y ≤ gp G (i+k)) : y ≤ cp G (i+k) := by
      unfold cp
      rcases le_total (i+k) G with h' | h'
      · rwa [min_eq_left h']
      · rw [min_eq_right h', gp_self hG]; exact hy.2
    exact (h.osc (cp_mem hG _).1 (cp_mem hG _).2 ⟨b1.trans_le a1, b2 y hy a2⟩
      ⟨b1.trans_le a3, b2 z hz a4⟩).trans (not_le.1 hlt).le

/-! ### Bins -/

open scoped Classical in
theorem bins_card (hG : 0 < G) (hk : 0 < k) (hB : PartitionOn (OnGrid G) B) (h : Controls v e) :
    ((Finset.range G).filter fun i => ¬ ∀ a b, (gp G a, gp G b) ∈ B → a ≤ i+k → i ≤ b+k →
      ∀ y ∈ Icc (gp G a) (gp G b), ∀ z ∈ Icc (gp G a) (gp G b),
        |e y - e z| ≤ (gp G b - gp G a)/k).card ≤ 4*(k:ℝ)^2*(v 1 - v 0)*G := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let S := B.filter fun d => (d.2 - d.1)/k < v d.2 - v d.1
  let N (d : ℝ × ℝ) : Finset ℕ :=
    (Finset.range G).filter fun i => d.1 ≤ gp G (i+k) ∧ gp G i ≤ d.2 + k/G
  have h1 : ((Finset.range G).filter fun i => ¬ ∀ a b, (gp G a, gp G b) ∈ B → a ≤ i+k →
      i ≤ b+k → ∀ y ∈ Icc (gp G a) (gp G b), ∀ z ∈ Icc (gp G a) (gp G b),
        |e y - e z| ≤ (gp G b - gp G a)/k) ⊆ S.biUnion N := by
    intro i hi
    obtain ⟨hi, hne⟩ := Finset.mem_filter.1 hi
    simp only [not_forall, not_le] at hne
    obtain ⟨a, b, hb, a1, a2, y, hy, z, hz, hlt⟩ := hne
    refine Finset.mem_biUnion.2 ⟨_, Finset.mem_filter.2 ⟨hb, ?_⟩, Finset.mem_filter.2 ⟨hi,
      (gp_le hG).2 a1, ?_⟩⟩
    · exact hlt.trans_le (h.osc (hB.proper _ hb).1 (hB.proper _ hb).2.2 hy hz)
    · have := (gp_le hG).2 a2
      refine this.trans_eq ?_
      simp only [gp]; push_cast; ring
  have h2 (d) (hd : d ∈ B) : ((N d).card:ℝ) ≤ 4*k*((d.2-d.1)*G) := by
    obtain ⟨a, b, hab, hb, rfl⟩ := bin_index hG hB hd
    have : N (gp G a, gp G b) ⊆ Finset.Icc (a-k) (b+k) := by
      intro i hi
      obtain ⟨-, c1, c2⟩ := Finset.mem_filter.1 hi
      have c1 := (gp_le hG).1 c1
      have c2 : i ≤ b+k := (gp_le hG).1 (c2.trans_eq (by simp only [gp]; push_cast; ring))
      exact Finset.mem_Icc.2 ⟨by omega, c2⟩
    have h3 := Finset.card_le_card this
    rw [Nat.card_Icc] at h3
    have h4 : (N (gp G a, gp G b)).card ≤ 4*k*(b-a) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hab
      have h5 : a+m+1-a = m+1 := by omega
      rw [h5]
      have h6 : a+m+1+k+1-(a-k) ≤ m+2+2*k := by omega
      nlinarith [h3.trans h6]
    have h5 : (gp G b - gp G a)*G = ((b-a:ℕ):ℝ) := by
      rw [Nat.cast_sub hab.le]; unfold gp; field_simp
    dsimp only
    rw [h5]; exact_mod_cast h4
  have h3 : (((S.biUnion N).card:ℕ):ℝ) ≤ ∑ d ∈ S, 4*k*((d.2-d.1)*G) := by
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    exact Finset.sum_le_sum fun d hd => h2 d (Finset.mem_filter.1 hd).1
  have h4 : ∑ d ∈ S, 4*k*((d.2-d.1)*G) ≤ ∑ d ∈ S, 4*(k:ℝ)^2*G*(v d.2 - v d.1) := by
    refine Finset.sum_le_sum fun d hd => ?_
    have h5 := (Finset.mem_filter.1 hd).2
    rw [div_lt_iff₀ (by linarith)] at h5
    calc 4*k*((d.2-d.1)*G) = 4*k*G*(d.2-d.1) := by ring
      _ ≤ 4*k*G*((v d.2 - v d.1)*k) := by gcongr
      _ = _ := by ring
  have h5 : ∑ d ∈ S, 4*(k:ℝ)^2*G*(v d.2 - v d.1) ≤ 4*(k:ℝ)^2*G*(v 1 - v 0) := by
    rw [← sum_tele hG hB v, Finset.mul_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d hd _ => ?_
    have := hB.proper d hd
    have := h.mono ⟨this.1, this.2.1.le.trans this.2.2⟩ ⟨this.1.trans this.2.1.le, this.2.2⟩
      this.2.1.le
    exact mul_nonneg (by positivity) (sub_nonneg.2 this)
  refine (Nat.cast_le.2 (Finset.card_le_card h1)).trans (h3.trans (h4.trans (h5.trans_eq ?_)))
  ring

open scoped Classical in
theorem ends_card (hG : 0 < G) (hM : 0 < M) (hB : PartitionOn (OnGrid G) B) :
    (((Finset.range G).filter fun i => ¬ ∀ a b, (gp G a, gp G b) ∈ B → i = a ∨ i = b →
      b ≤ a + M).card:ℝ) ≤ 2*(G/M) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h1 : ((Finset.range G).filter fun i => ¬ ∀ a b, (gp G a, gp G b) ∈ B → i = a ∨ i = b →
      b ≤ a + M).image (gp G) ⊆ (longBins G M B).image Prod.fst ∪ (longBins G M B).image Prod.snd := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨-, hne⟩ := Finset.mem_filter.1 hi
    simp only [not_forall, not_le] at hne
    obtain ⟨a, b, hb, hor, hlt⟩ := hne
    have h2 := mem_long hG hb hlt
    rcases hor with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, h2, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h2, rfl⟩)
  have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
    (add_le_add Finset.card_image_le Finset.card_image_le))
  rw [Finset.card_image_of_injective _ fun i j h => (gp_inj hG).1 h] at h2
  have h3 : ((longBins G M B).card:ℝ) ≤ G/M := by
    rw [le_div_iff₀ hM', mul_comm]; exact long_card hG hB
  refine (Nat.cast_le.2 h2).trans ?_
  push_cast; linarith

open scoped Classical in
/-- **At most 2G/M + 6k²VG sites are not tame.** -/
theorem tame_card (hG : 0 < G) (hM : 0 < M) (hk : 0 < k) (hB : PartitionOn (OnGrid G) B)
    (h : Controls v e) (hs : ∀ y ∈ Icc (0:ℝ) 1, |e y| ≤ 1/k) :
    (((Finset.range G).filter fun i => ¬ Tame M k G i e B).card:ℝ) ≤
      2*(G/M) + 6*(k:ℝ)^2*(v 1 - v 0)*G := by
  have h1 : ((Finset.range G).filter fun i => ¬ Tame M k G i e B) ⊆
      ((Finset.range G).filter fun i => ¬ Win k G i e) ∪
      ((Finset.range G).filter fun i => ¬ ∀ a b, (gp G a, gp G b) ∈ B → a ≤ i+k → i ≤ b+k →
        ∀ y ∈ Icc (gp G a) (gp G b), ∀ z ∈ Icc (gp G a) (gp G b),
          |e y - e z| ≤ (gp G b - gp G a)/k) ∪
      ((Finset.range G).filter fun i => ¬ ∀ a b, (gp G a, gp G b) ∈ B → i = a ∨ i = b →
        b ≤ a + M) := by
    intro i hi
    obtain ⟨hi, hne⟩ := Finset.mem_filter.1 hi
    by_contra hc
    simp only [Finset.mem_union, Finset.mem_filter, hi, true_and, not_or] at hc
    exact hne ⟨hs, not_not.1 hc.1.1, not_not.1 hc.1.2, not_not.1 hc.2⟩
  have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_union_le _ _) le_rfl))
  have h3 : (((Finset.range G).filter fun i => ¬ Tame M k G i e B).card:ℝ) ≤ _ := Nat.cast_le.2 h2
  push_cast at h3
  linarith [win_card hG hk h, bins_card hG hk hB h, ends_card hG hM hB]

end OracleCount.GridPilot
