module

public import Count.Region
public import Mathlib.Probability.Independence.Integration

/-! A weighted sum over all chains of grid points. Every continuation of a
chain multiplies by a functional of the next bin alone. If the weighted means
of the continuations sum to at most one, then the mean of the whole sum is at
most the number of first points. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

/-- Bins between grid points, in the coordinate of the distribution function. -/
def gridCell (G a b : ℕ) : Set ℝ := Ico (cdf ((a:ℝ)/G)) (cdf ((b:ℝ)/G))

theorem measurableSet_gridCell (G a b : ℕ) : MeasurableSet (gridCell G a b) := measurableSet_Ico

structure ChainStep where
  next : ℕ × ℕ → ℕ × ℕ → Finset (ℕ × ℕ)
  weight : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℝ≥0∞
  bin : ℕ × ℕ → ℕ × ℕ → Batch → ℝ≥0∞

def chainSum (c : ChainStep) (G : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ → Batch → ℝ≥0∞
  | 0, _, Q, _ => if Q.1 = G then 1 else 0
  | m+1, P, Q, w => if Q.1 = G then 1 else
      ∑ R ∈ c.next P Q, c.weight P Q R * (c.bin Q R w * chainSum c G m Q R w)

/-- The mean of each continuation is bounded. -/
structure ChainStep.Bounded (c : ChainStep) (G n : ℕ) (ω : ℕ × ℕ → ℕ × ℕ → ℝ≥0∞) : Prop where
  incr : ∀ P Q R, R ∈ c.next P Q → Q.1 < R.1 ∧ R.1 ≤ G
  meas : ∀ Q R, Measurable[regionField (gridCell G Q.1 R.1)] (c.bin Q R)
  mean : ∀ Q R, Q.1 < R.1 → R.1 ≤ G → ∫⁻ w, c.bin Q R w ∂poissonSample uniformTime n ≤ ω Q R
  sum : ∀ P Q, P.1 < Q.1 → Q.1 ≤ G → ∑ R ∈ c.next P Q, c.weight P Q R * ω Q R ≤ 1

variable {c : ChainStep} {G n : ℕ} {ω : ℕ × ℕ → ℕ × ℕ → ℝ≥0∞}

theorem cdf_grid_mono (G : ℕ) {a b : ℕ} (hab : a ≤ b) : cdf ((a:ℝ)/G) ≤ cdf ((b:ℝ)/G) := by
  have h1 : (a:ℝ)/G ≤ (b:ℝ)/G := div_le_div_of_nonneg_right (by exact_mod_cast hab) (Nat.cast_nonneg G)
  have h0 : 0 ≤ (a:ℝ)/G := by positivity
  unfold cdf
  nlinarith

theorem chainSum_measurable (h : c.Bounded G n ω) (m : ℕ) (P Q : ℕ × ℕ) :
    Measurable[regionField (Ici (cdf ((Q.1:ℝ)/G)))] (chainSum c G m P Q) := by
  induction m generalizing P Q with
  | zero => exact measurable_const
  | succ m ih =>
    change Measurable[regionField (Ici (cdf ((Q.1:ℝ)/G)))] fun w => if Q.1 = G then 1 else
      ∑ R ∈ c.next P Q, c.weight P Q R * (c.bin Q R w * chainSum c G m Q R w)
    split
    · exact measurable_const
    · refine Finset.measurable_fun_sum _ fun R hR => ?_
      have hlt := h.incr P Q R hR
      have h1 : Measurable[regionField (Ici (cdf ((Q.1:ℝ)/G)))] (c.bin Q R) :=
        (h.meas Q R).mono (region_mono measurableSet_Ico measurableSet_Ici Ico_subset_Ici_self) le_rfl
      have h2 : Measurable[regionField (Ici (cdf ((Q.1:ℝ)/G)))] (chainSum c G m Q R) :=
        (ih Q R).mono (region_mono measurableSet_Ici measurableSet_Ici
          (Ici_subset_Ici.mpr (cdf_grid_mono G hlt.1.le))) le_rfl
      exact measurable_const.mul (h1.mul h2)

theorem region_lintegral_mul (r : ℝ≥0) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hd : Disjoint A B) {f g : Batch → ℝ≥0∞} (hf : Measurable[regionField A] f)
    (hg : Measurable[regionField B] g) :
    ∫⁻ w, f w * g w ∂poissonSample uniformTime r =
      (∫⁻ w, f w ∂poissonSample uniformTime r) * ∫⁻ w, g w ∂poissonSample uniformTime r := by
  let R : Bool → Set ℝ := fun i => if i then A else B
  have hm (i : Bool) : MeasurableSet (R i) := by cases i <;> assumption
  have hd' : Pairwise (fun i j => Disjoint (R i) (R j)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hd.symm
    · exact hd
    · exact (hij rfl).elim
  have hi := (region_indep r hm hd').indep (show true ≠ false by decide)
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (region_le hA) (region_le hB) hi hf hg

theorem chainSum_mean (h : c.Bounded G n ω) (m : ℕ) (P Q : ℕ × ℕ) (hP : P.1 < Q.1) (hQ : Q.1 ≤ G) :
    ∫⁻ w, chainSum c G m P Q w ∂poissonSample uniformTime n ≤ 1 := by
  induction m generalizing P Q with
  | zero =>
    change ∫⁻ _, (if Q.1 = G then 1 else 0) ∂poissonSample uniformTime n ≤ 1
    split <;> simp
  | succ m ih =>
    change ∫⁻ w, (if Q.1 = G then 1 else
      ∑ R ∈ c.next P Q, c.weight P Q R * (c.bin Q R w * chainSum c G m Q R w)) ∂poissonSample uniformTime n ≤ 1
    split
    · simp
    have hb (R) : Measurable (c.bin Q R) := (h.meas Q R).mono (region_le measurableSet_Ico) le_rfl
    have hc (R) : Measurable (chainSum c G m Q R) :=
      (chainSum_measurable h m Q R).mono (region_le measurableSet_Ici) le_rfl
    rw [lintegral_finsetSum (f := fun R w => c.weight P Q R * (c.bin Q R w * chainSum c G m Q R w)) _ (fun R _ => measurable_const.mul ((hb R).mul (hc R)))]
    refine (Finset.sum_le_sum fun R hR => ?_).trans (h.sum P Q hP hQ)
    obtain ⟨h1,h2⟩ := h.incr P Q R hR
    rw [lintegral_const_mul (f := fun w => c.bin Q R w * chainSum c G m Q R w) _ ((hb R).mul (hc R)),
      region_lintegral_mul n measurableSet_Ico measurableSet_Ici ?_ (h.meas Q R)
        (chainSum_measurable h m Q R)]
    · refine mul_le_mul_right ?_ _
      calc _ ≤ ω Q R * 1 := mul_le_mul' (h.mean Q R h1 h2) (ih Q R h1 h2)
        _ = _ := mul_one _
    · exact disjoint_left.mpr fun x hx hx' => hx.2.not_ge hx'

/-- A single chain is dominated by the sum. -/
theorem chain_le_sum {p : ℕ → ℕ × ℕ} {m : ℕ} (hlast : (p m).1 = G) (hlt : ∀ i < m, (p i).1 < G)
    (hnext : ∀ i, i+2 ≤ m → p (i+2) ∈ c.next (p i) (p (i+1))) (w : Batch) :
    ∀ k i f : ℕ, i+1+k = m → k ≤ f →
      ∏ j ∈ Finset.range k, (c.weight (p (i+j)) (p (i+j+1)) (p (i+j+2)) *
        c.bin (p (i+j+1)) (p (i+j+2)) w) ≤ chainSum c G f (p i) (p (i+1)) w := by
  intro k
  induction k with
  | zero =>
    intro i f hi _
    have he : (p (i+1)).1 = G := by rw [← hlast,← hi]
    cases f <;> simp [chainSum,he]
  | succ k ih =>
    intro i f hi hf
    obtain ⟨f,rfl⟩ : ∃ f', f = f'+1 := ⟨f-1,by omega⟩
    have hne : (p (i+1)).1 ≠ G := (hlt _ (by omega)).ne
    rw [chainSum,ite_eq_right hne,Finset.prod_range_succ']
    refine le_trans ?_ (Finset.single_le_sum (f := fun R => c.weight (p i) (p (i+1)) R *
      (c.bin (p (i+1)) R w * chainSum c G f (p (i+1)) R w)) (fun _ _ => zero_le) (hnext i (by omega)))
    have h := ih (i+1) f (by omega) (by omega)
    simp only [Nat.add_zero]
    rw [mul_comm,mul_assoc]
    refine mul_le_mul_right (mul_le_mul_right (le_trans (le_of_eq ?_) h) _) _
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show i+(j+1) = i+1+j by ring]

/-- All chains starting at the origin. -/
def chainTotal (c : ChainStep) (G n : ℕ) (w : Batch) : ℝ≥0∞ :=
  ∑ Q ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter (fun Q => 0 < Q.1),
    c.bin (0,0) Q w * chainSum c G G (0,0) Q w

theorem chainTotal_measurable (h : c.Bounded G n ω) : Measurable (chainTotal c G n) :=
  Finset.measurable_fun_sum _ fun Q _ => ((h.meas _ Q).mono (region_le measurableSet_Ico) le_rfl).mul
    ((chainSum_measurable h G _ Q).mono (region_le measurableSet_Ici) le_rfl)

theorem chainTotal_mean (h : c.Bounded G n ω) (hω : ∀ Q, 0 < Q.1 → Q.1 ≤ G → ω (0,0) Q ≤ 1) :
    ∫⁻ w, chainTotal c G n w ∂poissonSample uniformTime n ≤ ((G+1)*(n+1) : ℕ) := by
  have hb (Q) : Measurable (c.bin (0,0) Q) := (h.meas _ Q).mono (region_le measurableSet_Ico) le_rfl
  have hc (Q) : Measurable (chainSum c G G (0,0) Q) :=
    (chainSum_measurable h G _ Q).mono (region_le measurableSet_Ici) le_rfl
  unfold chainTotal
  rw [lintegral_finsetSum (f := fun Q w => c.bin (0,0) Q w * chainSum c G G (0,0) Q w) _ (fun Q _ => (hb Q).mul (hc Q))]
  calc _ ≤ ∑ Q ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter (fun Q => 0 < Q.1), (1:ℝ≥0∞) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hQ
        have h3 : Q.1 ≤ G := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp h1).1)
        rw [region_lintegral_mul n measurableSet_Ico measurableSet_Ici ?_ (h.meas _ Q)
          (chainSum_measurable h G _ Q)]
        · calc _ ≤ (1:ℝ≥0∞) * 1 := mul_le_mul' ((h.mean _ Q h2 h3).trans (hω Q h2 h3))
                (chainSum_mean h G _ Q h2 h3)
            _ = 1 := mul_one _
        · exact disjoint_left.mpr fun x hx hx' => hx.2.not_ge hx'
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
      refine Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans ?_)
      rw [Finset.card_product,Finset.card_range,Finset.card_range]

theorem chain_le_total {p : ℕ → ℕ × ℕ} {m : ℕ} (hm : 0 < m) (hmG : m ≤ G) (h0 : p 0 = (0,0))
    (hlast : (p m).1 = G) (hlt : ∀ i < m, (p i).1 < (p (i+1)).1)
    (hn : (p 1).2 ≤ n)
    (hnext : ∀ i, i+2 ≤ m → p (i+2) ∈ c.next (p i) (p (i+1))) (w : Batch) :
    (∏ j ∈ Finset.range (m-1), c.weight (p j) (p (j+1)) (p (j+2))) *
      ∏ j ∈ Finset.range m, c.bin (p j) (p (j+1)) w ≤ chainTotal c G n w := by
  have hmono (k : ℕ) (i : ℕ) (hik : i+k+1 ≤ m) : (p i).1 < (p (i+k+1)).1 := by
    induction k with
    | zero => exact hlt i (by omega)
    | succ k ih => exact (ih (by omega)).trans (hlt (i+k+1) (by omega))
  have hG (i : ℕ) (hi : i < m) : (p i).1 < G := by
    have := hmono (m-i-1) i (by omega)
    rwa [show i+(m-i-1)+1 = m by omega,hlast] at this
  have h := chain_le_sum hlast hG hnext w (m-1) 0 G (by omega) (by omega)
  have h1 : (p 1).1 ≤ G := by
    rcases (show 1 = m ∨ 1 < m by omega) with h|h
    · rw [h,hlast]
    · exact (hG 1 h).le
  have hmem : p 1 ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter (fun Q => 0 < Q.1) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩,?_⟩
    exact (Nat.zero_le _).trans_lt (hlt 0 hm)
  refine le_trans ?_ (Finset.single_le_sum (f := fun Q => c.bin (0,0) Q w * chainSum c G G (0,0) Q w)
    (fun _ _ => zero_le) hmem)
  simp only [Nat.zero_add] at h
  rw [h0] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
  obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  rw [Finset.prod_range_succ',Finset.prod_mul_distrib,h0]
  simp only [Nat.add_sub_cancel]
  ring

end OracleCount
