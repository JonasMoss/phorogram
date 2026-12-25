module

public import TameBins.EdgeDenseSite
import Mathlib.Tactic

/-!
# Dense cells: the probability of the good event

`Blocks` is the event of the cell: `Long.Tame` for two stretches of `K^(1/8)` units at each end of
the shell, for all places in `J`. With the event `E` of two cuts (`cuts_event`) it fails with a
probability of at most `C exp (-c √H)` (`blocks_prob`), and the event for the data near the cell and
the one for all data differ by a small probability (`blocks_far`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge.Dense
open OracleCount (Batch poissonSample)
open OracleCount.CLT (countField countField_le countField_mono)
open Long (Tame MonoStretch mid bend)
open Zone (units unit few Numbers)

variable {f : ℝ → ℝ} {I J : Set ℝ} {n : ℕ} {T c d l r x h θ α β : ℝ} {w : Batch}

/-- The length of the stretches at the ends of the shell `[T,2T]`. -/
def len (f : ℝ → ℝ) (n : ℕ) (T : ℝ) : ℝ :=
  few n (f T) (f T / (5 * T)) T (2 * T) * unit n (f T) (f T / (5 * T))

/-- The number of units of the shell. -/
def size (f : ℝ → ℝ) (n : ℕ) (T : ℝ) : ℝ := units n (f T) (f T / (5 * T)) T (2 * T)

/-- The event for the two ends of the shell. -/
def Blocks (f : ℝ → ℝ) (n : ℕ) (J : Set ℝ) (θ T : ℝ) (w : Batch) : Prop :=
  Fine f n J θ T (len f n T) w ∧ Fine f n J θ (2 * T - 3 * len f n T) (len f n T) w

/-- The four stretches begin here. -/
def places (f : ℝ → ℝ) (n : ℕ) (T : ℝ) : Finset ℝ :=
  {T, T + 2 * len f n T, 2 * T - 3 * len f n T, 2 * T - 3 * len f n T + 2 * len f n T}

theorem stretch (hs : Slow f I) (hT : T ∈ off I) (hT2 : 2 * T ∈ I) (hJ : J.OrdConnected)
    (hJI : J ⊆ off I) (hsub : Icc T (2 * T) ⊆ J) (h1 : T ≤ α) (h2 : α < β) (h3 : β ≤ 2 * T) :
    MonoStretch f J α β (f T) (f T / (5 * T)) :=
  ⟨(shell_zone hs hT hT2).stretch h1 h2 h3, hJ, (Icc_subset_Icc h1 h3).trans hsub,
    .inr ((anti hs).mono hJI)⟩

/-- A shell with many units. -/
theorem numbers (hs : Slow f I) (hn : 0 < n) (hT : T ∈ off I) (hT2 : 2 * T ∈ I)
    (hK : 256 ≤ size f n T) : ∃ H, Numbers n (f T) (f T / (5 * T)) T (2 * T)
      (unit n (f T) (f T / (5 * T))) (size f n T) H ∧ H = few n (f T) (f T / (5 * T)) T (2 * T) ∧
      len f n T = H * unit n (f T) (f T / (5 * T)) ∧ 0 < len f n T ∧ 6 * len f n T ≤ T ∧
      ∀ x, units n (f T) (f T / (5 * T)) x (x + len f n T) = H := by
  have N := (shell_zone hs hT hT2).numbers hn hK
  have h0 := N.unit_pos
  have h2 := N.two
  refine ⟨_, N, rfl, rfl, ?_, ?_, fun x => ?_⟩
  · unfold len; positivity
  · have h3 := N.length
    have h4 := mul_le_mul_of_nonneg_right N.room h0.le
    unfold len; linarith
  · rw [units, add_sub_cancel_left, len]; field_simp

/-- The four stretches. -/
theorem four (hs : Slow f I) (hT : T ∈ off I) (hT2 : 2 * T ∈ I) (hJ : J.OrdConnected)
    (hJI : J ⊆ off I) (hsub : Icc T (2 * T) ⊆ J) (h0 : 0 < len f n T)
    (h1 : 6 * len f n T ≤ T) :
    ∀ x ∈ places f n T, MonoStretch f J x (x + len f n T) (f T) (f T / (5 * T)) := fun x hx => by
  simp only [places, Finset.mem_insert, Finset.mem_singleton] at hx
  refine stretch hs hT hT2 hJ hJI hsub ?_ (by linarith) ?_ <;>
    rcases hx with rfl | rfl | rfl | rfl <;> linarith

theorem blocks_iff : Blocks f n J θ T w ↔ ∀ x ∈ places f n T, Tame f n J x (x + len f n T) θ w := by
  have e (x h : ℝ) : x + 3 * h = x + 2 * h + h := by ring
  simp only [Blocks, Fine, places, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, e, and_assoc]

theorem blocks_measurable (hf : Density f) (hs : Slow f I) (hn : 0 < n) (hT : T ∈ off I)
    (hT2 : 2 * T ∈ I) (hK : 256 ≤ size f n T) (hJ : J.OrdConnected) (hJI : J ⊆ off I)
    (hsub : Icc T (2 * T) ⊆ J) : MeasurableSet[countField J] {w | Blocks f n J θ T w} := by
  obtain ⟨H, -, -, -, h0, h1, -⟩ := numbers hs hn hT hT2 hK
  have h4 := four hs hT hT2 hJ hJI hsub h0 h1
  let _ : MeasurableSpace Batch := countField J
  have e : {w | Blocks f n J θ T w} = ⋂ x ∈ places f n T,
      {w | Tame f n J x (x + len f n T) θ w} := by
    ext w; simp only [mem_iInter, mem_ofPred_eq]; exact blocks_iff
  rw [e]
  exact Finset.measurableSet_biInter _ fun x hx =>
    Tame.measurable hf hJ (h4 x hx).lt (h4 x hx).sub

/-- A union of four events. -/
theorem four_le {P : Measure Batch} [IsFiniteMeasure P] {A : Set Batch} {B : ℝ → Set Batch} {ε : ℝ}
    (hA : A ⊆ ⋃ x ∈ places f n T, B x) (h : ∀ x ∈ places f n T, P.real (B x) ≤ ε) (hε : 0 ≤ ε) :
    P.real A ≤ 4 * ε := by
  refine (measureReal_mono hA (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_))
  rw [nsmul_eq_mul]
  have : ((places f n T).card : ℝ) ≤ 4 := by exact_mod_cast Finset.card_le_four
  gcongr

/-- **The two cuts.** -/
theorem cuts_event : ∃ C c K₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ (f : ℝ → ℝ) (I : Set ℝ) (n : ℕ) (T : ℝ),
    Density f → Slow f I → 0 < n → T ∈ off I → 2 * T ∈ I → 256 ≤ size f n T → K₀ ≤ size f n T →
      ∃ E : Set Batch, MeasurableSet[countField (Ico T (2 * T))] E ∧
        (poissonSample (law f) n).real Eᶜ ≤
          C * Real.exp (-(c * √(few n (f T) (f T / (5 * T)) T (2 * T)))) ∧
        ∀ w ∈ E, (∃ τ, Rigid.LocalCut f n w T (2 * T) (T + len f n T) (T + 2 * len f n T) τ) ∧
          ∃ τ, Rigid.LocalCut f n w T (2 * T) (2 * T - 3 * len f n T + len f n T)
            (2 * T - 3 * len f n T + 2 * len f n T) τ := by
  obtain ⟨C, c, K₀, hC, hc, H⟩ := Zone.zoneCuts_poisson
  refine ⟨2 * C, c, K₀, by positivity, hc, fun f I n T hf hs hn hT hT2 hK hK₀ => ?_⟩
  have := hf.prob
  obtain ⟨H', -, hH, -, h0, h1, hu⟩ := numbers hs hn hT hT2 hK
  have one (x) (hx : T ≤ x) (hx2 : x + 3 * len f n T ≤ 2 * T) := H f _ _ T (2 * T) n hf hn
    (shell_zone hs hT hT2) hK₀ (x + len f n T) (x + 2 * len f n T) (by linarith) (by linarith)
    (by linarith)
  obtain ⟨B₁, a1, a2, a3⟩ := one T le_rfl (by linarith)
  obtain ⟨B₂, b1, b2, b3⟩ := one (2 * T - 3 * len f n T) (by linarith) (by linarith)
  have e (x : ℝ) : units n (f T) (f T / (5 * T)) (x + len f n T) (x + 2 * len f n T) = H' := by
    rw [show x + 2 * len f n T = x + len f n T + len f n T by ring]; exact hu _
  rw [e, hH] at a2 b2
  refine ⟨B₁ᶜ ∩ B₂ᶜ, ?_, ?_, fun w hw => ⟨a3 w hw.1, b3 w hw.2⟩⟩
  · let _ : MeasurableSpace Batch := countField (Ico T (2 * T))
    exact a1.compl.inter b1.compl
  · rw [compl_inter, compl_compl, compl_compl]
    refine (measureReal_union_le _ _).trans ?_
    linarith

/-- **The probability of the event.** -/
theorem blocks_prob : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (f : ℝ → ℝ) (I J : Set ℝ) (n : ℕ) (T θ : ℝ),
    Density f → Slow f I → 0 < n → T ∈ off I → 2 * T ∈ I → 256 ≤ size f n T → J.OrdConnected →
    J ⊆ off I → Icc T (2 * T) ⊆ J → 1 / 2 ≤ θ → θ ≤ 1 →
      (poissonSample (law f) n).real {w | ¬Blocks f n J θ T w} ≤
        C * Real.exp (-(c * √(few n (f T) (f T / (5 * T)) T (2 * T)))) := by
  obtain ⟨C, c, hC, hc, H⟩ := Long.tame
  refine ⟨4 * C, c / 4, by positivity, by positivity,
    fun f I J n T θ hf hs hn hT hT2 hK hJ hJI hsub hθ hθ1 => ?_⟩
  have := hf.prob
  obtain ⟨H', N, hH, -, h0, h1, hu⟩ := numbers hs hn hT hT2 hK
  have h4 := four hs hT hT2 hJ hJI hsub h0 h1
  have hφ := (shell_zone hs hT hT2).pos
  have hs0 := (shell_zone hs hT hT2).slope_pos
  have h2 := N.two
  rw [← hH, mul_assoc]
  refine four_le (f := f) (n := n) (T := T)
    (B := fun x => {w | ¬Tame f n J x (x + len f n T) θ w}) (fun w hw => ?_)
    (fun x hx => ?_) (by positivity)
  · simp only [mem_ofPred_eq, blocks_iff] at hw
    push Not at hw
    obtain ⟨x, hx, hw⟩ := hw
    exact mem_biUnion hx hw
  · refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
      (H f J _ _ _ _ θ hf (h4 x hx) (by linarith) hθ1 n).1).trans ?_
    rw [Zone.cube_eq hn hφ hs0, hu]
    have k1 : √H' ≤ H' ^ 3 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc H' = H' ^ 1 := (pow_one _).symm
        _ ≤ H' ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ = _ := by ring
    have k2 : (1 / 4 : ℝ) ≤ θ ^ 2 := by nlinarith
    gcongr
    calc c / 4 = c * (1 / 4) := by ring
      _ ≤ c * θ ^ 2 := by gcongr

/-- **Near and far data.** -/
theorem blocks_far : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ (f : ℝ → ℝ) (I : Set ℝ) (n : ℕ) (T c d l r : ℝ),
    Density f → Slow f I → 0 < n → T ∈ off I → 2 * T ∈ I → 256 ≤ size f n T → c ∈ I → d ∈ I →
    c ≤ T → 2 * T ≤ d → l ∈ I → r ∈ I → 2 * l ≤ c → 2 * d ≤ r →
      (poissonSample (law f) n).real {w | Blocks f n (Icc l r ∩ off I) (1 / 2) T w ∧
        ¬Blocks f n (off I) (3 / 4) T w} ≤
          C * (Real.exp (-(κ * (mass f n c - mass f n l))) +
            Real.exp (-(κ * (mass f n r - mass f n d)))) := by
  obtain ⟨C, c₀, hC, hc₀, H⟩ := Long.tame_far
  refine ⟨4 * C, c₀ / 80, by positivity, by positivity,
    fun f I n T c d l r hf hs hn hT hT2 hK hc hd hcT hTd hl hr hlc hdr => ?_⟩
  have := hf.prob
  have hT0 : 0 < T := hT.2
  obtain ⟨H', N, hH, -, h0, h1, hu⟩ := numbers hs hn hT hT2 hK
  have hoff : (off I).OrdConnected := hs.interval.inter ordConnected_Ioi
  have h4 := four hs hT hT2 hoff Subset.rfl (Icc_off hs hT hT2) h0 h1
  classical
  set Z : Finset ℝ := ({l, r} : Finset ℝ).filter (0 < ·) with hZ
  have hl0 := hs.nonneg l hl
  have hr0 : 0 < r := by linarith
  have hdo : d ∈ off I := ⟨hd, by simp only [mem_Ioi]; linarith⟩
  have zmem {z : ℝ} (hz : z ∈ Z) : z ∈ Icc l r ∩ off I ∧ (z = l ∨ z = r) := by
    simp only [hZ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl | rfl, hz⟩
    · exact ⟨⟨⟨le_rfl, by linarith⟩, hl, hz⟩, .inl rfl⟩
    · exact ⟨⟨⟨by linarith, le_rfl⟩, hr, hz⟩, .inr rfl⟩
  rw [mul_assoc]
  refine four_le (f := f) (n := n) (T := T)
    (B := fun x => {w | Tame f n (Icc l r ∩ off I) x (x + len f n T) (1 / 2) w ∧
      ¬Tame f n (off I) x (x + len f n T) (3 / 4) w}) (fun w hw => ?_)
    (fun x hx => ?_) (by positivity)
  · simp only [mem_ofPred_eq, blocks_iff] at hw
    obtain ⟨hw1, hw2⟩ := hw
    push Not at hw2
    obtain ⟨x, hx, hw2⟩ := hw2
    exact mem_biUnion hx ⟨hw1 x hx, hw2⟩
  · have hm := h4 x hx
    have hx' : T ≤ x ∧ x + len f n T ≤ 2 * T := by
      simp only [places, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> linarith
    obtain ⟨p1, p2⟩ := Long.mid_mem hm.lt
    have hp := hm.mem_mid
    set p := mid x (x + len f n T)
    have key := (H f (off I) (Icc l r ∩ off I) Z x (x + len f n T) _ _ (1 / 5) hf hm
      inter_subset_right (fun z hz => ⟨(zmem hz).1, ?_⟩) (fun t ht htJ => ?_) (by norm_num)
      (by norm_num) (fun z hz y hy hzy => far_ratio (z := z) hs hp hy ?_) n).1
    rotate_left
    · rcases (zmem hz).2 with rfl | rfl
      · left; linarith
      · right; linarith
    · have ht0 : 0 < t := ht.2
      by_cases k : t < l
      · exact ⟨l, by simp [hZ, ht0.trans k], .inl ⟨k.le, by linarith⟩⟩
      · have k2 : r < t := by
          by_contra! k2; exact htJ ⟨⟨not_lt.1 k, k2⟩, ht⟩
        exact ⟨r, by simp [hZ, hr0], .inr ⟨by linarith, k2.le⟩⟩
    · rcases (zmem hz).2 with rfl | rfl
      · rcases hzy with k | k
        · exact .inl ⟨k.1, by linarith⟩
        · linarith [k.1]
      · rcases hzy with k | k
        · linarith [k.2]
        · exact .inr ⟨by linarith, k.2⟩
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => by positivity] at key
    refine (ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun z _ => by positivity) key).trans ?_
    set g : ℝ → ℝ := fun z => C * Real.exp (-(c₀ * (1 / 5 * (n * bend f p z))))
    have g0 (z) : 0 ≤ g z := by positivity
    have e1 {u v : ℝ} (h : v / 16 ≤ u) : C * Real.exp (-(c₀ * (1 / 5 * u))) ≤
        C * Real.exp (-(c₀ / 80 * v)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC.le
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ c₀ / 5 by positivity)
      linarith
    have hR : g r ≤ C * Real.exp (-(c₀ / 80 * (mass f n r - mass f n d))) :=
      e1 (bend_right hf hs hdo hr hdr hp (by linarith))
    have hlr : l ≠ r := by intro h; linarith
    rw [hZ, Finset.sum_filter, Finset.sum_pair hlr, ite_eq_left hr0, mul_add]
    refine add_le_add ?_ hR
    split_ifs with k
    · exact e1 (bend_left hf hs ⟨hl, k⟩ hlc hp (by linarith))
    · positivity

end TameBins.Edge.Dense
