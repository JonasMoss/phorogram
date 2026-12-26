module

public import RegularSecond.Formula.Level

/-! # Polynomial bounds for the common term of the unit-interval noise

At a fixed fraction of the gain scale, the two tails of the window
average admit a polynomial bound by the Gaussian maximum inequality. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Formula
open Noise

variable {f f' : ℝ → ℝ} {n m : ℕ}

theorem opBound_neg {κ : Type*} [Fintype κ] {A : Matrix κ κ ℝ} {q : ℝ} (h : OpBound A q) :
    OpBound (-A) q := by simpa using Maxima.opBound_smul h (-1)

theorem gForm_neg {κ : Type*} [Fintype κ] (A : Matrix κ κ ℝ) (w : κ → ℝ) :
    gForm (-A) 0 w = -gForm A 0 w := by simpa using Maxima.gForm_smul (-1) A 0 w

theorem gVar_neg {κ : Type*} [Fintype κ] (A : Matrix κ κ ℝ) : gVar (-A) 0 = gVar A 0 := by
  simpa using Maxima.gVar_smul (-1) A 0


theorem absorb_rate {a b : ℝ} (hab : b < a) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ) ^ (-a) ≤ (n:ℝ) ^ (-b) / 3 := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (3 * C), eventually_gt_atTop 0] with n hn hn0
  change 3 * C ≤ (n:ℝ) ^ (a - b) at hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have h := mul_le_mul_of_nonneg_right hn (show 0 ≤ (n:ℝ) ^ (-a) by positivity)
  rw [← rpow_add hn', show a - b + -a = -b by ring] at h
  linarith

theorem combine_rates {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C : ℝ) :
    ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      C / n + (n:ℝ)^(-a) + (n:ℝ)^(-b) ≤ (n:ℝ)^(-c) := by
  let x := min 1 (min a b)
  have hx : 0 < x := by unfold x; positivity
  have h := half_lt_self hx
  have hm : x ≤ min a b := min_le_right _ _
  refine ⟨x/2,by positivity,?_⟩
  filter_upwards [absorb_rate (h.trans_le (show x ≤ 1 from min_le_left _ _)) C,
    absorb_rate (h.trans_le (hm.trans (min_le_left _ _))) 1,
    absorb_rate (h.trans_le (hm.trans (min_le_right _ _))) 1] with n h₁ h₂ h₃
  rw [rpow_neg_one,← div_eq_mul_inv] at h₁
  linarith

theorem best_rate (hf : UnitH1 f f') {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, bestCount f' n ^ (-x) ≤ (n:ℝ)^(-(x / 4)) := by
  have hA := energy_pos hf
  filter_upwards [scale_facts hf (6 / slopeEnergy f')] with n ⟨hn,hb1,hb,_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := bestCount_cube hA n
  set b := bestCount f' n
  have hb0 : 0 < b := by linarith
  rw [div_le_iff₀ hA] at hb
  have h2 : (n:ℝ) ≤ b ^ 4 := by
    rw [pow_succ, h1]; field_simp; nlinarith
  calc _ = (b ^ (4:ℝ)) ^ (-(x / 4)) := by rw [← rpow_mul hb0.le]; ring_nf
       _ ≤ _ := by
         apply rpow_le_rpow_of_nonpos hn' _ (by linarith)
         norm_cast

private theorem small_form (hf : UnitH1 f f') {q B ε : ℝ} (hq : 0 < q)
    (hB : 1 ≤ B) (hε : 0 < ε) : ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ (M : ℕ) (A : Matrix (Fin M) (Fin M) ℝ), A.IsSymm → OpBound A (q/n) →
      gVar A 0 ≤ B^2 * (vol f f' n/3) →
      (normalLaw (Fin M)).real {w | ε * unitScale f f' n < |gForm A 0 w|} ≤
        (n:ℝ)^(-α) := by
  have hB0 : 0 < B := by linarith
  let x := ε/(2*B)
  have hx : 0 < x := by unfold x; positivity
  let η := min 1 (3/4 * x^2)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨(η * (1/2)) / 4,by positivity,?_⟩
  filter_upwards [scale_facts hf 1, op_small hf (q := q) (show (0:ℝ) < (1/2) / 66 by norm_num),
    ((tendsto_rpow_atTop hη).comp (best_tendsto hf)).eventually_ge_atTop 2,
    best_rate hf (show 0 < η * (1/2) by positivity)] with n ⟨hn,hb1,_,hl,hγ,hV⟩ hop hN hp M A hA ho hv
  set b := bestCount f' n
  set V := vol f f' n
  have hb : 0 < b := by linarith
  change 2 ≤ b ^ η at hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL : q / n * gLevel (b ^ η) ≤ (1/2) / 66 * (B * √(V/3)) := by
    have h3 : b^η ≤ 3*b := by
      calc _ ≤ b^(1:ℝ) := rpow_le_rpow_of_exponent_le hb1.le (min_le_left _ _)
           _ ≤ _ := by rw [rpow_one]; linarith
    refine le_trans (b := q/n * gLevel (3*b)) ?_ (hop.trans ?_)
    · gcongr;exact sqrt_le_sqrt (by gcongr)
    · gcongr; exact le_mul_of_one_le_left (by positivity) hB
  have hmax := maxima_upper (ε := 1/2) ⟨by norm_num, by norm_num⟩
    (κ := Fin M) (ι := Bool) (fun i => if i then A else -A) (fun _ => 0)
    (N := b ^ η) (σ := B * √(V/3)) (q := q / n) (by linarith)
    (by simpa using hN) (by positivity)
    (by rintro (_|_) <;> simp [Matrix.IsSymm, Matrix.transpose_neg, show A.transpose = A from hA])
    (by rintro (_|_); exact opBound_neg ho; exact ho)
    hL (by
      have hh : gVar A 0 ≤ (1 + 1/2/66) * (B * √(V/3)) ^ 2 := by
        rw [mul_pow,sq_sqrt (by positivity)];linarith [show 0 ≤ B^2*(V/3) by positivity]
      rintro (_|_); simpa only [Bool.false_eq_true, ↓reduceIte, gVar_neg] using hh; exact hh)
    (z := 0) le_rfl
  have ht : B * √(V/3) * ((1 + 1/2) * gLevel (b ^ η) + 0) ≤ ε * unitScale f f' n := by
    have hlv : lev b (b^η) ≤ x := by
      refine lev_le (by linarith) hx.le ?_
      rw [log_rpow hb]
      linarith [mul_le_mul_of_nonneg_right (show η ≤ 3/4 * x^2 from min_le_right _ _)
        (show 0 ≤ log b by linarith)]
    rw [add_zero, mul_mul_mul_comm,lev_scale hn hb1 (by linarith)]
    calc _ ≤ B * (1 + 1/2) * (x * unitScale f f' n) := by gcongr
         _ ≤ B * 2 * (x * unitScale f f' n) := by gcongr;norm_num
         _ = _ := by unfold x; field_simp
  refine (measureReal_mono ?_).trans (hmax.trans ?_)
  · intro w hw
    rcases le_abs.mp (ht.trans hw.out.le) with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,by simpa only [Bool.false_eq_true,↓reduceIte,gForm_neg] using h⟩
  · rw [zero_mul,neg_zero,exp_zero,mul_one,← rpow_mul hb.le,mul_neg]
    exact hp

/-- On a relative window the subtracted average has polynomially small
tails at any fixed fraction of the gain scale. -/
theorem average_rate (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) {T : ℕ} (hT : 2 ≤ T) :
    ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      sampleLaw f n {X | ε * unitScale f f' n <
        |(∑ m ∈ win f' T n, noise f m X) / (win f' T n).card|} ≤ ENNReal.ofReal ((n:ℝ)^(-α)) := by
  obtain ⟨C,hC,M,htr⟩ := noise_transfer hf
  obtain ⟨q,hq,hop⟩ := lossA_op hf
  obtain ⟨D,hD,hvar⟩ := frame_var hf lossWeights_far 0
  obtain ⟨U,hU,hsize⟩ := near_size hf
  let B := max 1 √(3*D*U/(2*l2 f ^ 2))
  have hB : 1 ≤ B := le_max_left _ _
  have hl := l2_pos hf
  have hb : 3*D*U ≤ B^2 * (2*l2 f ^ 2) := by
    rw [← div_le_iff₀ (by positivity)]
    exact (sq_sqrt (by positivity)).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) (le_max_right _ _) _)
  obtain ⟨a,ha,hsmall⟩ := small_form hf hq hB (half_pos hε)
  obtain ⟨b,hb',hc⟩ := combine_rates ha ha C
  refine ⟨b,hb',?_⟩
  filter_upwards [htr, hsmall, hc, hsize, win_facts hf hT, log_le_scale hf 5 (half_pos hε),
    scale_facts hf 1] with n ⟨hM,_,hd,ht⟩ hs hc hsz ⟨hne,hI⟩ herr ⟨hn,hb1,_,_,_,_⟩
  let I := win f' T n
  let A := lossA f n (M n)
  let F := (I.card:ℝ)⁻¹ • ∑ m ∈ I, A m
  have hcard : 0 < (I.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hmenu {m} (hm : m ∈ I) := (hI m hm).2.2.1
  have hdiv {m} (hm : m ∈ I) := hd m (hmenu hm)
  have op {m} (hm : m ∈ I) := hop hn (hI m hm).2.2.2 hM (hdiv hm)
  have hF : F.IsSymm := by
    rw [Matrix.IsSymm,Matrix.transpose_smul,Matrix.transpose_sum]
    exact congrArg _ (Finset.sum_congr rfl fun m hm => (op hm).1)
  have hO : OpBound F (q/n) := by
    have h := Maxima.opBound_smul (opBound_sum (A := A) (I := I)
      (fun _ hm => (op hm).2)) ((I.card:ℝ)⁻¹)
    rwa [abs_of_pos (inv_pos.mpr hcard), ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul] at h
  have hV : gVar F 0 ≤ B^2 * (vol f f' n/3) := by
    have ht := gVar_avg (I := I) hne A (fun _ => 0)
      (V := D * (U * (bestCount f' n / n^2))) fun m hm => by
        have e := hvar hn (hI m hm).2.2.2 hM (hdiv hm)
        rw [frB_zero] at e
        exact e.trans (mul_le_mul_of_nonneg_left (hsz _ (hI _ hm).1) hD.le)
    simp only [Finset.sum_const_zero,smul_zero] at ht
    refine ht.trans ?_
    rw [vol,← l2_sq]
    linarith only [mul_le_mul_of_nonneg_right hb
      (show 0 ≤ bestCount f' n / (n:ℝ)^2 from div_nonneg (by linarith) (sq_nonneg _))]
  let E (e : ℝ) : Set (ℕ → ℝ) := {z | e * unitScale f f' n < |(∑ m ∈ I, z m) / I.card|}
  have meas (e : ℝ) : MeasurableSet (E e) := measurableSet_lt measurable_const (by fun_prop)
  have transfer := ht (E ε) (E (ε/2)) (meas _) (meas _) fun z z' hz h => by
    have h1 : |(∑ m ∈ I, z m) / I.card - (∑ m ∈ I, z' m) / I.card| ≤ log n ^ 5 / n := by
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard, div_le_iff₀ hcard, mul_comm]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun m hm =>
        hz m (hmenu hm)).trans_eq (nsmul_eq_mul _ _))
    simp only [E,mem_ofPred_eq] at h ⊢
    linarith [abs_sub_abs_le_abs_sub ((∑ m ∈ I, z m)/I.card) ((∑ m ∈ I, z' m)/I.card)]
  have ht' : (normalLaw (Fin (M n))).real {w | gNoise f n (M n) w ∈ E (ε/2)} ≤
      (n:ℝ)^(-a) := by
    refine (measureReal_mono fun w hw => ?_).trans (hs _ _ hF hO hV)
    have eq : gForm F 0 w = (∑ m ∈ I, gNoise f n (M n) w m)/I.card := by
      have h0 : (I.card:ℝ)⁻¹ • (∑ _m ∈ I, (0 : Fin (M n) → ℝ)) = 0 := by simp
      unfold F
      rw [← h0,Maxima.gForm_smul,gForm_sum,div_eq_inv_mul]
      congr 1
      exact Finset.sum_congr rfl fun m hm => by simp only [gNoise,hmenu hm,ite_true,A]
    rw [mem_ofPred_eq,eq];exact hw
  refine transfer.trans ?_
  rw [← ofReal_measureReal, ← ENNReal.ofReal_add (by positivity) measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith [show 0 ≤ (n:ℝ)^(-a) by positivity])

end OracleCount.RegularSecond.Formula
