module

public import Information.DuoNoise
public import Information.Model
import Mathlib.Tactic

@[expose] public section

/-! # A choice between two shifted grids in the Gaussian model

`gridA` is the cost of κ+1 equal bins and `gridC` that of the same grid shifted by half a bin,
with a half bin at each end. The mesh has 2(κ+1) half bins. Choosing the better of the
two after seeing the noise costs one bit and saves a constant times √(κ+1),
at the price of at most one bin. -/

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace OracleCount.Information
open SharpRisk GeneralPilot

def gridA (c : ℕ → ℕ → ℝ) (κ : ℕ) : ℝ := ∑ i ∈ range (κ+1), c (2*i) (2*i+2)
def gridC (c : ℕ → ℕ → ℝ) (κ : ℕ) : ℝ :=
  c 0 1 + (∑ i ∈ range κ, c (2*i+1) (2*i+3)) + c (2*κ+1) (2*κ+2)
def duo (c : ℕ → ℕ → ℝ) (κ : ℕ) : ℝ := min (gridA c κ) (gridC c κ)

theorem duo_le (c : ℕ → ℕ → ℝ) (κ : ℕ) : duo c κ ≤ gridA c κ := min_le_left _ _

theorem gridA_nonneg {c : ℕ → ℕ → ℝ} (h : ∀ i j, i < j → 0 ≤ c i j) (κ : ℕ) : 0 ≤ gridA c κ :=
  sum_nonneg fun _ _ => h _ _ (by omega)

theorem duo_nonneg {c : ℕ → ℕ → ℝ} (h : ∀ i j, i < j → 0 ≤ c i j) (κ : ℕ) : 0 ≤ duo c κ :=
  le_min (gridA_nonneg h κ) (add_nonneg (add_nonneg (h _ _ (by omega))
    (sum_nonneg fun _ _ => h _ _ (by omega))) (h _ _ (by omega)))

/-! ### The noise -/

def noiseA (κ : ℕ) (g : ℕ → ℝ) : ℝ := ∑ i ∈ range (κ+1), (g (2*i) + g (2*i+1))^2/2
def noiseC (κ : ℕ) (g : ℕ → ℝ) : ℝ :=
  g 0^2 + (∑ i ∈ range κ, (g (2*i+1) + g (2*i+2))^2/2) + g (2*κ+1)^2

theorem noise_sub (κ : ℕ) (g : ℕ → ℝ) :
    noiseA κ g - noiseC κ g = alt (2*κ+1) g - (g 0^2 + g (2*κ+1)^2)/2 := by
  induction κ with
  | zero => simp [noiseA, noiseC, alt]; ring
  | succ κ ih =>
    unfold noiseA noiseC at ih ⊢
    rw [sum_range_succ (n := κ+1),
      sum_range_succ (fun i => (g (2*i+1) + g (2*i+2))^2/2) κ]
    have h1 : (-1:ℝ)^(2*κ+1) = -1 := by rw [pow_succ, pow_mul]; simp
    have h2 : (-1:ℝ)^(2*κ+1+1) = 1 := by rw [pow_succ, h1]; simp
    rw [show 2*(κ+1)+1 = 2*κ+1+1+1 by ring, alt, alt, h1, h2,
      show 2*(κ+1) = 2*κ+1+1 by ring]
    linear_combination ih

theorem model_two (a b δ : ℝ) (g : ℕ → ℝ) (i : ℕ) :
    modelCost a b δ g i (i+2) = a^2*(2*δ)^3/12 + b*((g i + g (i+1))^2/2) := by
  rw [modelCost, sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)]
  simp; ring

theorem model_one (a b δ : ℝ) (g : ℕ → ℝ) (i : ℕ) :
    modelCost a b δ g i (i+1) = a^2*δ^3/12 + b*g i^2 := by
  rw [modelCost, sum_Ico_succ_top (by omega)]
  simp

theorem gridA_model (a b δ : ℝ) (g : ℕ → ℝ) (κ : ℕ) :
    gridA (modelCost a b δ g) κ = (κ+1)*(a^2*(2*δ)^3/12) + b*noiseA κ g := by
  simp only [gridA, model_two, sum_add_distrib, ← mul_sum, noiseA]
  simp

theorem gridC_model (a b : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (g : ℕ → ℝ) (κ : ℕ) :
    gridC (modelCost a b δ g) κ ≤ (κ+1)*(a^2*(2*δ)^3/12) + b*noiseC κ g := by
  have h (i : ℕ) : modelCost a b δ g (2*i+1) (2*i+3) =
      a^2*(2*δ)^3/12 + b*((g (2*i+1) + g (2*i+2))^2/2) := model_two a b δ g (2*i+1)
  have h0 := model_one a b δ g 0
  rw [zero_add] at h0
  simp only [gridC, h, h0, model_one, sum_add_distrib, ← mul_sum, noiseC, sum_const, card_range,
    nsmul_eq_mul]
  nlinarith [mul_nonneg (sq_nonneg a) (pow_nonneg hδ 3)]

theorem square_int (s : Finset ℕ) : Integrable (fun g : ℕ → ℝ => (∑ l ∈ s, g l)^2) gaussLaw :=
  gaussLaw_sum_sq_integrable s

theorem coord_sq (j : ℕ) : ∫ g, g j ^ 2 ∂gaussLaw = 1 := by rw [coord_moment, mom_two]

theorem pair_int (i : ℕ) : Integrable (fun g : ℕ → ℝ => (g i + g (i+1))^2/2) gaussLaw :=
  (((nice_coord i).add (nice_coord (i+1))).pow 2).int.div_const 2

theorem pair_mean (i : ℕ) : ∫ g : ℕ → ℝ, (g i + g (i+1))^2/2 ∂gaussLaw = 1 := by
  have h := gaussLaw_sum_sq {i, i+1}
  rw [card_pair (by omega)] at h
  simp only [sum_pair (show i ≠ i+1 by omega)] at h
  rw [integral_div, h]; norm_num

theorem noiseA_int (κ : ℕ) : Integrable (noiseA κ) gaussLaw :=
  integrable_finsetSum _ fun _ _ => pair_int _

theorem noiseA_mean (κ : ℕ) : ∫ g, noiseA κ g ∂gaussLaw = κ+1 := by
  unfold noiseA
  rw [integral_finsetSum _ fun _ _ => pair_int _]
  simp [pair_mean]

theorem noiseC_int (κ : ℕ) : Integrable (noiseC κ) gaussLaw :=
  (((nice_coord 0).pow 2).int.add
    (integrable_finsetSum _ fun i _ => pair_int (2*i+1))).add
    ((nice_coord _).pow 2).int

theorem noiseC_mean (κ : ℕ) : ∫ g, noiseC κ g ∂gaussLaw = κ+2 := by
  unfold noiseC
  have h0 := ((nice_coord 0).pow 2).int
  have h1 := integrable_finsetSum (μ := gaussLaw) (range κ)
    (f := fun i (g : ℕ → ℝ) => (g (2*i+1) + g (2*i+2))^2/2) fun i _ => pair_int (2*i+1)
  have hm (i : ℕ) : ∫ g : ℕ → ℝ, (g (2*i+1) + g (2*i+2))^2/2 ∂gaussLaw = 1 := pair_mean (2*i+1)
  rw [integral_add (h0.fun_add h1) ((nice_coord _).pow 2).int, integral_add h0 h1,
    integral_finsetSum _ fun i _ => pair_int (2*i+1)]
  simp only [coord_sq, hm, sum_const, card_range, nsmul_eq_mul]
  ring

/-- One bit saves order √κ of the noise of κ bins. -/
theorem noise_gain (κ : ℕ) : ∫ g, min (noiseA κ g) (noiseC κ g) ∂gaussLaw ≤
    κ + 2 - duoC * √((κ:ℝ)+1)/2 := by
  have h2 (j : ℕ) := ((nice_coord j).pow 2).int
  have hp (g : ℕ → ℝ) : min (noiseA κ g) (noiseC κ g) ≤
      (noiseA κ g + noiseC κ g + (g 0^2 + g (2*κ+1)^2)/2 - |alt (2*κ+1) g|)/2 := by
    have h := noise_sub κ g
    have h' : |alt (2*κ+1) g| ≤ |noiseA κ g - noiseC κ g| + (g 0^2 + g (2*κ+1)^2)/2 := by
      rw [h]
      have := abs_add_le (alt (2*κ+1) g - (g 0^2 + g (2*κ+1)^2)/2) ((g 0^2 + g (2*κ+1)^2)/2)
      rwa [sub_add_cancel, abs_of_nonneg (show 0 ≤ (g 0^2 + g (2*κ+1)^2)/2 by positivity)] at this
    rcases le_total (noiseA κ g) (noiseC κ g) with hh | hh
    · rw [min_eq_left hh]; rw [abs_of_nonpos (sub_nonpos.mpr hh)] at h'; linarith
    · rw [min_eq_right hh]; rw [abs_of_nonneg (sub_nonneg.mpr hh)] at h'; linarith
  have i1 := (noiseA_int κ).fun_add (noiseC_int κ)
  have i2 := ((h2 0).fun_add (h2 (2*κ+1))).div_const 2
  have i3 := (nice_alt (2*κ+1)).int.abs
  have h := integral_mono ((noiseA_int κ).inf (noiseC_int κ)) (((i1.add i2).sub i3).div_const 2) hp
  have e : ∫ g, (noiseA κ g + noiseC κ g + (g 0^2 + g (2*κ+1)^2)/2 - |alt (2*κ+1) g|)/2 ∂gaussLaw =
      (κ + 1 + (κ + 2) + (1+1)/2 - ∫ g, |alt (2*κ+1) g| ∂gaussLaw)/2 := by
    rw [integral_div, integral_sub (i1.fun_add i2) i3, integral_add i1 i2,
      integral_add (noiseA_int κ) (noiseC_int κ), integral_div, integral_add (h2 0) (h2 _),
      noiseA_mean, noiseC_mean, coord_sq, coord_sq]
  have h3 := alt_abs (2*κ+1)
  have h4 : √((κ:ℝ)+1) ≤ √((2*κ+1:ℕ):ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith [(Nat.cast_nonneg κ : (0:ℝ) ≤ κ)])
  have h5 := mul_le_mul_of_nonneg_left h4 duoC_pos.le
  refine h.trans ?_
  change ∫ g, (noiseA κ g + noiseC κ g + (g 0^2 + g (2*κ+1)^2)/2 - |alt (2*κ+1) g|)/2 ∂gaussLaw ≤ _
  rw [e]; linarith

/-! ### The risk of a block -/

/-- Mean cost of the better of the two grids with κ+1 bins on a block of length T. -/
def duoRisk (a b : ℝ) (T κ : ℕ) : ℝ :=
  ∫ g, duo (modelCost a b ((T:ℝ)/(2*(κ+1))) g) κ ∂gaussLaw

theorem duo_model_int (a b δ : ℝ) (κ : ℕ) :
    Integrable (fun g => duo (modelCost a b δ g) κ) gaussLaw := by
  have hi := modelCost_integrable a b δ
  exact (integrable_finsetSum _ fun _ _ => hi _ _).inf
    (((hi _ _).add (integrable_finsetSum _ fun _ _ => hi _ _)).add (hi _ _))

theorem duoRisk_nonneg (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (T κ : ℕ) : 0 ≤ duoRisk a b T κ :=
  integral_nonneg fun g => duo_nonneg (fun _ _ h => modelCost_nonneg hb (by positivity) g h) κ

theorem duoRisk_le (a b : ℝ) {T : ℕ} (hT : 0 < T) (κ : ℕ) :
    duoRisk a b T κ ≤ T*(a^2*((T:ℝ)/(κ+1))^2/12 + b*(κ+1)/T) := by
  have h := integral_mono (duo_model_int a b ((T:ℝ)/(2*(κ+1))) κ)
    ((integrable_const _).add ((noiseA_int κ).const_mul b))
    (fun g => (duo_le _ κ).trans_eq (gridA_model a b ((T:ℝ)/(2*(κ+1))) g κ))
  have e : ∫ g, ((κ+1)*(a^2*(2*((T:ℝ)/(2*(κ+1))))^3/12) + b*noiseA κ g) ∂gaussLaw =
      (κ+1)*(a^2*(2*((T:ℝ)/(2*(κ+1))))^3/12) + b*(κ+1) := by
    rw [integral_add (integrable_const _) ((noiseA_int κ).const_mul b),
      integral_const_mul b, noiseA_mean]
    simp
  refine h.trans ((le_of_eq e).trans (le_of_eq ?_))
  have : (T:ℝ) ≠ 0 := by positivity
  field_simp

theorem duoRisk_gain (a : ℝ) {b : ℝ} (hb : 0 ≤ b) {T : ℕ} (hT : 0 < T) (κ : ℕ) :
    duoRisk a b T κ ≤ T*(a^2*((T:ℝ)/(κ+1))^2/12 + b*(κ+1)/T) + b - b*duoC*√((κ:ℝ)+1)/2 := by
  let δ := (T:ℝ)/(2*(κ+1))
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hi : Integrable (fun g => b * min (noiseA κ g) (noiseC κ g)) gaussLaw :=
    ((noiseA_int κ).inf (noiseC_int κ)).const_mul b
  have h := integral_mono (duo_model_int a b δ κ)
    ((integrable_const ((κ+1)*(a^2*(2*δ)^3/12))).add hi) (fun g => by
      change duo _ κ ≤ (κ+1)*(a^2*(2*δ)^3/12) + b * min (noiseA κ g) (noiseC κ g)
      rw [duo, mul_min_of_nonneg _ _ hb, ← min_add_add_left]
      exact min_le_min (gridA_model a b δ g κ).le (gridC_model a b hδ g κ))
  have e : ∫ g, ((κ+1)*(a^2*(2*δ)^3/12) + b * min (noiseA κ g) (noiseC κ g)) ∂gaussLaw =
      (κ+1)*(a^2*(2*δ)^3/12) + b * ∫ g, min (noiseA κ g) (noiseC κ g) ∂gaussLaw := by
    rw [integral_add (integrable_const _) hi, integral_const_mul b]
    simp
  refine h.trans ((le_of_eq e).trans ((add_le_add_right
    (mul_le_mul_of_nonneg_left (noise_gain κ) hb) _).trans (le_of_eq ?_)))
  have : (T:ℝ) ≠ 0 := by positivity
  unfold δ
  field_simp
  ring

/-- The number of bins minimizes the mean cost and does not see the noise. -/
def duoModel (a b : ℝ) (T : ℕ) : ℝ :=
  if h : 0 < T then (range (T^2)).inf' (nonempty_range_iff.mpr (by positivity)) (duoRisk a b T)
  else 0

theorem duoModel_nonneg (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (T : ℕ) : 0 ≤ duoModel a b T := by
  unfold duoModel
  split
  · exact le_inf' _ _ fun κ _ => duoRisk_nonneg a hb T κ
  · exact le_rfl

theorem duoModel_le {a b : ℝ} {T κ : ℕ} (hT : 0 < T) (h : κ < T^2) :
    duoModel a b T ≤ duoRisk a b T κ := by
  rw [duoModel, dite_eq_left hT]; exact inf'_le _ (mem_range.mpr h)

/-- Rounding the number of bins costs at most one bin per block, and the limit
on that number costs order 1/T². -/
theorem duoModel_round (a : ℝ) {b : ℝ} (hb : 0 ≤ b) {T : ℕ} (hT : 0 < T) :
    duoModel a b T / T ≤ target a b + 2*b/T + a^2/(12*T^2) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have key {κ : ℕ} (hκ : κ < T^2) {u : ℝ}
      (h : a^2*((T:ℝ)/(κ+1))^2/12 + b*(κ+1)/T ≤ u) : duoModel a b T / T ≤ u := by
    rw [div_le_iff₀ hT', mul_comm]
    exact ((duoModel_le hT hκ).trans (duoRisk_le a b hT κ)).trans
      (mul_le_mul_of_nonneg_left h hT'.le)
  have hT2 : 0 < T^2 := by positivity
  have hlast : ((T^2-1:ℕ):ℝ)+1 = (T:ℝ)^2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hbT : 0 ≤ b/T := by positivity
  have hat : 0 ≤ a^2/(12*(T:ℝ)^2) := by positivity
  have e2 : 2*b/T = b/T + b/T := by ring
  rcases hb.eq_or_lt with rfl | hb'
  · refine key (κ := T^2-1) (by omega) ?_
    rw [hlast]
    apply le_of_eq
    simp [target]; field_simp
  by_cases ha : a = 0
  · subst ha
    refine key hT2 ?_
    simp [target]
    rw [e2]; linarith
  obtain ⟨t,ht,hopt⟩ := target_optimal_width ha hb'
  have hbt : b*((T:ℝ)/t)/T = b/t := by field_simp
  by_cases hbig : (T:ℝ)/t < T^2
  · have hj : (⌊(T:ℝ)/t⌋₊:ℝ) ≤ T/t := Nat.floor_le (by positivity)
    refine key (κ := ⌊(T:ℝ)/t⌋₊) (by exact_mod_cast hj.trans_lt hbig) ?_
    have hu : (T:ℝ)/(⌊(T:ℝ)/t⌋₊+1 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact ((div_lt_iff₀ ht).mp (Nat.lt_floor_add_one ((T:ℝ)/t))).le
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (sq_nonneg a)
    have h2 : b*((⌊(T:ℝ)/t⌋₊:ℝ)+1)/T ≤ b*((T:ℝ)/t+1)/T := by gcongr
    have h3 : b*((T:ℝ)/t+1)/T = b/t + b/T := by rw [← hbt]; ring
    rw [hopt, e2]; linarith
  · push Not at hbig
    refine key (κ := T^2-1) (by omega) ?_
    rw [hlast, hopt, e2]
    have h1 : a^2*((T:ℝ)/(T:ℝ)^2)^2/12 = a^2/(12*(T:ℝ)^2) := by field_simp
    have h2 : b*(T:ℝ)^2/T ≤ b*((T:ℝ)/t)/T := by gcongr
    rw [h1]
    have : 0 ≤ a^2/12*t^2 := by positivity
    linarith

/-- With slope and density bounded below and above the gain is of order √T per block. -/
theorem duoModel_gain {a b M : ℝ} (hM : 1 ≤ M) (ha : 1/M ≤ |a|) (ha' : |a| ≤ M)
    (hb : 1/M ≤ b) (hb' : b ≤ M) {T : ℕ} (hT : 2*M^3 < T) :
    duoModel a b T / T ≤ target a b + 2*b/T + a^2/(12*T^2) - duoC/(6*M^2)*(√T/T) := by
  have hM0 : 0 < M := by linarith
  have hT' : (0:ℝ) < T := lt_trans (by positivity) hT
  have hT0 : 0 < T := by exact_mod_cast hT'
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have ha0 : a ≠ 0 := by rintro rfl; rw [abs_zero] at ha; exact (not_lt.mpr ha) (by positivity)
  obtain ⟨t,ht,hopt⟩ := target_optimal_width ha0 hb0
  have ha2 : a^2 ≤ M^2 := by rw [← sq_abs]; gcongr
  have ha3 : (1/M)^2 ≤ a^2 := by rw [← sq_abs a]; gcongr
  have hle : target a b ≤ 2*M^2 := by
    refine (classical_min (a := a) hb0.le one_pos).trans ?_
    norm_num
    nlinarith
  have hb1 : b/t ≤ 2*M^2 := by
    rw [hopt] at hle; linarith [show 0 ≤ a^2/12*t^2 by positivity]
  have ha1 : a^2/12*t^2 ≤ 2*M^2 := by
    rw [hopt] at hle; linarith [show 0 ≤ b/t by positivity]
  have h1t : 1/t ≤ 2*M^3 := by
    have h : (1/M)/t ≤ 2*M^2 := (div_le_div_of_nonneg_right hb ht.le).trans hb1
    have := mul_le_mul_of_nonneg_left h hM0.le
    calc 1/t = M*((1/M)/t) := by field_simp
      _ ≤ _ := this
      _ = _ := by ring
  have ht2 : t^2 ≤ 24*M^4 := by
    have h : (1/M)^2/12*t^2 ≤ 2*M^2 := le_trans (by gcongr) ha1
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ 12*M^2 by positivity)
    calc t^2 = 12*M^2*((1/M)^2/12*t^2) := by field_simp
      _ ≤ _ := this
      _ = _ := by ring
  have ht3 : t ≤ (3*M)^2 := by
    refine (pow_le_pow_iff_left₀ ht.le (by positivity) two_ne_zero).mp (ht2.trans ?_)
    nlinarith [show 0 ≤ M^4 by positivity]
  let κ := ⌊(T:ℝ)/t⌋₊
  have hj : (κ:ℝ) ≤ T/t := Nat.floor_le (by positivity)
  have hj' : (T:ℝ)/t < κ+1 := Nat.lt_floor_add_one _
  have hκ : κ < T^2 := by
    have h : (T:ℝ)/t < T^2 := by
      rw [div_eq_mul_one_div, sq]; exact mul_lt_mul_of_pos_left (h1t.trans_lt hT) hT'
    exact_mod_cast hj.trans_lt h
  have hu : (T:ℝ)/(κ+1 : ℝ) ≤ t := by
    rw [div_le_iff₀ (by positivity), mul_comm]; exact ((div_lt_iff₀ ht).mp hj').le
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (sq_nonneg a)
  have h2 : b*((κ:ℝ)+1)/T ≤ b*((T:ℝ)/t+1)/T := by gcongr
  have h3 : b*((T:ℝ)/t+1)/T = b/t + b/T := by field_simp
  have hs : √T/(3*M) ≤ √((κ:ℝ)+1) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3*M), ← Real.sqrt_div' _ (by positivity)]
    exact Real.sqrt_le_sqrt ((div_le_div_of_nonneg_left hT'.le ht ht3).trans hj'.le)
  have h4 : duoC/(6*M^2)*√T ≤ b*duoC*√((κ:ℝ)+1)/2 := by
    have hd := duoC_pos
    calc duoC/(6*M^2)*√T = (1/M)*duoC*(√T/(3*M))/2 := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have h5 := (duoModel_le hT0 hκ).trans (duoRisk_gain a hb0.le hT0 κ)
  have h6 : duoModel a b T / T ≤
      a^2*((T:ℝ)/(κ+1))^2/12 + b*(κ+1)/T + b/T - duoC/(6*M^2)*(√T/T) := by
    rw [div_le_iff₀ hT']
    have e : (a^2*((T:ℝ)/(κ+1))^2/12 + b*(κ+1)/T + b/T - duoC/(6*M^2)*(√T/T))*T =
      T*(a^2*((T:ℝ)/(κ+1))^2/12 + b*(κ+1)/T) + b - duoC/(6*M^2)*√T := by field_simp
    rw [e]; linarith
  have e2 : 2*b/T = b/T + b/T := by ring
  have hat : 0 ≤ a^2/(12*(T:ℝ)^2) := by positivity
  rw [hopt, e2]; linarith

end OracleCount.Information
