module
public import NearZero.Event
import Mathlib.Tactic

/-! One sample size: two fits near the best score that differ only before a cut near t. -/
noncomputable section
@[expose] public section
namespace OracleCount.NearZero
open Set MeasureTheory Penalised Real
open Penalised.Extreme.Fast (criterion powerLoss powerDev mixHeight)
open Penalised.Extreme.Fast.Bias (phi psi phi_cont)
open Penalised.Extreme.Fast.ShapeReplace
open scoped Classical

variable {n k : ℕ} {X : Fin n → ℝ} {D E : Bins} {w t p σ η ε : ℝ}

/-- The Kullback–Leibler loss of a coded fit with heights mixed with the uniform density is integrable. -/
theorem kl_integrable (hw : 0 < w) (hw1 : w ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) {fit : (Fin n → ℝ) → Bins}
    (hc : Coded fit) (hv : ∀ X, Valid w (fit X)) :
    Integrable (fun X => powerLoss 0 ε (ext ramp) X (fit X)) (iidLaw (densLaw ramp) n) := by
  have hf := ramp_h1
  have := hf.prob
  have hcont : ContinuousOn (fun z : ℝ × ℝ => powerDev 0 z.1 z.2) (Icc 0 2 ×ˢ Icc ε (1/w+1)) := by
    have h1 := phi_cont (a := 0) le_rfl
    have h2 : ContinuousOn (fun z : ℝ × ℝ => log z.2) (Icc 0 2 ×ˢ Icc ε (1/w+1)) :=
      continuousOn_snd.log fun z hz => (hε.trans_le hz.2.1).ne'
    have e : (fun z : ℝ × ℝ => powerDev 0 z.1 z.2) =
        fun z => phi 0 z.1-phi 0 z.2-2*(log z.2+1)*(z.1-z.2) := by
      ext z; simp only [powerDev,Extreme.Fast.Bias.residual,psi,ite_true]
    rw [e]
    exact ((h1.comp continuous_fst).continuousOn.sub (h1.comp continuous_snd).continuousOn).sub
      ((continuousOn_const.mul (h2.add continuousOn_const)).mul
        (continuous_fst.sub continuous_snd).continuousOn)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine Integrable.of_bound (Extreme.Fast.coded_power_measurable hc 0 ε (ext ramp)).aestronglyMeasurable C
    (ae_of_all _ fun X => ?_)
  have hD := hv X
  have eq : (∑ e ∈ fit X, ∫ _t in e.1..e.2, C) = C := by
    simpa using sum_integral_eq hD.1 (intervalIntegrable_const (c := C))
  unfold powerLoss
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun e he => ?_) eq.le)
  have h0 := hD.1.proper e he
  rw [intervalIntegral.integral_const,smul_eq_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun x hx => ?_).trans_eq
    (by rw [abs_of_pos (sub_pos.mpr h0.2.1),mul_comm])
  rw [uIoc_of_le h0.2.1.le] at hx
  have h1 := height_nn X h0.2.1.le
  have h2 : sampleHeight X e.1 e.2 ≤ 1/w := div_le_div₀ zero_le_one (mass_bounds X _ _).2 hw (hD.2 e he)
  have h3 : ext ramp x ∈ Icc (0:ℝ) 2 := by
    rw [ext_eq ⟨h0.1.trans hx.1.le,hx.2.trans h0.2.2⟩]
    constructor <;> simp only [ramp] <;> linarith [h0.1,hx.1,hx.2,h0.2.2]
  refine hC (ext ramp x,mixHeight ε (sampleHeight X e.1 e.2)) ⟨h3,?_,?_⟩
  · exact le_add_of_nonneg_left (mul_nonneg (by linarith) h1)
  · unfold mixHeight
    nlinarith

/-- **Two fits with the same bins to the right of a cut near t.** Both are within 3/4 of the best
score at the price p, for every sample, and their mean Kullback–Leibler losses differ by t²/48. -/
theorem price_row (hn : 0 < n) (hw : 0 < w) (hwt : w ≤ t/1000) (ht : 4*t ≤ 1) (hp : 0 ≤ p)
    (hσ : 0 < σ) (hη : 0 < η) (hnt : 1/(n:ℝ) ≤ t/1000)
    (hs : n*(6/w*σ)+p*(4*(√(3*σ)/w)+2*t+η/t) ≤ 1/2)
    (hP : (216*(t^3*w)+36*(t^2/n))/σ+(1/n)/η^2+4*((2*t)^2/n/(t^2/1000)^2) ≤ 1/2) :
    ∃ F G : (Fin n → ℝ) → Bins, Coded F ∧ Coded G ∧
      (∀ X, NearMax w (3/4) (criterion 1 p X) (F X)) ∧ (∀ X, NearMax w (3/4) (criterion 1 p X) (G X)) ∧
      t^2/48 ≤ (∫ X, powerLoss 0 (1/n) (ext ramp) X (F X) ∂iidLaw (densLaw ramp) n) -
        ∫ X, powerLoss 0 (1/n) (ext ramp) X (G X) ∂iidLaw (densLaw ramp) n := by
  have : NeZero n := ⟨hn.ne'⟩
  have hf := ramp_h1
  have := hf.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 < t := by linarith
  have hwt' : w ≤ t := by linarith
  have ht1 : t ∈ Ico (0:ℝ) 1 := ⟨ht0.le,by linarith⟩
  let k := ⌈2*t/w⌉₊
  have hk1 : 2*t ≤ k*w := (div_le_iff₀ hw).mp (Nat.le_ceil _)
  have hk2 : (k:ℝ)*w ≤ 3*t := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 2*t/w by positivity)).le
    have h2 := mul_le_mul_of_nonneg_right h1 hw.le
    have h3 : (2*t/w+1)*w = 2*t+w := by field_simp
    linarith
  have hsmall := (bad_small (n := n) (k := k) (η := η) hw hwt' ht hσ hη hk2).trans hP
  let B := Bad n k w t σ η
  have hB : MeasurableSet B := bad_meas
  let one := fun D : Bins => swap (splitAt D t w) (cutAt D t w) {(0,cutAt D t w)}
  let two := fun D : Bins => swap (splitAt D t w) (cutAt D t w) (halves (cutAt D t w))
  have base1 (D) (hD : Valid w D) (X) (hX : X ∉ B) :
      (Valid w (one D) ∧ criterion 1 p X D-1/2 ≤ criterion 1 p X (one D)) ∧
      (Valid w (two D) ∧ criterion 1 p X D-1/2 ≤ criterion 1 p X (two D)) ∧
      t^2/24 ≤ powerLoss 0 (1/n) (ext ramp) X (one D)-powerLoss 0 (1/n) (ext ramp) X (two D) := by
    obtain ⟨g1,g2,g3⟩ := good hw hwt' ht hX
    have hv := split_valid hD hw ht1
    obtain ⟨hk,hc,hc1⟩ := split_knot hD hw ht1
    obtain ⟨c1,c2⟩ := abs_le.mp hc
    have hQ : √(3*squares X w k)/w ≤ √(3*σ)/w := by gcongr
    have hQ0 : 0 ≤ √(3*σ)/w := by positivity
    have hh (l s : ℝ) (hl : 0 ≤ l) (hls : w ≤ s-l) (hs : s ≤ 2*t) : sampleHeight X l s ≤ √(3*σ)/w :=
      (height_sq hw hl hls (hs.trans hk1)).trans hQ
    have hcut := split_score (X := X) (q := √(3*σ)/w) (ρ := √(3*σ)/w+2*t+η/t) hD hw ht1 hp hQ0
      (by positivity) (fun l s hl hls hs => hh l s hl hls (by linarith))
      fun a b ha hb hat hbt => cut_cost hw hwt' hη.le hk1 g1 g2 ha hb hat hbt
    have hsq : (n:ℝ)*(6/w*squares X w k) ≤ n*(6/w*σ) := by gcongr
    set a := cutAt D t w
    have f1 : Feasible w 0 a {(0,a)} := Feasible.singleton hw (by linarith)
    have f2 : Feasible w 0 a (halves a) := halves_feasible hw (by linarith)
    have hs1 := swap_score (X := X) hw hv (by linarith) hc1 hk f1 hp (k := k) (by linarith)
    have hs2 := swap_score (X := X) hw hv (by linarith) hc1 hk f2 hp (k := k) (by linarith)
    rw [Finset.sum_singleton] at hs1
    rw [halves_sum (by linarith)] at hs2
    have p1 := mul_le_mul_of_nonneg_left (hh 0 a le_rfl (by linarith) (by linarith)) hp
    have p2 := mul_le_mul_of_nonneg_left (hh 0 (a/2) le_rfl (by linarith) (by linarith)) hp
    have p3 := mul_le_mul_of_nonneg_left (hh (a/2) a (by linarith) (by linarith) (by linarith)) hp
    have p4 : 0 ≤ p*(√(3*σ)/w) := by positivity
    refine ⟨⟨swap_valid hv hc1 (by linarith) hk f1,?_⟩,⟨swap_valid hv hc1 (by linarith) hk f2,?_⟩,?_⟩
    · change _ ≤ criterion 1 p X (swap (splitAt D t w) a {(0,a)})
      dsimp only at hs1
      linarith
    · change _ ≤ criterion 1 p X (swap (splitAt D t w) a (halves a))
      dsimp only at hs2
      linarith
    · change _ ≤ powerLoss 0 (1/n) (ext ramp) X (swap (splitAt D t w) a {(0,a)}) -
        powerLoss 0 (1/n) (ext ramp) X (swap (splitAt D t w) a (halves a))
      rw [swap_loss hv hc1 hk f1.1 f2.1]
      exact close_gain ht0 hw hwt hc hc1 (by positivity) hnt (by linarith)
        (g3 _ (by simp)) (g3 _ (by simp)) (g3 _ (by simp)) (g3 _ (by simp))
  obtain ⟨base,hc,hb⟩ := Extreme.Fast.exists_power_fit (α := 1) n zero_le_one hw (by linarith) hp
    (show (0:ℝ) < 1/4 by norm_num)
  let A := Bᶜ
  let fit := fun (M : Bins → Bins) (X : Fin n → ℝ) => if X ∈ A then M (base X) else base X
  have hcode (M) : Coded (fit M) := by
    convert coded_select hc (fun X _ => X ∈ A) (fun _ => hB.compl) M
  have hmax (M : Bins → Bins) (hM : ∀ D, Valid w D → ∀ X, X ∉ B →
      Valid w (M D) ∧ criterion 1 p X D-1/2 ≤ criterion 1 p X (M D)) (X) :
      NearMax w (3/4) (criterion 1 p X) (fit M X) := by
    unfold fit
    split_ifs with h
    · obtain ⟨h1,h2⟩ := hM _ (hb X).valid X h
      convert criterion_near (hb X) h1 h2 using 1
      norm_num
    · exact ⟨(hb X).valid,fun C hC => ((hb X).bound C hC).trans (by linarith)⟩
  have m1 := hmax one fun D hD X hX => (base1 D hD X hX).1
  have m2 := hmax two fun D hD X hX => (base1 D hD X hX).2.1
  refine ⟨fit one,fit two,hcode _,hcode _,m1,m2,?_⟩
  have hε : 0 < 1/(n:ℝ) := by positivity
  have i1 := kl_integrable hw (by linarith) hε (by linarith) (hcode one) fun X => (m1 X).valid
  have i2 := kl_integrable hw (by linarith) hε (by linarith) (hcode two) fun X => (m2 X).valid
  rw [← integral_sub i1 i2]
  have h1 := integral_mono (μ := iidLaw (densLaw ramp) n)
    ((integrable_const (t^2/24)).indicator hB.compl) (i1.sub i2) fun X => by
      by_cases hX : X ∈ B
      · rw [indicator_of_notMem (by simpa using hX)]
        simp only [Pi.sub_apply,fit,ite_eq_right (show X ∉ A from not_not.mpr hX),sub_self,le_refl]
      · rw [indicator_of_mem hX]
        simp only [Pi.sub_apply,fit,ite_eq_left (show X ∈ A from hX)]
        exact (base1 _ (hb X).valid X hX).2.2
  rw [integral_indicator_const _ hB.compl,smul_eq_mul,probReal_compl_eq_one_sub hB] at h1
  refine le_trans ?_ h1
  have : (iidLaw (densLaw ramp) n).real B ≤ 1/2 := hsmall
  nlinarith [sq_nonneg t]

end OracleCount.NearZero
