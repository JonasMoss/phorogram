module

public import RegularSecond.Aggregate.Deviation

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

abbrev Term := Draw → ℕ → ℝ

/-- After removing a constant and a multiple of true loss, the score is
uniformly negligible at scale 1/n relative to total unnormalized weight. -/
def Controlled (f : ℝ → ℝ) (Q : Term) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d in typical f, ∃ a : ℝ, 0 ≤ a ∧ ∃ b : ℝ,
    ∀ m ∈ menu d.n, |Q d m - a * lossAt f m d.X - b| ≤ ε / N d * (W d + a)

theorem Controlled.add {P Q : Term} (hp : Controlled f P) (hq : Controlled f Q) :
    Controlled f (fun d m => P d m + Q d m) := by
  intro ε he
  filter_upwards [hp _ (half_pos he), hq _ (half_pos he)] with d h1 h2
  obtain ⟨a, ha, b, hb⟩ := h1
  obtain ⟨c, hc, e, hE⟩ := h2
  refine ⟨a+c, add_nonneg ha hc, b+e, fun m hm => ?_⟩
  rw [show P d m + Q d m - (a+c)*lossAt f m d.X - (b+e) =
    P d m - a*lossAt f m d.X - b + (Q d m - c*lossAt f m d.X - e) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (hb m hm) (hE m hm)).trans ?_)
  have hn : 0 ≤ N d := Nat.cast_nonneg _
  have : 0 ≤ ε / 2 / N d * (a+c) := by positivity
  rw [show ε / N d = 2 * (ε / 2 / N d) by ring]
  linarith only [this]

theorem controlled_sum {ι : Type} (s : Finset ι) (Q : ι → Term) (h : ∀ i ∈ s, Controlled f (Q i)) :
    Controlled f (fun d m => ∑ i ∈ s, Q i d m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    exact .of_forall fun d => ⟨0, le_rfl, 0, fun m _ => by
      have := wpos d
      have hn : 0 ≤ N d := Nat.cast_nonneg _
      simp only [Finset.sum_empty, zero_mul, sub_zero, abs_zero, add_zero]; positivity⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem of_typical (P : ∀ n : ℕ, (Fin n → ℝ) → Prop)
    (h : ∀ᶠ d in typical f, P d.n d.X) : Likely f P := h

theorem finish (hf : UnitDensity f f') (h : Controlled f (fun d m => auxiliary d.n m d.X)) :
    Exact f empiricalUnit := by
  apply exact_unit_of_small_aux hf
  apply of_typical
  filter_upwards [h (1/720) (by norm_num), (grows f).eventually (eventually_gt_atTop 0)]
    with d hd hn
  obtain ⟨a, ha, b, hb⟩ := hd
  refine ⟨a, ha, fun m hm k hk _ => ?_⟩
  have hW := wpos d
  have hl := abs_le.mp (hb m hm)
  have hr := abs_le.mp (hb k hk)
  change |auxiliary d.n k d.X - auxiliary d.n m d.X - a * (lossAt f k d.X - lossAt f m d.X)| < (W d + a) * ((1/240) / N d)
  rw [show (1/240:ℝ) / N d = 3 * ((1/720) / N d) by ring]
  have hp : 0 < (1/720) / N d * (W d+a) := by positivity
  rw [abs_lt]
  constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2,hp]

variable {h g : ℝ → ℝ}

def pairing (d : Draw) (m : ℕ) (e : ℝ → ℝ) := ∫ x, hist (1 / m) 0 d.X x * e x ∂unitVol

theorem expand (hf : UnitH1 f f') (hg : MemLp g 2 unitVol) {d : Draw}
    (hx : Inside d.X) {m : ℕ} (hm : 0 < m) :
    distance m d.X g = lossAt f m d.X + (energy g - energy f) - 2 * pairing d m (g-f) := by
  have hF : MemLp f 2 unitVol := hf.memLp.restrict _
  have hH := hist_memLp hm d.X
  let H := hist (1 / m) 0 d.X
  have i1 : Integrable (fun x => (H x - f x)^2) unitVol := (hH.sub hF).integrable_sq
  have i2 : Integrable (fun x => g x^2 - f x^2) unitVol := hg.integrable_sq.sub hF.integrable_sq
  have i3 : Integrable (fun x => H x * (g-f) x) unitVol := hH.integrable_mul (hg.sub hF)
  rw [distance, ii_eq, lossAt_unit hf hm hx, energy, energy, pairing,
    ← integral_sub hg.integrable_sq hF.integrable_sq, ← integral_add i1 i2, ← integral_const_mul]
  erw [← integral_sub (i1.add i2) (i3.const_mul 2)]
  congr 1
  ext x
  simp only [Pi.sub_apply, Pi.add_apply, H]
  ring

theorem pairing_bdd {d : Draw} (hn : 0 < d.n) {m : ℕ} (hm : 0 < m)
    {B : ℝ} (hb : ∀ x, |g x| ≤ B) : |pairing d m g| ≤ B := by
  let H := hist (1 / m) 0 d.X
  have h0 (x) : 0 ≤ H x := by unfold H hist; positivity
  obtain ⟨hi, he⟩ := integral_hist (a := 0) (by positivity : (0:ℝ) < 1 / m) hn d.X
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) ((hi.restrict (s := Ioc (0:ℝ) 1)).mul_const B)
    (.of_forall fun x => ?_)).trans ?_)
  · change |H x * g x| ≤ H x * B
    rw [abs_mul, abs_of_nonneg (h0 x)]
    exact mul_le_mul_of_nonneg_left (hb x) (h0 x)
  · rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right ((setIntegral_le_integral hi
      (.of_forall h0)).trans_eq he) hB).trans_eq (one_mul _)

theorem pairing_true (hf : UnitH1 f f') (hh : Feature h) (he : energy f - 1 ≤ pop f h ^ 2)
    {d : Draw} (hx : Inside d.X) {m : ℕ} (hm : 0 < m) :
    pairing d m (model h (emp d h) - f) =
      (emp d h - pop f h) * (emp d h - emp d (dev m h)) := by
  have eq : emp d h - emp d (dev m h) = (∑ i, av m h (d.X i)) / d.n := by
    simp only [emp, N, dev, Finset.sum_sub_distrib]
    ring
  rw [eq, ← hist_pair hm hx (cont_memLp hh.cont), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [correct hf hh he] with x hxe
  simp only [Pi.sub_apply, hxe, model]
  ring

def component (h : ℝ → ℝ) (w : Draw → ℝ) : Term :=
  fun d m => w d * distance m d.X (model h (emp d h))

theorem controlled_true (hf : UnitH1 f f') (hh : Feature h) (he : energy f - 1 ≤ pop f h ^ 2)
    {w : Draw → ℝ} (hw : ∀ d, 0 ≤ w d) : Controlled f (component h w) := by
  intro ε hε
  obtain ⟨C, hc, hd⟩ := dev_rate hf hh
  have hs := ord_small (2*C) (by norm_num : -(9/20:ℝ) + -(3/5) < -1) hε
  filter_upwards [hd, mean_rate hf hh, inside hf, (sizes f).eventually menu_pos,
    (sizes f).eventually hs, (grows f).eventually (eventually_gt_atTop 0)]
    with d hd ha hx hp hs hn
  let a := emp d h
  have hw' := hw d
  refine ⟨w d, hw', w d * (energy (model h a) - energy f - 2*(a-pop f h)*a), fun m hm => ?_⟩
  rw [component, expand hf (model_mem hh _) hx (hp m hm), pairing_true hf hh he hx (hp m hm)]
  rw [show w d * (lossAt f m d.X + (energy (model h a) - energy f) -
       2*((a-pop f h)*(a-emp d (dev m h)))) - w d * lossAt f m d.X -
       w d * (energy (model h a) - energy f - 2*(a-pop f h)*a) =
       2 * (a-pop f h) * emp d (dev m h) * w d by ring]
  rw [abs_mul, abs_of_nonneg hw']
  apply mul_le_mul _ (le_add_of_nonneg_left (wpos d).le) hw' (by positivity)
  rw [div_eq_mul_inv, ← rpow_neg_one]
  apply hs
  refine ⟨abs_nonneg _, ?_⟩
  change _ ≤ 2*C*N d ^ (-(9/20:ℝ) + -(3/5))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), rpow_add hn]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))
    (hd m hm) (abs_nonneg _) (by positivity)).trans_eq (by ring)

end OracleCount.RegularSecond.Aggregate
