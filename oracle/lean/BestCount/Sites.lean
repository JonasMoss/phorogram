module
public import BestCount.Bounds
public import DropCuts.Site
import Mathlib.Tactic

/-! Partitions that spend some bins on noise: from r equal bins, j cuts are replaced by a narrow bin with a
large increment. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestCount
open Penalised.Local BestWidth DropCuts
open Penalised.Extreme.Fast.WienerClock (look law)
open Penalised.Extreme.Fast.ScanCompact (signed signed_meas)

variable {W V : Path} {d h w L e ε a : ℝ} {l : List Bin}

/-- 1 if there is no large increment on [ih,ih+1]. -/
def miss (w d h : ℝ) (i : ℕ) (W : Path) : ℝ := by
  classical exact if Jump 1 w d 1 (i*h) W then 0 else 1

theorem miss_bounds (w d h : ℝ) (i : ℕ) (W : Path) : 0 ≤ miss w d h i W ∧ miss w d h i W ≤ 1 := by
  unfold miss; split_ifs <;> norm_num

theorem miss_measurable (w d h : ℝ) (i : ℕ) : Measurable (miss w d h i) := by
  classical
  unfold miss
  exact Measurable.ite (jump_open ..).measurableSet measurable_const measurable_const

/-- One stretch: a bin up to the site, and perhaps a narrow bin there. -/
theorem spend (hd : 0 < d) (hd' : 4*d ≤ 1) (hw : 0 ≤ w) (hh : 2 ≤ h) (W : Path) (n : ℕ) : ∀ (k j : ℕ) (a : ℝ), j ≤ n →
    k*h ≤ a → a ≤ k*h+1 → ∃ l, BestWidth.Wide d a ((k+n+1:ℕ)*h) l ∧ l.length = n+1+j ∧
      total (Penalised.Local.bias 1) l ≤ (n+1)*((h+1)^3/12)+n ∧
      w^2*(j-∑ i ∈ Finset.range n, miss w d h (k+1+i) W) ≤ total (noise W) l := by
  have bin (x y : ℝ) (h1 : x ≤ y) (h2 : y ≤ x+(h+1)) : Penalised.Local.bias 1 (x,y) ≤ (h+1)^3/12 := by
    unfold Penalised.Local.bias
    have : (y-x)^3 ≤ (h+1)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    simp only [one_pow,one_mul]; linarith
  have nn (x y : ℝ) (h1 : x ≤ y) : 0 ≤ noise W (x,y) := div_nonneg (sq_nonneg _) (by simp only; linarith)
  induction n with
  | zero =>
    intro k j a hj h1 h2
    obtain rfl : j = 0 := by omega
    have e : ((k+0+1:ℕ):ℝ)*h = k*h+h := by push_cast; ring
    refine ⟨[(a,(k+0+1:ℕ)*h)],.cons (by rw [e]; linarith) (.nil _),rfl,?_,?_⟩
    · have := bin a ((k+0+1:ℕ)*h) (by rw [e]; linarith) (by rw [e]; linarith)
      simpa [total] using this
    · have := nn a ((k+0+1:ℕ)*h) (by rw [e]; linarith)
      simpa [total] using this
  | succ n ih =>
    intro k j a hj h1 h2
    have e : ((k+1:ℕ):ℝ)*h = k*h+h := by push_cast; ring
    have hn : ((n+1:ℕ):ℝ) = n+1 := by push_cast; ring
    have e' : k+1+n+1 = k+(n+1)+1 := by omega
    have es : ∑ i ∈ Finset.range (n+1), miss w d h (k+1+i) W =
        miss w d h (k+1) W+∑ i ∈ Finset.range n, miss w d h (k+1+1+i) W := by
      rw [Finset.sum_range_succ',add_comm]
      exact congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => by rw [show k+1+(i+1) = k+1+1+i by omega])
    rcases Nat.eq_zero_or_pos j with rfl|hj0
    · obtain ⟨l,g1,g2,g3,g4⟩ := ih (k+1) 0 ((k+1:ℕ)*h) (by omega) le_rfl (by linarith)
      rw [e'] at g1
      refine ⟨(a,(k+1:ℕ)*h)::l,.cons (by rw [e]; linarith) g1,by simp only [List.length_cons,g2],?_,?_⟩
      · have := bin a ((k+1:ℕ)*h) (by rw [e]; linarith) (by rw [e]; linarith)
        simp only [total,List.map_cons,List.sum_cons] at g3 ⊢
        rw [hn]; linarith
      · have := nn a ((k+1:ℕ)*h) (by rw [e]; linarith)
        have m0 := (miss_bounds w d h (k+1) W).1
        have : 0 ≤ w^2*miss w d h (k+1) W := by positivity
        simp only [total,List.map_cons,List.sum_cons] at g4 ⊢
        rw [es]; simp only [Nat.cast_zero] at g4 ⊢; linarith
    · have key : ∃ s t, (k+1:ℕ)*h+d ≤ s ∧ s+d ≤ t ∧ t ≤ s+2*d ∧ t ≤ (k+1:ℕ)*h+1 ∧
          w^2*(1-miss w d h (k+1) W) ≤ noise W (s,t) := by
        by_cases hJ : Jump 1 w d 1 ((k+1:ℕ)*h) W
        · obtain ⟨s,t,b1,b2,b3,b4,b5⟩ := hJ
          have hm : miss w d h (k+1) W = 0 := by
            unfold miss; exact ite_eq_left ⟨s,t,b1,b2,b3,b4,b5⟩
          refine ⟨s,t,b1,b2,b3,by linarith,?_⟩
          have h0 : 0 < t-s := by linarith
          rw [hm,sub_zero,mul_one]
          change w^2 ≤ (W t-W s)^2/(t-s)
          rw [le_div_iff₀ h0]
          have := pow_le_pow_left₀ (by positivity) b5.le 2
          rwa [mul_pow,Real.sq_sqrt h0.le,one_mul] at this
        · have hm : miss w d h (k+1) W = 1 := by
            unfold miss; exact ite_eq_right hJ
          refine ⟨(k+1:ℕ)*h+d,(k+1:ℕ)*h+2*d,le_rfl,by linarith,by linarith,by linarith,?_⟩
          rw [hm,sub_self,mul_zero]; exact nn _ _ (by linarith)
      obtain ⟨s,t,b1,b2,b3,b4,b5⟩ := key
      obtain ⟨l,g1,g2,g3,g4⟩ := ih (k+1) (j-1) t (by omega) (by linarith) b4
      rw [e'] at g1
      refine ⟨(a,s)::(s,t)::l,.cons (by linarith) (.cons b2 g1),by simp only [List.length_cons,g2]; omega,?_,?_⟩
      · have c1 : Penalised.Local.bias 1 (a,s) ≤ (h+1)^3/12 := bin a s (by linarith) (by linarith)
        have c2 : Penalised.Local.bias 1 (s,t) ≤ 1 := by
          unfold Penalised.Local.bias
          have : (t-s)^3 ≤ 1^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
          simp only [one_pow,one_mul] at this ⊢; linarith
        simp only [total,List.map_cons,List.sum_cons] at g3 ⊢
        rw [hn]; linarith
      · have := nn a s (by linarith)
        have hj' : ((j-1:ℕ):ℝ) = j-1 := by rw [Nat.cast_sub hj0]; simp
        rw [hj'] at g4
        simp only [total,List.map_cons,List.sum_cons] at g4 ⊢
        rw [es]; linarith

/-! ### Few sites are bad -/

theorem miss_mean (hd : 0 < d) (hh : 0 ≤ h) {n : ℕ} (hn : n*(8*d) ≤ 1) (i : ℕ) : Integrable (miss w d h i) wiener ∧
    ∫ W, miss w d h i W ∂wiener ≤ Real.exp (-(n*wiener.real (signed 1 2 w))) := by
  classical
  have hi : (0:ℝ) ≤ i*h := by positivity
  refine ⟨Integrable.of_bound (miss_measurable w d h i).aestronglyMeasurable 1 (ae_of_all _ fun W => ?_),?_⟩
  · rw [Real.norm_of_nonneg (miss_bounds ..).1]; exact (miss_bounds ..).2
  have hl := law hi one_pos
  have hm : MeasurableSet {V : Path | ¬Jump 1 w d 1 0 V} := (jump_open 1 w d 1 0).measurableSet.compl
  have hs : MeasurableSet (look (i*h) 1 ⁻¹' {V : Path | ¬Jump 1 w d 1 0 V}) := hl.measurable hm
  have le (W : Path) : miss w d h i W ≤ (look (i*h) 1 ⁻¹' {V : Path | ¬Jump 1 w d 1 0 V}).indicator 1 W := by
    by_cases hW : W ∈ look (i*h) 1 ⁻¹' {V : Path | ¬Jump 1 w d 1 0 V}
    · rw [indicator_of_mem hW]; exact (miss_bounds ..).2
    · rw [indicator_of_notMem hW]
      have : Jump 1 w d 1 0 (look (i*h) 1 W) := not_not.mp hW
      obtain ⟨s,t,h1,h2,h3,h4,h5⟩ := this
      have hJ : Jump 1 w d 1 (i*h) W := by
        refine ⟨i*h+s,i*h+t,by linarith,by linarith,by linarith,by linarith,?_⟩
        have e (x : ℝ) (hx : 0 ≤ x) : look (i*h) 1 W x = W (i*h+x)-W (i*h) := by
          simp [look,max_eq_left hx]
        rw [e s (by linarith),e t (by linarith)] at h5
        rw [show i*h+t-(i*h+s) = t-s by ring]
        linarith
      unfold miss; rw [ite_eq_left hJ]
  have hI : Integrable (fun W => miss w d h i W) wiener :=
    Integrable.of_bound (miss_measurable w d h i).aestronglyMeasurable 1 (ae_of_all _ fun W => by
      rw [Real.norm_of_nonneg (miss_bounds ..).1]; exact (miss_bounds ..).2)
  refine (integral_mono hI ((integrable_const (1:ℝ)).indicator hs) le).trans ?_
  change ∫ W, (look (i*h) 1 ⁻¹' {V : Path | ¬Jump 1 w d 1 0 V}).indicator 1 W ∂wiener ≤ _
  rw [integral_indicator_one hs,hl.measureReal_preimage hm.nullMeasurableSet]
  exact no_jump hd (.inl rfl) hn

/-- With gain (1-e)Λ the share of bad sites goes to zero. -/
theorem miss_small (he : 0 < e) (he' : e ≤ 1) (hε : 0 < ε) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ h : ℝ, 0 ≤ h → ∀ i,
    Integrable (miss √((1-e)*logs d) d h i) wiener ∧ ∫ W, miss √((1-e)*logs d) d h i W ∂wiener ≤ ε := by
  obtain ⟨c,hc,hj⟩ := jump_chance
  have t0 : Tendsto (fun d : ℝ => c/16*d^(-e)) (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop (by positivity) ?_
    have := (tendsto_rpow_atTop he).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hd : 0 < d := hd
    simp only [Function.comp]
    rw [Real.inv_rpow hd.le,Real.rpow_neg hd.le]
  filter_upwards [t0.eventually (eventually_ge_atTop (-Real.log ε)),self_mem_nhdsWithin,
    logs_tendsto.eventually (eventually_ge_atTop 0),nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1/16 by norm_num))]
    with d h1 hd hΛ h2 h hh i
  have hd : 0 < d := hd
  have h2 : d < 1/16 := h2
  set w := √((1-e)*logs d)
  have hw2 : w^2 = (1-e)*logs d := Real.sq_sqrt (mul_nonneg (by linarith) hΛ)
  have hn : ((⌊1/(8*d)⌋₊:ℕ):ℝ)*(8*d) ≤ 1 := by
    have := Nat.floor_le (show 0 ≤ 1/(8*d) by positivity)
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨m1,m2⟩ := miss_mean (w := w) hd hh hn i
  refine ⟨m1,m2.trans ?_⟩
  rw [← Real.exp_log hε]
  refine Real.exp_le_exp.mpr ?_
  have q := hj w (Real.sqrt_nonneg _)
  have q1 : c*d^(1-e) ≤ wiener.real (signed 1 2 w) := by
    refine le_trans ?_ q
    rw [hw2,exp_logs hd]
    have : (1:ℝ) ≤ (1+w)^3 := one_le_pow₀ (by linarith [Real.sqrt_nonneg ((1-e)*logs d)])
    have p : 0 ≤ d^(1-e) := by positivity
    gcongr; nlinarith
  have n1 : 1/(16*d) ≤ ((⌊1/(8*d)⌋₊:ℕ):ℝ) := by
    have := Nat.lt_floor_add_one (1/(8*d))
    have g : 1 ≤ 1/(16*d) := (one_le_div (by positivity)).mpr (by linarith)
    have g' : 1/(8*d) = 2*(1/(16*d)) := by field_simp; norm_num
    linarith
  have : c/16*d^(-e) ≤ (⌊1/(8*d)⌋₊:ℕ)*wiener.real (signed 1 2 w) := by
    calc c/16*d^(-e) = 1/(16*d)*(c*d^(1-e)) := by
          rw [show 1-e = 1+-e by ring,Real.rpow_add hd,Real.rpow_one]; field_simp
      _ ≤ _ := by gcongr
  linarith
end OracleCount.BestCount
