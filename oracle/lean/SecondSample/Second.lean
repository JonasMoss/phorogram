module
public import SecondSample.Walk
public import PseudoRegular.NormalMenu
import Mathlib.Tactic

/-! The second sample: where the first one leaves many cuts, some pair of cuts has much new noise between them. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.SecondSample
open Penalised.Local BestWidth DropCuts BestCount
open Penalised.Extreme.Fast.WienerClock (look law)

variable {W : Path} {S : Set ℝ} {w s t D θ : ℝ} {n M H i : ℕ}

/-- The noise of one bin is the square of a normal variable. -/
theorem noise_small (hs : 0 ≤ s) (hst : s < t) (hw : 0 ≤ w) :
    wiener.real {V | noise V (s,t) < w^2} ≤ 1-(gaussianReal 0 1).real (Ici w) := by
  have h0 : 0 < t-s := by linarith
  have hl : wiener.map (fun W : Path => W 1) = gaussianReal 0 1 :=
    (wiener_brownian.toIsPreBrownianReal.hasLaw_eval 1).map_eq
  have hm : Measurable fun W : Path => W 1 := ContinuousMap.measurable_eval _
  have he : {V : Path | noise V (s,t) < w^2} ⊆ look s (t-s) ⁻¹' ((fun W : Path => W 1) ⁻¹' Iio w) := by
    intro V hV
    change (V (s+(t-s)*max 1 0)-V s)/√(t-s) < w
    have hV : (V t-V s)^2/(t-s) < w^2 := hV
    rw [max_eq_left zero_le_one,mul_one,add_sub_cancel]
    refine lt_of_pow_lt_pow_left₀ 2 hw ?_
    rwa [div_pow,Real.sq_sqrt h0.le]
  refine (measureReal_mono he).trans ?_
  rw [(law hs h0).measureReal_preimage (hm measurableSet_Iio).nullMeasurableSet,
    ← map_measureReal_apply hm measurableSet_Iio,hl,← probReal_compl_eq_one_sub measurableSet_Ici,compl_Ici]

/-- Every cell of width 1/(2M) of the place i has a cut. -/
def Dense (S : Set ℝ) (H M i : ℕ) : Prop :=
  ∀ k < 2*M, ∃ c ∈ S, (i*H:ℝ)+k*(1/(2*M)) < c ∧ c ≤ i*H+(k+1)*(1/(2*M))

/-- Two cuts of the place i have much noise between them. -/
def Loud (S : Set ℝ) (w : ℝ) (H i : ℕ) (V : Path) : Prop :=
  ∃ s ∈ S, ∃ t ∈ S, (i*H:ℝ) < s ∧ s < t ∧ t ≤ i*H+1 ∧ w^2 ≤ noise V (s,t)

theorem loud_measurable (hS : S.Countable) (w : ℝ) (H i : ℕ) : MeasurableSet {V | Loud S w H i V} := by
  have : {V | Loud S w H i V} = ⋃ s ∈ S, ⋃ t ∈ S, {V | (i*H:ℝ) < s ∧ s < t ∧ t ≤ i*H+1 ∧ w^2 ≤ noise V (s,t)} := by
    ext V; simp only [Loud,mem_ofPred_eq,mem_iUnion,exists_prop]
  rw [this]
  refine MeasurableSet.biUnion hS fun s _ => MeasurableSet.biUnion hS fun t _ => ?_
  have hc : IsClosed {V : Path | w^2 ≤ noise V (s,t)} := by
    unfold noise; exact isClosed_le continuous_const (by fun_prop)
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter hc.measurableSet))

theorem quiet_place (hM : 0 < M) (hw : 0 ≤ w) (hD : Dense S H M i) :
    wiener.real {V | ¬Loud S w H i V} ≤ Real.exp (-(M*(gaussianReal 0 1).real (Ici w))) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  set q := (gaussianReal 0 1).real (Ici w)
  have c1 (k : ℕ) (hk : k < M) := hD (2*k) (by omega)
  have c2 (k : ℕ) (hk : k < M) := hD (2*k+1) (by omega)
  choose! a ha ha1 ha2 using c1
  choose! b hb hb1 hb2 using c2
  push_cast at ha1 ha2 hb1 hb2
  set g : ℝ := 1/M
  have hg : 0 < g := by positivity
  have hgM : (M:ℝ)*g = 1 := by simp only [g]; field_simp
  have hg2 : 1/(2*(M:ℝ)) = g/2 := by simp only [g]; field_simp
  rw [hg2] at ha1 ha2 hb1 hb2
  have e1 (k : ℕ) : (((i*H*M+k:ℕ):ℕ):ℝ)*g = i*H+k*g := by
    push_cast; linear_combination ((i:ℝ)*H)*hgM
  have A1 (k : ℕ) (hk : k < M) : (i*H:ℝ)+k*g < a k := by linarith [ha1 k hk]
  have A2 (k : ℕ) (hk : k < M) : a k < b k := by linarith [ha2 k hk,hb1 k hk]
  have A3 (k : ℕ) (hk : k < M) : b k ≤ i*H+k*g+g := by linarith [hb2 k hk]
  have hi : (0:ℝ) ≤ i*H := by positivity
  let E (j : ℕ) : Set Path := {V | noise V (a (j-i*H*M)-j*g,b (j-i*H*M)-j*g) < w^2}
  have hE (j : ℕ) : MeasurableSet (E j) := by
    have : IsOpen (E j) := by
      simp only [E]; unfold noise; exact isOpen_lt (by fun_prop) continuous_const
    exact this.measurableSet
  have e2 (k : ℕ) (hk : k < M) (V : Path) : noise (piece g (i*H*M+k) V)
      (a (i*H*M+k-i*H*M)-((i*H*M+k:ℕ):ℝ)*g,b (i*H*M+k-i*H*M)-((i*H*M+k:ℕ):ℝ)*g) = noise V (a k,b k) := by
    have := A1 k hk; have := A2 k hk; have := A3 k hk
    rw [Nat.add_sub_cancel_left]
    unfold noise
    simp only
    rw [piece_eq V _ (by rw [e1]; linarith) (by rw [e1]; linarith),piece_eq V _ (by rw [e1]; linarith) (by rw [e1]; linarith)]
    simp only [add_sub_cancel,sub_sub_sub_cancel_right]
  let T := (Finset.range M).image fun k => i*H*M+k
  have hT : T.card = M := by
    rw [Finset.card_image_of_injective _ fun a b h => by simpa using h]; simp
  have sub : {V | ¬Loud S w H i V} ⊆ ⋂ j ∈ T, piece g j ⁻¹' E j := by
    intro V hV
    simp only [mem_iInter]
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    have hk := Finset.mem_range.mp hk
    change noise _ _ < _
    rw [e2 k hk]
    by_contra hc
    have hk' : ((k:ℝ)+1)*g ≤ M*g := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hg.le
    have hk0 : (0:ℝ) ≤ k*g := by positivity
    exact hV ⟨a k,ha k hk,b k,hb k hk,by linarith [A1 k hk],A2 k hk,by linarith [A3 k hk],not_lt.mp hc⟩
  have each (j : ℕ) (hj : j ∈ T) : wiener.real (piece g j ⁻¹' E j) ≤ 1-q := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    have hk := Finset.mem_range.mp hk
    have : piece g (i*H*M+k) ⁻¹' E (i*H*M+k) = {V | noise V (a k,b k) < w^2} := by
      ext V; change noise _ _ < _ ↔ _; rw [e2 k hk]; rfl
    rw [this]
    have hk0 : (0:ℝ) ≤ k*g := by positivity
    exact noise_small (by linarith [A1 k hk]) (A2 k hk) hw
  have hq : q ≤ 1 := measureReal_le_one
  calc _ ≤ wiener.real (⋂ j ∈ T, piece g j ⁻¹' E j) := measureReal_mono sub
    _ = ∏ j ∈ T, wiener.real (piece g j ⁻¹' E j) := by
        rw [measureReal_def,(iIndepSet_iff_meas_biInter (fun i => (piece_measurable g i) (hE i))).mp
          (pieces_independent hg.le hE) T,ENNReal.toReal_prod]; rfl
    _ ≤ ∏ j ∈ T, (1-q) := Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) each
    _ = (1-q)^M := by rw [Finset.prod_const,hT]
    _ ≤ Real.exp (-q)^M := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) M
    _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf

/-- The quiet places among those with many cuts. -/
def hush (S : Set ℝ) (w : ℝ) (H M i : ℕ) (V : Path) : ℝ := by
  classical exact if Dense S H M i then off (Loud S w H i V) else 0

theorem off_le_hush {S : Set ℝ} {V : Path} : off (Loud S w H i V) ≤ off (Dense S H M i)+hush S w H M i V := by
  classical
  unfold hush
  split_ifs with h
  · linarith [(off_bounds (Dense S H M i)).1]
  · rw [off_false h]; linarith [(off_bounds (Loud S w H i V)).2]

theorem hush_mean (hS : S.Countable) (hM : 0 < M) (hw : 0 ≤ w) (i : ℕ) : Integrable (hush S w H M i) wiener ∧
    (∀ V, 0 ≤ hush S w H M i V) ∧
    ∫ V, hush S w H M i V ∂wiener ≤ Real.exp (-(M*(gaussianReal 0 1).real (Ici w))) := by
  classical
  by_cases h : Dense S H M i
  · have e : hush S w H M i = {V | ¬Loud S w H i V}.indicator 1 := by
      ext V
      unfold hush off
      simp only [ite_eq_left h,indicator]
      by_cases hv : Loud S w H i V <;> simp [hv]
    have hm : MeasurableSet {V | ¬Loud S w H i V} := (loud_measurable hS w H i).compl
    refine ⟨?_,fun V => ?_,?_⟩
    · rw [e]; exact (integrable_const (1:ℝ)).indicator hm
    · rw [e]; exact indicator_nonneg (fun _ _ => zero_le_one) V
    · rw [e,integral_indicator_one hm]; exact quiet_place hM hw h
  · have e : hush S w H M i = fun _ => 0 := by ext V; unfold hush; exact ite_eq_right h
    rw [e]; exact ⟨integrable_zero _ _ _,fun _ => le_rfl,by simp only [integral_zero]; positivity⟩

/-- **The second sample.** With large probability few places are quiet. -/
theorem hush_event (hS : S.Countable) (hM : 0 < M) (hw : 0 ≤ w) (hθ : 0 < θ) (n : ℕ) :
    wiener.real {V | θ*(n+1) ≤ ∑ j ∈ Finset.range n, hush S w H M (j+1) V} ≤
      Real.exp (-(M*(gaussianReal 0 1).real (Ici w)))/θ := by
  have hi : Integrable (fun V => ∑ j ∈ Finset.range n, hush S w H M (j+1) V) wiener :=
    integrable_finsetSum _ fun j _ => (hush_mean hS hM hw _).1
  have m := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun V =>
    Finset.sum_nonneg fun j _ => (hush_mean (H := H) hS hM hw (j+1)).2.1 V) hi (θ*(n+1))
  rw [integral_finsetSum _ fun j _ => (hush_mean hS hM hw _).1] at m
  have m2 := m.trans (Finset.sum_le_sum fun j _ => (hush_mean (H := H) hS hM hw (j+1)).2.2)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at m2
  set x := Real.exp (-(M*(gaussianReal 0 1).real (Ici w)))
  have hx : 0 < x := Real.exp_pos _
  rw [le_div_iff₀ hθ]
  refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < n+1 by positivity)
  calc _ = θ*(n+1)*wiener.real {V | θ*(n+1) ≤ ∑ j ∈ Finset.range n, hush S w H M (j+1) V} := by ring
    _ ≤ n*x := m2
    _ ≤ _ := by gcongr; linarith

end OracleCount.SecondSample
