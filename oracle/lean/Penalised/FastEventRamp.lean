module
public import Penalised.FastOuterNoise
public import Penalised.FastOuterGain
import Mathlib.Tactic

/-! A uniform Wiener modulus for the inner and outer ramps. Intervals
of length at most b are covered by windows of length 2b starting at the
mesh points. Applying the same estimate to the full cells lets us pay
for both scales within the original coupling budget. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EventRamp
open MeasureTheory Real Set Filter ScanCellScale ScanMeshSwap
open OracleCount.Penalised.Local

variable {τ L b o T A : ℝ} {W : Path}

def badAt (τ L b : ℝ) : Set Path :=
  {W | ∃ s ∈ Icc 0 τ, ∃ t ∈ Icc 0 τ, s ≤ t ∧ t-s ≤ b ∧
    16*√(b*log L) < |W t-W s|}

theorem badAt_meas (τ L b : ℝ) : MeasurableSet (badAt τ L b) := by
  apply IsOpen.measurableSet
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro W ⟨s,hs,t,ht,hst,hd,h⟩
  exact ⟨{Y : Path | 16*√(b*log L) < |Y t-Y s|},
    fun _ hy => ⟨s,hs,t,ht,hst,hd,hy⟩,isOpen_lt continuous_const (by fun_prop),h⟩

private def doubleCell (hb : 0 < b) (i : ℕ) : ScanExchange.Cell where
  left := i*b
  right := i*b+2*b
  nonneg := by positivity
  lt := by linarith only [hb]

private theorem double_tail (hb : 0 < b) (hL : 1 ≤ L) (i : ℕ) :
    wiener.real {W | ¬oscillation (doubleCell hb i) (16*√(b*log L)) W} ≤ 4/L^8 := by
  have h₀ := zero_lt_one.trans_le hL
  have hl := log_nonneg hL
  have hu : 8*√(log L)*√((doubleCell hb i).right-(doubleCell hb i).left) ≤
      16*√(b*log L) := by
    simp only [doubleCell,add_sub_cancel_left]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt hl,sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_nonneg hb.le hl]
  refine (measureReal_mono ?_).trans ((single_tail (doubleCell hb i)
    (by positivity : 0 ≤ 8*√(log L))).trans_eq ?_)
  · exact fun _ hn h => hn fun x hx y hy => (h x hx y hy).trans hu
  rw [mul_pow,sq_sqrt hl,show -((1:ℝ)/8)*(8^2*log L) = -log (L^8) by rw [log_pow]; norm_num; ring,
    exp_neg,exp_log (by positivity),div_eq_mul_inv]

/-- Applicable at any width at least 1/L. The ceiling contributes one
more mesh point, uniformly in the width. -/
theorem badAt_le (hτ : 0 < τ) (hL : 1 ≤ L) (hb : 0 < b) (hscale : 1 ≤ L*b) :
    wiener.real (badAt τ L b) ≤ 4*(τ+1)/L^7 := by
  let N := ScanMeshSwap.count τ b
  let E := fun i : ℕ => {W | ¬oscillation (doubleCell hb i) (16*√(b*log L)) W}
  have sub : badAt τ L b ⊆ ⋃ i ∈ Finset.range N, E i := by
    rintro W ⟨s,hs,t,_,hst,hd,hbad⟩
    obtain ⟨i,hi,his⟩ := locate hb (count_pos hb hτ) ⟨hs.1,hs.2.trans (covers hb τ)⟩
    have he : s ≤ (i:ℝ)*b + b := by
      simpa only [ScanMeshSwap.cell,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using his.2
    refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_range.mpr hi,fun hg => ?_⟩⟩
    exact hbad.not_ge (hg t ⟨his.1.trans hst,show t ≤ i*b+2*b by linarith only [he,hd]⟩
      s ⟨his.1,show s ≤ i*b+2*b by linarith only [he,hb]⟩)
  have hn : (N:ℝ) ≤ (τ+1)*L := by
    have h : τ/b ≤ τ*L := by
      rw [div_le_iff₀ hb,mul_assoc]
      exact le_mul_of_one_le_right hτ.le hscale
    have h' : (N:ℝ) < τ/b+1 := count_lt hb hτ
    linarith only [h,h',hL]
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le (Finset.range N) E).trans ?_)
  have hp := zero_lt_one.trans_le hL
  calc
    _ ≤ ∑ _ ∈ Finset.range N, 4/L^8 := Finset.sum_le_sum fun i _ => double_tail hb hL i
    _ = (N:ℝ)*(4/L^8) := by simp
    _ ≤ (τ+1)*L*(4/L^8) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by field_simp

abbrev bad (τ L : ℝ) := badAt τ L (ScanMargin.margin L)

/-- Both the old oscillation exception and the new ramp exception fit
the original single extra budget. -/
theorem combined_le (hτ : 0 < τ) (hL : 1 ≤ L) (ht : 1 ≤ trim L) :
    wiener.real (OuterNoise.bad τ L ∪ bad τ L) ≤ 8*(τ+2)/L^7 := by
  have hp := zero_lt_one.trans_le hL
  have hd : 1 ≤ L*duration L := by
    rw [scale_eq hp]
    exact one_le_rpow hL (by norm_num)
  have hb : 0 < ScanMargin.margin L := div_pos (zero_lt_one.trans_le ht) hp
  have hm : 1 ≤ L*ScanMargin.margin L := by
    rwa [ScanMargin.margin,mul_div_cancel₀ _ hp.ne']
  refine (measureReal_union_le ..).trans ((add_le_add (badAt_le hτ hL (duration_pos hp) hd)
    (badAt_le hτ hL hb hm)).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem bad_le (hτ : 0 < τ) (hL : 1 ≤ L) (ht : 1 ≤ trim L) :
    wiener.real (bad τ L) ≤ 8*(τ+2)/L^7 :=
  (measureReal_mono subset_union_right).trans (combined_le hτ hL ht)

theorem eventually_bad {ι : Type*} {l : Filter ι} {V : ι → ℝ} (hL : Tendsto V l atTop) :
    ∀ᶠ i in l, ∀ τ : ℝ, 0 < τ →
      wiener.real (bad τ (V i)) ≤ 8*(τ+2)/(V i)^7 := by
  filter_upwards [hL.eventually (eventually_ge_atTop 1),
    (trim_top hL).eventually (eventually_ge_atTop 1)] with i hl ht τ hτ
  exact bad_le hτ hl ht

/-- The ramp width used in both translations. -/
def bound (L : ℝ) := 16*√(ScanMargin.margin L*log L)

theorem increment (hg : W ∉ badAt τ L b) (hb : 0 ≤ b) (ho : 0 ≤ o)
    (ht : o+b ≤ τ) (hA : 16*√(b*log L) ≤ A) :
    |W (o+b)-W o| ≤ A := by
  have h := le_add_of_nonneg_right (a := o) hb
  exact le_trans (le_of_not_gt fun hn =>
    hg ⟨o,⟨ho,h.trans ht⟩,o+b,⟨ho.trans h,ht⟩,h,by rw [add_sub_cancel_left],hn⟩) hA

/-- Increments for the two ramps outside the core, as used in
`OuterExposure.upper`. -/
theorem upper (hg : W ∉ badAt τ L b) (ho : 0 ≤ o) (hb : 0 < b) (hT : 0 < T)
    (hend : o+b+T+b ≤ τ) (hA : 16*√(b*log L) ≤ A) :
    |W (o+b)-W o| ≤ A ∧ |W (o+b+T+b)-W (o+b+T)| ≤ A :=
  ⟨increment hg hb.le ho (by linarith only [hend,hT,hb]) hA,
    increment hg hb.le (by positivity) hend hA⟩

/-- Increments for the two ramps inside the core, as used in
`ScanSqueeze.mem_inverse`. Here o is the core origin. -/
theorem lower (hg : W ∉ badAt τ L b) (ho : 0 ≤ o) (hb : 0 < b) (hT : 4*b ≤ T)
    (hend : o+T ≤ τ) (hA : 16*√(b*log L) ≤ A) :
    |W (o+b+b)-W (o+b)| ≤ A ∧ |W (o+T-2*b+b)-W (o+T-2*b)| ≤ A :=
  ⟨increment hg hb.le (by positivity) (by linarith only [hend,hT,hb]) hA,
    increment hg hb.le (by linarith only [ho,hT,hb]) (by linarith only [hend,hb]) hA⟩

variable {a d Z G Y δ : ℝ}

theorem upper_cell (ready : OuterGain.Ready L a d Z G Y δ)
    (hg : W ∉ bad τ L) (ho : 0 ≤ o) (hend : o+duration L ≤ τ) :
    let b := ScanMargin.margin L
    let T := OuterGain.core L
    |W (o+b)-W o| ≤ bound L ∧ |W (o+b+T+b)-W (o+b+T)| ≤ bound L :=
  upper hg ho ready.margin ready.core_pos (by linarith only [hend,OuterGain.size L]) le_rfl

theorem lower_cell (ready : OuterGain.Ready L a d Z G Y δ)
    (hg : W ∉ bad τ L) (ho : 0 ≤ o) (hend : o+duration L ≤ τ) :
    let b := ScanMargin.margin L
    let T := OuterGain.core L
    let x := o+b
    |W (x+b+b)-W (x+b)| ≤ bound L ∧ |W (x+T-2*b+b)-W (x+T-2*b)| ≤ bound L :=
  lower hg (add_nonneg ho ready.margin.le) ready.margin ready.room.le
    (by linarith only [hend,OuterGain.size L,ready.margin]) le_rfl

section Coupling
open ScanTransfer ScanHungarian ScanPhysical ScanPooled

variable {n : ℕ} {I : Finset (Fin n)} {P : Measure (Input I.card)}
  {f D : ℝ → ℝ} {y h σ C c : ℝ} {s : ScanPooled.Setup f D y h τ σ C c L n}

def extra (s : ScanPooled.Setup f D y h τ σ C c L n) (I : Finset (Fin n)) : Set (Space I) :=
  {ω | (pair s.mesh τ ω.2).1 ∈ bad τ L}

theorem extra_meas (s : ScanPooled.Setup f D y h τ σ C c L n) (I : Finset (Fin n)) :
    MeasurableSet (extra s I) := by
  have hp : Measurable (paths (n := I.card)) := measurable_fst.fst.prodMk measurable_snd
  have hp' : Measurable (pair (m := I.card) s.mesh τ) :=
    (swap_law _ _).measurable.comp hp
  exact (hp'.fst.comp measurable_snd) (badAt_meas ..)

/-- Restricting the exterior data to a label slice multiplies each
motion exception by exactly the slice mass. -/
theorem transfer (k : Coupled s I P) {E : Set Path} (hE : MeasurableSet E) :
    (joint f y h τ I P).real {ω | (pair s.mesh τ ω.2).1 ∈ E} =
      wiener.real E * (joint f y h τ I P).real univ := by
  have := s.dens.prob
  have := k.expmt.prob
  let ν := ScanPhysical.window f y (y+h*τ) I
  let U := (Prod.fst : Path × Path → Path) ⁻¹' E
  have hu : MeasurableSet U := measurable_fst hE
  have hpair : ScanExchange.law.real U = wiener.real E :=
    measurePreserving_fst.measureReal_preimage hE.nullMeasurableSet
  have htot : (joint f y h τ I P).real univ = ν.real univ := by
    rw [← univ_prod_univ,measureReal_prod_prod]
    simp [measureReal_def,ν]
  have he : (joint f y h τ I P).real {ω | (pair s.mesh τ ω.2).1 ∈ E} =
      (ν.prod ScanExchange.law).real (Prod.snd ⁻¹' U) :=
    k.motion.measureReal_preimage (measurable_snd hu).nullMeasurableSet
  rw [he,← univ_prod,measureReal_prod_prod,hpair,htot,mul_comm]

theorem combined_extra_le (k : Coupled s I P) (ht : 1 ≤ trim L) :
    (joint f y h τ I P).real (OuterNoise.extra s I ∪ extra s I) ≤
      8*(τ+2)/L^7 * (joint f y h τ I P).real univ := by
  have he := transfer k ((OuterNoise.bad_meas τ L).union (badAt_meas τ L (ScanMargin.margin L)))
  exact he.le.trans (mul_le_mul_of_nonneg_right (combined_le s.tile.length s.ready.large.le ht)
    measureReal_nonneg)

theorem extra_le (k : Coupled s I P) (ht : 1 ≤ trim L) :
    (joint f y h τ I P).real (extra s I) ≤
      8*(τ+2)/L^7 * (joint f y h τ I P).real univ :=
  (transfer k (badAt_meas τ L (ScanMargin.margin L))).le.trans
    (mul_le_mul_of_nonneg_right (bad_le s.tile.length s.ready.large.le ht) measureReal_nonneg)

end Coupling
end OracleCount.Penalised.Extreme.Fast.EventRamp
