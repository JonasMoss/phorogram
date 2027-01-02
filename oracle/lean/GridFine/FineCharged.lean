module

public import GridFine.FineBin
public import GridFine.StrictChain
public import GridCounts.ChargedBound

/-! The number of charged grid points in the bins of admissible height of a
strict minimizer. Up to one variable of logarithmic mean per phase, it is at
most a constant times Q times the number of bins plus the sum of the levels. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

/-- The strict chain step whose bins carry the rewards. -/
def fineStep (d : WalkData) (ok : ℝ → Prop) (φ : ℕ) (dir : Bool) (ρ κ : ℝ) (K : ℕ) : ChainStep where
  next P Q := (Finset.range (d.G+1) ×ˢ Finset.range (d.n+1)).filter
    (fun R => Q.1 < R.1 ∧ StrictMergeable ρ P Q R)
  weight P _ R := ENNReal.ofReal (κ*(1/16:ℝ)^(lvl d.Q K P.1 R.1))
  bin P R w := if P.2 ≤ R.2 then
    fineBin d ok φ dir (if dir then P.1 else R.1) (R.1-P.1) (R.2-P.2) w else 0

theorem fineStep_bounded (Λ : ℝ) (hΛ : 1 ≤ Λ) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
    ∀ (d : WalkData) (ok : ℝ → Prop), FineGood d ok → ∀ (φ K : ℕ) (dir : Bool),
    d.G ≤ d.Q*2^K →
    28*(√((d.n:ℝ)/d.G)/d.G)*(√(d.Q:ℝ)*d.Q*d.Q) ≤ Λ →
    ∃ ω : ℕ × ℕ → ℕ × ℕ → ℝ≥0∞, (∀ P R, ω P R ≤ 1) ∧
      (fineStep d ok φ dir ((d.n:ℝ)/d.G^2) κ K).Bounded d.G d.n ω := by
  obtain ⟨C,hC,hbin⟩ := fineBin_mean
  have hC0 : 0 < C := by linarith
  refine ⟨1/(Λ*C),by positivity,(div_le_one (by positivity)).mpr (by nlinarith),?_⟩
  intro d ok hd φ K dir hK hb
  have hG' : (0:ℝ) < d.G := by exact_mod_cast hd.gpos
  have hn' : (0:ℝ) < d.n := by exact_mod_cast hd.npos
  refine ⟨fun Q R => min 1 (ENNReal.ofReal (C/(√((d.n:ℝ)/d.G)*√((R.1:ℝ)-Q.1)))),
    fun _ _ => min_le_left _ _,?_,?_,?_,?_⟩
  · intro P Q R hR
    obtain ⟨h1,h2,_⟩ := Finset.mem_filter.mp hR
    exact ⟨h2,Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp h1).1)⟩
  · intro P R
    change Measurable[regionField (gridCell d.G P.1 R.1)] fun w => if P.2 ≤ R.2 then
      fineBin d ok φ dir (if dir then P.1 else R.1) (R.1-P.1) (R.2-P.2) w else 0
    split
    · rcases le_total P.1 R.1 with h|h
      · have h1 := fineBin_measurable (d := d) ok φ dir (if dir then P.1 else R.1) (R.1-P.1)
            (R.2-P.2)
        rwa [stepCell_bin d.G dir h] at h1
      · have h1 := fineBin_measurable (d := d) ok φ dir (if dir then P.1 else R.1) (R.1-P.1)
            (R.2-P.2)
        refine h1.mono (region_mono (measurableSet_stepCell _ _ _ _ _)
            (measurableSet_gridCell _ _ _) ?_) le_rfl
        have he : stepCell d.G dir (if dir then P.1 else R.1) 0 (R.1-P.1) = ∅ := by
          rw [Nat.sub_eq_zero_of_le h]
          unfold stepCell gridCell
          cases dir <;> simp
        rw [he]; exact empty_subset _
    · exact measurable_const
  · intro P R h1 h2
    change ∫⁻ w, (if P.2 ≤ R.2 then
      fineBin d ok φ dir (if dir then P.1 else R.1) (R.1-P.1) (R.2-P.2) w else 0)
        ∂poissonSample uniformTime d.n ≤ _
    split
    · have hf : Fits d.G dir (if dir then P.1 else R.1) (R.1-P.1) := by
        cases dir
        · exact ⟨Nat.sub_le _ _,h2⟩
        · change P.1+(R.1-P.1) ≤ d.G; omega
      have h := hbin d ok hd φ dir (if dir then P.1 else R.1) (R.1-P.1) (R.2-P.2) (by omega) hf
      rwa [Nat.cast_sub h1.le] at h
    · simp
  · intro P Q hP _
    have h := strict_step_sum (Q₀ := d.Q) (K := K) (G := d.G) (n := d.n) (s := √((d.n:ℝ)/d.G))
        (C := C)
      (κ := 1/(Λ*C)) (ρ := (d.n:ℝ)/d.G^2) hd.qpos hd.gpos hK (sqrt_pos.mpr (by positivity))
      (by linarith) (by positivity) (by rw [sq_sqrt (by positivity)]; field_simp)
      (by
        have e : 1/(Λ*C)*C = 1/Λ := by field_simp
        rw [e,one_div,inv_mul_le_one₀ (by linarith)]; exact hb) P Q hP
    calc _ ≤ ∑ R ∈ (Finset.range (d.G+1) ×ˢ Finset.range (d.n+1)).filter
          (fun R => Q.1 < R.1 ∧ StrictMergeable ((d.n:ℝ)/d.G^2) P Q R),
          ENNReal.ofReal (1/(Λ*C)*(1/16:ℝ)^(lvl d.Q K P.1 R.1) *
            (C/(√((d.n:ℝ)/d.G)*√((R.1:ℝ)-Q.1)))) := by
          refine Finset.sum_le_sum fun R _ => ?_
          rw [ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right (min_le_right _ _) _
      _ = ENNReal.ofReal (∑ R ∈ (Finset.range (d.G+1) ×ˢ Finset.range (d.n+1)).filter
          (fun R => Q.1 < R.1 ∧ StrictMergeable ((d.n:ℝ)/d.G^2) P Q R),
          1/(Λ*C)*(1/16:ℝ)^(lvl d.Q K P.1 R.1) * (C/(√((d.n:ℝ)/d.G)*√((R.1:ℝ)-Q.1)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun R _ => by positivity).symm
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h
      _ = 1 := ENNReal.ofReal_one

variable {n G m : ℕ} {X : Fin n → ℝ} {B : Bins} {g : ℕ → ℕ}

/-- In a minimizer every reward of a bin is collected. -/
theorem half_value (s : GridSeq B G m g) (hB : GridMinimizer X G B) {d : WalkData}
    {ok : ℝ → Prop} (hd : FineGood d ok)
    (hdn : d.n = n) (hdG : d.G = G) (hh : d.h ≤ (n:ℝ)/G^2*(d.Q:ℝ)^2)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (φ : ℕ) (dir : Bool) {i : ℕ} (hi : i < m) :
    halfBin d φ dir (if dir then g i else g (i+1)) (g (i+1)-g i)
      (gridCum X G (g (i+1)) - gridCum X G (g i)) (sampleTimes n X) =
      d.c^phaseCharged d φ dir (if dir then g i else g (i+1)) (g (i+1)-g i)
        (((gridCum X G (g (i+1)) - gridCum X G (g i) : ℕ):ℝ)/((g (i+1)-g i:ℕ):ℝ))
            (sampleTimes n X) := by
  have hlt := s.lt i hi
  have hG : 0 < G := hdG ▸ hd.gpos
  have hn : 0 < n := hdn ▸ hd.npos
  have hcount : countIn (stepCell d.G dir (if dir then g i else g (i+1)) 0 (g (i+1)-g i))
      (sampleTimes n X) =
      gridCum X G (g (i+1)) - gridCum X G (g i) := by
    rw [hdG,stepCell_bin G dir hlt.le]
    have := gridCell_count hX G hlt.le
    omega
  unfold halfBin
  split
  · next hφ =>
    have hJ := Nat.div_mul_le_self ((g (i+1)-g i)/2-(φ+d.Q)) d.Q
    refine walk_value hcount ?_ hd.qpos _ _ (by omega) (by omega)
    intro y h1 h2 _
    have hb := bridge_eq (G := G) hX dir hlt (show y ≤ g (i+1)-g i by omega)
    set e := if dir then g i+y else g (i+1)-y with he
    have hQ := hd.qpos
    have he1 : g i + d.Q ≤ e ∧ e + d.Q ≤ g (i+1) := by
      rw [he]; cases dir
      · simp only [Bool.false_eq_true,ite_false]; omega
      · simp only [ite_true]; omega
    have hns := s.no_split hB hn hG hi (e := e) (by omega) (by omega)
    rw [← hb] at hns
    have hq : (0:ℝ) < (g (i+1):ℝ)-g i := sub_pos.mpr (by exact_mod_cast hlt)
    rw [hdG]
    rintro ⟨h3,h4⟩
    refine hns ⟨mul_pos h3 hq,?_⟩
    have h5 : (d.Q:ℝ) ≤ (e:ℝ)-g i := by
      have : ((g i+d.Q:ℕ):ℝ) ≤ e := by exact_mod_cast he1.1
      push_cast at this; linarith
    have h6 : (d.Q:ℝ) ≤ (g (i+1):ℝ)-e := by
      have : ((e+d.Q:ℕ):ℝ) ≤ g (i+1) := by exact_mod_cast he1.2
      push_cast at this; linarith
    have h7 : d.h ≤ (n:ℝ)/G^2*((e:ℝ)-g i)*((g (i+1):ℝ)-e) := by
      refine hh.trans ?_
      rw [show (d.Q:ℝ)^2 = d.Q*d.Q from sq _,← mul_assoc]
      have h8 : (0:ℝ) ≤ d.Q := Nat.cast_nonneg _
      have h9 : (0:ℝ) ≤ (n:ℝ)/G^2 := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left h5 h9) h6 h8 (mul_nonneg h9 (h8.trans h5))
    rw [show ((e:ℝ)-g i)+((g (i+1):ℝ)-e) = (g (i+1):ℝ)-g i by ring]
    exact mul_lt_mul_of_pos_right (h4.trans_le h7) hq
  · next hφ =>
    have h0 : (g (i+1)-g i)/2-(φ+d.Q) = 0 := by omega
    unfold phaseCharged
    rw [h0,Nat.zero_div]
    simp

/-- The height of a bin in counts per cell. -/
def binHeight (X : Fin n → ℝ) (G : ℕ) (g : ℕ → ℕ) (i : ℕ) : ℝ :=
  ((gridCum X G (g (i+1)) - gridCum X G (g i) : ℕ):ℝ)/((g (i+1)-g i:ℕ):ℝ)

theorem fine_value (s : GridSeq B G m g) (hB : GridMinimizer X G B) {d : WalkData}
    {ok : ℝ → Prop} (hd : FineGood d ok) (hdn : d.n = n) (hdG : d.G = G)
    (hh : d.h ≤ (n:ℝ)/G^2*(d.Q:ℝ)^2) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (φ : ℕ) (dir : Bool) {i : ℕ}
    (hi : i < m) :
    fineBin d ok φ dir (if dir then g i else g (i+1)) (g (i+1)-g i)
      (gridCum X G (g (i+1)) - gridCum X G (g i)) (sampleTimes n X) =
      d.c^(if ok (binHeight X G g i) then phaseCharged d φ dir (if dir then g i else g (i+1))
        (g (i+1)-g i) (binHeight X G g i) (sampleTimes n X) else 0) := by
  have hlt := s.lt i hi
  unfold fineBin
  change (if ok (binHeight X G g i) then _ else _) = _
  split
  · exact half_value s hB hd hdn hdG hh hX φ dir hi
  · rw [pow_zero]
    refine ite_eq_left ?_
    rw [hdG,stepCell_bin G dir hlt.le]
    have := gridCell_count hX G hlt.le
    omega

/-- Charged points in the bins of admissible height, counted from both ends. -/
def fineCharged (d : WalkData) (ok : ℝ → Prop) (X : Fin n → ℝ) (G m : ℕ) (g : ℕ → ℕ)
    (dir : Bool) : ℕ :=
  ∑ i ∈ Finset.range m, if ok (binHeight X G g i) then
    halfCharged d dir (if dir then g i else g (i+1)) (g (i+1)-g i) (binHeight X G g i)
      (sampleTimes n X) else 0

/-- Bound the charged sites on grids of up to n² cells. The grid size enters
the logarithmic envelope through the number of initial states. -/
theorem fine_charged_bound_sq (c Λ : ℝ) (hc : 1 < c) (hΛ : 1 ≤ Λ) : ∃ A : ℝ, 0 < A ∧
    ∀ (d : WalkData) (ok : ℝ → Prop), FineGood d ok →
    d.c = ENNReal.ofReal c → d.h ≤ (d.n:ℝ)/d.G^2*(d.Q:ℝ)^2 → d.G ≤ d.n^2 → ∀ K : ℕ, d.G ≤ d.Q*2^K →
    28*(√((d.n:ℝ)/d.G)/d.G)*(√(d.Q:ℝ)*d.Q*d.Q) ≤ Λ →
    ∃ Z : (Fin d.n → ℝ) → ℝ, Integrable Z (iidLaw linearLaw d.n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw linearLaw d.n ≤ A*d.Q*(1+log d.n) ∧
      ∀ᵐ X ∂iidLaw linearLaw d.n, ∀ B, GridMinimizer X d.G B → Strict X B → ∀ m g,
          GridSeq B d.G m g → ∀ dir,
        (fineCharged d ok X d.G m g dir:ℝ) ≤ Z X +
          A*d.Q*(m + (∑ j ∈ Finset.range (m-1), lvl d.Q K (g j) (g (j+2)) : ℕ)) := by
  obtain ⟨κ,hκ,hκ1,hlow⟩ := fineStep_bounded Λ hΛ
  obtain ⟨D,hD,henv⟩ := log_envelope
  have hlc : 0 < log c := log_pos hc
  have hlκ : 0 ≤ -log κ := by linarith [log_nonpos hκ.le hκ1]
  have hlD : 0 ≤ log (4*D) := log_nonneg (by linarith)
  let E := 2*(4+log (4*D))+(3-log κ)
  have hE : 0 < E := by unfold E; linarith
  refine ⟨E/log c,by positivity,?_⟩
  intro d ok hd hdc hh hGn K hK hb
  have hn1 : (1:ℝ) ≤ d.n := by exact_mod_cast hd.npos
  let M : ℝ := ((d.G+1)*(d.n+1) : ℕ)
  have hM : 1 ≤ M := by unfold M; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hZ (φ : ℕ) (dir : Bool) : ∃ Z : (Fin d.n → ℝ) → ℝ, Integrable Z (iidLaw linearLaw d.n) ∧
      (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw linearLaw d.n ≤ (4+log (4*D))*(1+log d.n) ∧
      ∀ᵐ X ∂iidLaw linearLaw d.n, ∀ t : ℝ, ENNReal.ofReal (exp t) ≤
        chainTotal (fineStep d ok φ dir ((d.n:ℝ)/d.G^2) κ K) d.G d.n (sampleTimes d.n X) → t ≤
            Z X := by
    obtain ⟨ω,hω,hbd⟩ := hlow d ok hd φ K dir hK hb
    obtain ⟨Z,h1,h2,h3,h4⟩ := henv d.n hd.npos _ M (chainTotal_measurable hbd) hM
      ((chainTotal_mean hbd fun Q _ _ => hω _ _).trans (by unfold M; rw [ENNReal.ofReal_natCast]))
    refine ⟨Z,h1,h2,h3.trans ?_,h4⟩
    have h5 : D*√(d.n:ℝ)*M ≤ 4*D*(d.n:ℝ)^4 := by
      have h6 : √(d.n:ℝ) ≤ d.n := by
        rw [sqrt_le_left (by positivity)]; nlinarith
      have h7 : M ≤ 4*(d.n:ℝ)^3 := by
        have : (d.G:ℝ) ≤ (d.n:ℝ)^2 := by exact_mod_cast hGn
        unfold M
        push_cast
        have hG : (d.G:ℝ)+1 ≤ 2*(d.n:ℝ)^2 := by nlinarith
        calc _ ≤ (2*(d.n:ℝ)^2)*(2*d.n) := by gcongr; linarith
          _ = _ := by ring
      calc _ ≤ D*d.n*(4*(d.n:ℝ)^3) := by gcongr
        _ = _ := by ring
    have h8 := log_le_log (by positivity) h5
    have h9 : log (4*D*(d.n:ℝ)^4) = log (4*D)+4*log d.n := by
      rw [log_mul (by positivity) (by positivity),log_pow]; norm_num
    have h10 := log_nonneg hn1
    rw [h9] at h8
    nlinarith [mul_nonneg hlD h10]
  choose Z hZi hZ0 hZm hZa using hZ
  refine ⟨fun X => (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X))/log c,
    (integrable_finsetSum _ fun φ _ => (hZi φ true).add (hZi φ false)).div_const _,
        fun X => div_nonneg (Finset.sum_nonneg fun φ _ =>
      add_nonneg (hZ0 φ true X) (hZ0 φ false X)) hlc.le,?_,?_⟩
  · rw [integral_div,integral_finsetSum (f := fun φ X => Z φ true X + Z φ false X) _ fun φ _ =>
        (hZi φ true).add (hZi φ false)]
    rw [div_le_iff₀ hlc]
    have h1 (φ) : ∫ X, (Z φ true X + Z φ false X) ∂iidLaw linearLaw d.n ≤
        2*(4+log (4*D))*(1+log d.n) := by
      rw [integral_add (hZi φ true) (hZi φ false)]
      linarith [hZm φ true,hZm φ false]
    have h10 := log_nonneg hn1
    calc _ ≤ ∑ _ ∈ Finset.range d.Q, 2*(4+log (4*D))*(1+log d.n) :=
          Finset.sum_le_sum fun φ _ => h1 φ
      _ = d.Q*(2*(4+log (4*D))*(1+log d.n)) := by simp
      _ ≤ d.Q*(E*(1+log d.n)) := by
        have : 2*(4+log (4*D)) ≤ E := by unfold E; linarith
        gcongr
      _ = _ := by field_simp
  · have hall := ae_all_iff.mpr fun φ => ae_all_iff.mpr fun dir => hZa φ dir
    have hint : ∀ᵐ X ∂iidLaw linearLaw d.n, ∀ i, X i ∈ Ioo (0:ℝ) 1 := linearLaw_pi_interior d.n
    filter_upwards [hint,hall] with X hX hXZ B hB hs m g s dir
    set S := ∑ j ∈ Finset.range (m-1), lvl d.Q K (g j) (g (j+2))
    let v (i : ℕ) : ℝ := ((gridCum X d.G (g (i+1)) - gridCum X d.G (g i) : ℕ):ℝ)/((g (i+1)-g i:ℕ):ℝ)
    let A (φ : ℕ) : ℕ := ∑ i ∈ Finset.range m, if ok (v i) then
      phaseCharged d φ dir (if dir then g i else g (i+1)) (g (i+1)-g i) (v i) (sampleTimes d.n X)
          else 0
    have hphase (φ : ℕ) : (A φ:ℝ)*log c ≤ Z φ true X + Z φ false X + (3-log κ)*(m+S) := by
      let p (i : ℕ) : ℕ × ℕ := (g i,gridCum X d.G (g i))
      have h := chain_le_total (c := fineStep d ok φ dir ((d.n:ℝ)/d.G^2) κ K) (n := d.n) (p := p)
        (s.pos hd.gpos) s.le (by simp only [p]; rw [s.zero,gridCum_zero hX]) s.last
            (fun i hi => s.lt i hi)
        (gridCum_le X d.G _) (by
          intro i hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr ?_,Finset.mem_range.mpr ?_⟩,
            s.lt (i+1) (by omega),?_⟩
          · have := s.le_of_le hi le_rfl
            rw [s.last] at this
            exact Nat.lt_succ_iff.mpr this
          · exact Nat.lt_succ_iff.mpr (gridCum_le X d.G _)
          · exact strict_mergeable s hs hd.npos hd.gpos hi) (sampleTimes d.n X)
      have h1 : ∏ j ∈ Finset.range m, (fineStep d ok φ dir ((d.n:ℝ)/d.G^2) κ K).bin (p j) (p (j+1))
          (sampleTimes d.n X) = ENNReal.ofReal (c^(A φ)) := by
        rw [ENNReal.ofReal_pow (by linarith),← hdc,← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        change (if gridCum X d.G (g j) ≤ gridCum X d.G (g (j+1)) then _ else 0) = _
        rw [ite_eq_left (gridCum_mono X d.G (s.lt j hj').le)]
        exact fine_value s hB hd rfl rfl hh hX φ dir hj'
      have h2 : ∏ j ∈ Finset.range (m-1), (fineStep d ok φ dir ((d.n:ℝ)/d.G^2) κ K).weight (p j)
          (p (j+1)) (p (j+2)) =
          ENNReal.ofReal (κ^(m-1)*(1/16:ℝ)^S) := by
        change ∏ j ∈ Finset.range (m-1), ENNReal.ofReal (κ*(1/16:ℝ)^(lvl d.Q K (g j) (g (j+2)))) = _
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),Finset.prod_mul_distrib,
          Finset.prod_const,Finset.card_range,Finset.prod_pow_eq_pow_sum]
      rw [h1,h2,← ENNReal.ofReal_mul (by positivity)] at h
      have hpos : 0 < κ^(m-1)*(1/16:ℝ)^S*c^(A φ) := by positivity
      rw [← exp_log hpos] at h
      have h3 := hXZ φ dir _ h
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,
          log_pow,
        log_pow,one_div,log_inv] at h3
      have h4 : log 16 ≤ 3 := by
        rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
        have := log_two_lt_d9
        push_cast
        linarith
      have h5 : ((m-1:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      have h6 : (0:ℝ) ≤ S := Nat.cast_nonneg _
      have h7 := mul_le_mul_of_nonneg_left h4 h6
      have h8 := mul_le_mul_of_nonneg_right h5 hlκ
      have h9 : Z φ dir X ≤ Z φ true X + Z φ false X := by
        have := hZ0 φ true X; have := hZ0 φ false X
        cases dir <;> linarith
      have h10 : 0 ≤ (-log κ)*S := mul_nonneg hlκ h6
      have h11 : (0:ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith
    have hle : fineCharged d ok X d.G m g dir ≤ ∑ φ ∈ Finset.range d.Q, A φ := by
      unfold fineCharged A
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      change (if ok (v i) then _ else 0) ≤ ∑ φ ∈ Finset.range d.Q, if ok (v i) then _ else 0
      split
      · exact halfCharged_le hd.qpos _ _ _ _ _
      · simp
    have hle' : (fineCharged d ok X d.G m g dir:ℝ) ≤ ∑ φ ∈ Finset.range d.Q, (A φ:ℝ) := by
        exact_mod_cast hle
    have hsum : (∑ φ ∈ Finset.range d.Q, (A φ:ℝ))*log c ≤
        ∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X) + d.Q*((3-log κ)*(m+S)) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun φ _ => hphase φ).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]; simp
    have h12 : (d.Q:ℝ)*((3-log κ)*(m+S)) ≤ E*d.Q*(m+S) := by
      have : 3-log κ ≤ E := by unfold E; linarith
      calc _ = (3-log κ)*(d.Q*((m:ℝ)+S)) := by ring
        _ ≤ E*(d.Q*((m:ℝ)+S)) := by gcongr
        _ = _ := by ring
    refine hle'.trans ?_
    have e : (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X))/log c + E/log c*d.Q*(m+S) =
        (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X) + E*d.Q*(m+S))/log c := by
      field_simp
    change _ ≤ (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X))/log c + E/log c*d.Q*(m+S)
    rw [e,le_div_iff₀ hlc]
    linarith

/-- The original grid range, for callers with G ≤ n. -/
theorem fine_charged_bound (c Λ : ℝ) (hc : 1 < c) (hΛ : 1 ≤ Λ) : ∃ A : ℝ, 0 < A ∧
    ∀ (d : WalkData) (ok : ℝ → Prop), FineGood d ok →
    d.c = ENNReal.ofReal c → d.h ≤ (d.n:ℝ)/d.G^2*(d.Q:ℝ)^2 → d.G ≤ d.n → ∀ K : ℕ, d.G ≤ d.Q*2^K →
    28*(√((d.n:ℝ)/d.G)/d.G)*(√(d.Q:ℝ)*d.Q*d.Q) ≤ Λ →
    ∃ Z : (Fin d.n → ℝ) → ℝ, Integrable Z (iidLaw linearLaw d.n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw linearLaw d.n ≤ A*d.Q*(1+log d.n) ∧
      ∀ᵐ X ∂iidLaw linearLaw d.n, ∀ B, GridMinimizer X d.G B → Strict X B → ∀ m g,
          GridSeq B d.G m g → ∀ dir,
        (fineCharged d ok X d.G m g dir:ℝ) ≤ Z X +
          A*d.Q*(m + (∑ j ∈ Finset.range (m-1), lvl d.Q K (g j) (g (j+2)) : ℕ)) := by
  obtain ⟨A,hA,h⟩ := fine_charged_bound_sq c Λ hc hΛ
  refine ⟨A,hA,?_⟩
  intro d ok hd hdc hh hGn
  exact h d ok hd hdc hh (hGn.trans (Nat.le_self_pow (by decide) d.n))

end OracleCount.GridFine
