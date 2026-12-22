module

public import GridCounts.ChargedBins

/-! Pathwise: in a minimizer no split is profitable, so all rewards are
collected. Summed over the phases this bounds the number of charged points. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n G m : ℕ} {X : Fin n → ℝ} {B : Bins} {g : ℕ → ℕ}

/-- The bridge of a bin in terms of cumulative counts. -/
theorem bridge_eq (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (dir : Bool) {a b y : ℕ} (hab : a < b) (hy : y ≤ b-a) :
    let e := if dir then a+y else b-y
    bridge dir ((((gridCum X G b - gridCum X G a : ℕ):ℝ))/((b-a:ℕ):ℝ)) y
      (countIn (stepCell G dir (if dir then a else b) 0 y) (sampleTimes n X)) * ((b:ℝ)-a) =
      ((gridCum X G b:ℝ)-gridCum X G e)*((e:ℝ)-a) - ((gridCum X G e:ℝ)-gridCum X G a)*((b:ℝ)-e) := by
  intro e
  have hq : (0:ℝ) < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hab)
  have hm := gridCum_mono X G hab.le
  rw [Nat.cast_sub hm,Nat.cast_sub hab.le]
  cases dir
  · have he : e = b-y := rfl
    have h1 := gridCell_count hX G (show b-y ≤ b by omega)
    have h2 : countIn (stepCell G false b 0 y) (sampleTimes n X) = countIn (gridCell G (b-y) b) (sampleTimes n X) := rfl
    have h3 : (gridCum X G (b-y):ℝ) + countIn (gridCell G (b-y) b) (sampleTimes n X) = gridCum X G b := by
      exact_mod_cast h1
    simp only [Bool.false_eq_true,ite_false,bridge]
    rw [h2,he,Nat.cast_sub (by omega : y ≤ b)]
    have h4 : (countIn (gridCell G (b-y) b) (sampleTimes n X):ℝ) = gridCum X G b - gridCum X G (b-y) := by linarith
    rw [h4]
    field_simp
    ring
  · have he : e = a+y := rfl
    have h1 := gridCell_count hX G (show a ≤ a+y by omega)
    have h2 : countIn (stepCell G true a 0 y) (sampleTimes n X) = countIn (gridCell G a (a+y)) (sampleTimes n X) := rfl
    have h3 : (gridCum X G a:ℝ) + countIn (gridCell G a (a+y)) (sampleTimes n X) = gridCum X G (a+y) := by
      exact_mod_cast h1
    simp only [ite_true,bridge]
    rw [h2,he]
    have h4 : (countIn (gridCell G a (a+y)) (sampleTimes n X):ℝ) = gridCum X G (a+y) - gridCum X G a := by linarith
    rw [h4]
    push_cast
    field_simp
    ring

theorem GridSeq.no_split (s : GridSeq B G m g) (hB : GridMinimizer X G B) (hn : 0 < n) (hG : 0 < G)
    {i e : ℕ} (hi : i < m) (h1 : g i < e) (h2 : e < g (i+1)) :
    ¬ (0 < ((gridCum X G (g (i+1)):ℝ)-gridCum X G e)*((e:ℝ)-g i)
        - ((gridCum X G e:ℝ)-gridCum X G (g i))*((g (i+1):ℝ)-e) ∧
      ((gridCum X G (g (i+1)):ℝ)-gridCum X G e)*((e:ℝ)-g i)
        - ((gridCum X G e:ℝ)-gridCum X G (g i))*((g (i+1):ℝ)-e) <
      (n:ℝ)/G^2*((e:ℝ)-g i)*((g (i+1):ℝ)-e)*(((e:ℝ)-g i)+((g (i+1):ℝ)-e))) := by
  intro hpos
  have hgain := (grid_gain X hn hG h1 h2).1.mpr hpos
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h3 : (g i:ℝ)/G < (e:ℝ)/G := div_lt_div_of_pos_right (by exact_mod_cast h1) hG'
  have h4 : (e:ℝ)/G < (g (i+1):ℝ)/G := div_lt_div_of_pos_right (by exact_mod_cast h2) hG'
  have heG : e ≤ G := by
    have := s.le_of_le (show i+1 ≤ m by omega) le_rfl
    rw [s.last] at this
    omega
  have hb := hB.gridSplitBound (fun _ => id) (s.mem i hi)
  have := hb _ ⟨e,heG,rfl⟩ h3 h4
  linarith

theorem GridSeq.half_value (s : GridSeq B G m g) (hB : GridMinimizer X G B) {d : WalkData} (hd : d.Good)
    (hdn : d.n = n) (hdG : d.G = G) (hh : d.h = (n:ℝ)/G^2*(d.Q:ℝ)^2)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (φ : ℕ) (dir : Bool) {i : ℕ} (hi : i < m) :
    halfBin d φ dir (if dir then g i else g (i+1)) (g (i+1)-g i)
      (gridCum X G (g (i+1)) - gridCum X G (g i)) (sampleTimes n X) =
      d.c^phaseCharged d φ dir (if dir then g i else g (i+1)) (g (i+1)-g i)
        (((gridCum X G (g (i+1)) - gridCum X G (g i) : ℕ):ℝ)/((g (i+1)-g i:ℕ):ℝ)) (sampleTimes n X) := by
  have hlt := s.lt i hi
  have hG : 0 < G := hdG ▸ hd.gpos
  have hn : 0 < n := hdn ▸ hd.npos
  have hcount : countIn (stepCell d.G dir (if dir then g i else g (i+1)) 0 (g (i+1)-g i)) (sampleTimes n X) =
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
      rw [hh,show (d.Q:ℝ)^2 = d.Q*d.Q from sq _,← mul_assoc]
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

/-- All charged points of the bins, counted from both ends. -/
def totalCharged (d : WalkData) (X : Fin n → ℝ) (G m : ℕ) (g : ℕ → ℕ) (dir : Bool) : ℕ :=
  ∑ i ∈ Finset.range m, halfCharged d dir (if dir then g i else g (i+1)) (g (i+1)-g i)
    (((gridCum X G (g (i+1)) - gridCum X G (g i) : ℕ):ℝ)/((g (i+1)-g i:ℕ):ℝ)) (sampleTimes n X)

theorem charged_bound (c : ℝ) (hc : 1 < c) : ∃ A : ℝ, 0 < A ∧ ∀ (d : WalkData), d.Good →
    d.c = ENNReal.ofReal c → d.h = (d.n:ℝ)/d.G^2*(d.Q:ℝ)^2 → d.G ≤ d.n → ∀ K : ℕ, d.G ≤ d.Q*2^K →
    2*(√((d.n:ℝ)/d.G)/d.G)*(√(d.Q:ℝ)*d.Q*d.Q) + 3*√(d.Q:ℝ)/√((d.n:ℝ)/d.G) ≤ 40 →
    ∃ Z : (Fin d.n → ℝ) → ℝ, Integrable Z (iidLaw linearLaw d.n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw linearLaw d.n ≤ A*d.Q*(1+log d.n) ∧
      ∀ᵐ X ∂iidLaw linearLaw d.n, ∀ B, GridMinimizer X d.G B → ∀ m g, GridSeq B d.G m g → ∀ dir,
        (totalCharged d X d.G m g dir:ℝ) ≤ Z X +
          A*d.Q*(m + (∑ j ∈ Finset.range (m-1), lvl d.Q K (g j) (g (j+2)) : ℕ)) := by
  obtain ⟨κ,hκ,hκ1,hlow⟩ := lowerStep_bounded
  obtain ⟨D,hD,henv⟩ := log_envelope
  have hlc : 0 < log c := log_pos hc
  have hlκ : 0 ≤ -log κ := by linarith [log_nonpos hκ.le hκ1]
  have hlD : 0 ≤ log (4*D) := log_nonneg (by linarith)
  let E := 2*(4+log (4*D))+(3-log κ)
  have hE : 0 < E := by unfold E; linarith
  refine ⟨E/log c,by positivity,?_⟩
  intro d hd hdc hh hGn K hK hb
  have hn1 : (1:ℝ) ≤ d.n := by exact_mod_cast hd.npos
  let M : ℝ := ((d.G+1)*(d.n+1) : ℕ)
  have hM : 1 ≤ M := by unfold M; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hZ (φ : ℕ) (dir : Bool) : ∃ Z : (Fin d.n → ℝ) → ℝ, Integrable Z (iidLaw linearLaw d.n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw linearLaw d.n ≤ (4+log (4*D))*(1+log d.n) ∧
      ∀ᵐ X ∂iidLaw linearLaw d.n, ∀ t : ℝ, ENNReal.ofReal (exp t) ≤
        chainTotal (lowerStep d φ dir ((d.n:ℝ)/d.G^2) κ K) d.G d.n (sampleTimes d.n X) → t ≤ Z X := by
    obtain ⟨ω,hω,hbd⟩ := hlow d hd φ K dir hK hb
    obtain ⟨Z,h1,h2,h3,h4⟩ := henv d.n hd.npos _ M (chainTotal_measurable hbd) hM
      ((chainTotal_mean hbd fun Q _ _ => hω _ _).trans (by unfold M; rw [ENNReal.ofReal_natCast]))
    refine ⟨Z,h1,h2,h3.trans ?_,h4⟩
    have h5 : D*√(d.n:ℝ)*M ≤ 4*D*(d.n:ℝ)^3 := by
      have h6 : √(d.n:ℝ) ≤ d.n := by
        rw [sqrt_le_left (by positivity)]; nlinarith
      have h7 : M ≤ 4*(d.n:ℝ)^2 := by
        have : (d.G:ℝ) ≤ d.n := by exact_mod_cast hGn
        unfold M; push_cast; nlinarith
      calc _ ≤ D*d.n*(4*(d.n:ℝ)^2) := by gcongr
        _ = _ := by ring
    have h8 := log_le_log (by positivity) h5
    have h9 : log (4*D*(d.n:ℝ)^3) = log (4*D)+3*log d.n := by
      rw [log_mul (by positivity) (by positivity),log_pow]; norm_num
    have h10 := log_nonneg hn1
    rw [h9] at h8
    nlinarith [mul_nonneg hlD h10]
  choose Z hZi hZ0 hZm hZa using hZ
  refine ⟨fun X => (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X))/log c,
    (integrable_finsetSum _ fun φ _ => (hZi φ true).add (hZi φ false)).div_const _,fun X => div_nonneg (Finset.sum_nonneg fun φ _ =>
      add_nonneg (hZ0 φ true X) (hZ0 φ false X)) hlc.le,?_,?_⟩
  · rw [integral_div,integral_finsetSum (f := fun φ X => Z φ true X + Z φ false X) _ fun φ _ => (hZi φ true).add (hZi φ false)]
    rw [div_le_iff₀ hlc]
    have h1 (φ) : ∫ X, (Z φ true X + Z φ false X) ∂iidLaw linearLaw d.n ≤ 2*(4+log (4*D))*(1+log d.n) := by
      rw [integral_add (hZi φ true) (hZi φ false)]
      linarith [hZm φ true,hZm φ false]
    have h10 := log_nonneg hn1
    calc _ ≤ ∑ _ ∈ Finset.range d.Q, 2*(4+log (4*D))*(1+log d.n) := Finset.sum_le_sum fun φ _ => h1 φ
      _ = d.Q*(2*(4+log (4*D))*(1+log d.n)) := by simp
      _ ≤ d.Q*(E*(1+log d.n)) := by
        have : 2*(4+log (4*D)) ≤ E := by unfold E; linarith
        gcongr
      _ = _ := by field_simp
  · have hall := ae_all_iff.mpr fun φ => ae_all_iff.mpr fun dir => hZa φ dir
    have hint : ∀ᵐ X ∂iidLaw linearLaw d.n, ∀ i, X i ∈ Ioo (0:ℝ) 1 := linearLaw_pi_interior d.n
    filter_upwards [hint,hall] with X hX hXZ B hB m g s dir
    set S := ∑ j ∈ Finset.range (m-1), lvl d.Q K (g j) (g (j+2))
    let v (i : ℕ) : ℝ := ((gridCum X d.G (g (i+1)) - gridCum X d.G (g i) : ℕ):ℝ)/((g (i+1)-g i:ℕ):ℝ)
    let A (φ : ℕ) : ℕ := ∑ i ∈ Finset.range m, phaseCharged d φ dir (if dir then g i else g (i+1))
      (g (i+1)-g i) (v i) (sampleTimes d.n X)
    have hphase (φ : ℕ) : (A φ:ℝ)*log c ≤ Z φ true X + Z φ false X + (3-log κ)*(m+S) := by
      let p (i : ℕ) : ℕ × ℕ := (g i,gridCum X d.G (g i))
      have h := chain_le_total (c := lowerStep d φ dir ((d.n:ℝ)/d.G^2) κ K) (n := d.n) (p := p)
        (s.pos hd.gpos) s.le (by simp only [p]; rw [s.zero,gridCum_zero hX]) s.last (fun i hi => s.lt i hi)
        (gridCum_le X d.G _) (by
          intro i hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,Finset.mem_range.mpr ?_⟩,
            s.lt (i+1) (by omega),?_⟩
          · have := s.le_of_le hi le_rfl
            rw [s.last] at this
            exact Nat.lt_succ_iff.mpr this
          · exact Nat.lt_succ_iff.mpr (gridCum_le X d.G _)
          · exact s.mergeable hB hd.npos hd.gpos hi) (sampleTimes d.n X)
      have h1 : ∏ j ∈ Finset.range m, (lowerStep d φ dir ((d.n:ℝ)/d.G^2) κ K).bin (p j) (p (j+1))
          (sampleTimes d.n X) = ENNReal.ofReal (c^(A φ)) := by
        rw [ENNReal.ofReal_pow (by linarith),← hdc,← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        change (if gridCum X d.G (g j) ≤ gridCum X d.G (g (j+1)) then _ else 0) = _
        rw [ite_eq_left (gridCum_mono X d.G (s.lt j hj').le)]
        exact s.half_value hB hd rfl rfl hh hX φ dir hj'
      have h2 : ∏ j ∈ Finset.range (m-1), (lowerStep d φ dir ((d.n:ℝ)/d.G^2) κ K).weight (p j) (p (j+1)) (p (j+2)) =
          ENNReal.ofReal (κ^(m-1)*(1/16:ℝ)^S) := by
        change ∏ j ∈ Finset.range (m-1), ENNReal.ofReal (κ*(1/16:ℝ)^(lvl d.Q K (g j) (g (j+2)))) = _
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),Finset.prod_mul_distrib,
          Finset.prod_const,Finset.card_range,Finset.prod_pow_eq_pow_sum]
      rw [h1,h2,← ENNReal.ofReal_mul (by positivity)] at h
      have hpos : 0 < κ^(m-1)*(1/16:ℝ)^S*c^(A φ) := by positivity
      rw [← exp_log hpos] at h
      have h3 := hXZ φ dir _ h
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow,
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
    have hle : totalCharged d X d.G m g dir ≤ ∑ φ ∈ Finset.range d.Q, A φ := by
      unfold totalCharged A
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => halfCharged_le hd.qpos _ _ _ _ _
    have hle' : (totalCharged d X d.G m g dir:ℝ) ≤ ∑ φ ∈ Finset.range d.Q, (A φ:ℝ) := by exact_mod_cast hle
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

end OracleCount
