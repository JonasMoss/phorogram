module

public import PhiFinite.ClusterWalk
import Mathlib.Tactic

/-! # A walk that stays nonnegative rarely comes back

`stay_near`: a walk stays nonnegative for J steps, and at some time in [I, 2I) it is at most H. The
probability is at most K(1+y)/√J · (1+H)/√I. The proof stops the walk at the first such time.
`stay_return` is the sum over the blocks [I, 2I), for a height that grows with the time. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (sig sig_le)

theorem stay_near : ∃ K : ℝ, 0 < K ∧ ∀ (J I : ℕ) (μ y H : ℝ), 1 ≤ I → 4*I ≤ J → |μ| * √J ≤ 1 →
    0 ≤ y → 0 ≤ H →
    gaussLaw.real {g | g ∈ Up μ y J ∧ ∃ i, I ≤ i ∧ i < 2*I ∧ y + PhiFinite.drift μ g i ≤ H} ≤
      K*(1+y)/√J * ((1+H)/√I) := by
  obtain ⟨K, hK, hjoin⟩ := stay_join
  obtain ⟨K', hK', hside⟩ := stay_side
  refine ⟨2*K*K', by positivity, fun J I μ y H hI hIJ hμ hy hH => ?_⟩
  have hJ : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hI0 : (0:ℝ) < I := by exact_mod_cast hI
  have hr : 0 < √(J:ℝ) := Real.sqrt_pos.mpr hJ
  let φ (i : ℕ) (g : ℕ → ℝ) : ℝ := y + PhiFinite.drift μ g i
  have hφ (i j : ℕ) (hij : i ≤ j) : Measurable[sig (Iio j)] (φ i) :=
    (measurable_const_add y).comp (sig_drift μ fun l (h : l < i) => mem_Iio.2 (by omega))
  let A (i : ℕ) : Set (ℕ → ℝ) := Up μ y i ∩ ({g | φ i g ≤ H} ∩ ⋂ l ∈ Finset.Ico I i, {g | H < φ l g})
  have hA (i : ℕ) : MeasurableSet[sig (Iio i)] (A i) := by
    refine MeasurableSet.inter (Up_sig μ y fun _ h => h) (MeasurableSet.inter
      (hφ i i le_rfl measurableSet_Iic) (Finset.measurableSet_biInter _ fun l hl => ?_))
    exact hφ l i (Finset.mem_Ico.1 hl).2.le measurableSet_Ioi
  have hA' (i : ℕ) : MeasurableSet (A i) := sig_le _ _ (hA i)
  have hdis : (↑(Finset.Ico I (2*I)) : Set ℕ).PairwiseDisjoint A := by
    have key (i j : ℕ) (hi : I ≤ i) (h : i < j) : Disjoint (A i) (A j) := by
      rw [Set.disjoint_left]
      intro g h1 h2
      have h3 : H < φ i g := by
        have := h2.2.2; simp only [mem_iInter] at this
        exact this i (Finset.mem_Ico.2 ⟨hi, h⟩)
      exact absurd h1.2.1 (not_le.2 h3)
    intro i hi j hj hij
    have hi' := Finset.mem_Ico.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_Ico.1 (Finset.mem_coe.1 hj)
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j hi'.1 h
    · exact (key j i hj'.1 h).symm
  have hsub : {g | g ∈ Up μ y J ∧ ∃ i, I ≤ i ∧ i < 2*I ∧ y + PhiFinite.drift μ g i ≤ H} ⊆
      ⋃ i ∈ Finset.Ico I (2*I), {g | g ∈ A i ∧ (fun l => g (i+l)) ∈ Up μ (φ i g) (J-i)} := by
    rintro g ⟨h1, h2⟩
    classical
    have h3 := Nat.find_spec h2
    set i := Nat.find h2 with hi
    simp only [mem_iUnion]
    refine ⟨i, Finset.mem_Ico.2 ⟨h3.1, h3.2.1⟩, ⟨Up_mono le_rfl (by omega) h1, h3.2.2, ?_⟩, ?_⟩
    · simp only [mem_iInter]
      intro l hl
      have hl' := Finset.mem_Ico.1 hl
      by_contra h4
      exact Nat.find_min h2 hl'.2 ⟨hl'.1, by omega, not_lt.1 h4⟩
    · refine mem_Up.2 fun j h4 h5 => ?_
      have h6 := mem_Up.1 h1 (i+j) (by omega) (by omega)
      rw [drift_add] at h6
      simp only [φ]; linarith
  have one (i : ℕ) (hi : i ∈ Finset.Ico I (2*I)) :
      gaussLaw {g | g ∈ A i ∧ (fun l => g (i+l)) ∈ Up μ (φ i g) (J-i)} ≤
        ENNReal.ofReal (2*K*(1+H)/√J) * gaussLaw (A i) := by
    have hi' := Finset.mem_Ico.1 hi
    have s1 : √(((J-i:ℕ):ℝ)) ≤ √J := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le _ _)
    have s2 : √(J:ℝ)/2 ≤ √((J-i:ℕ):ℝ) := by
      have h3 : (J:ℝ) ≤ 4*((J-i:ℕ):ℝ) := by exact_mod_cast (by omega : J ≤ 4*(J-i))
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, Real.sq_sqrt J.cast_nonneg]; linarith
    have s3 : 0 < √((J-i:ℕ):ℝ) := lt_of_lt_of_le (by positivity) s2
    refine (hjoin i (J-i) μ (A i) (φ i) (by omega)
      ((mul_le_mul_of_nonneg_left s1 (abs_nonneg μ)).trans hμ) (hA i) (hφ i i le_rfl)
      fun g hg => mem_Up.1 hg.1 i (by omega) le_rfl).trans ?_
    rw [← setLIntegral_const]
    refine setLIntegral_mono' (hA' i) fun g hg => ENNReal.ofReal_le_ofReal ?_
    have h9 : φ i g ≤ H := hg.2.1
    have h10 : 0 ≤ φ i g := mem_Up.1 hg.1 i (by omega) le_rfl
    calc K*(1+φ i g)/√((J-i:ℕ):ℝ) ≤ K*(1+H)/(√J/2) := by gcongr
      _ = _ := by field_simp
  have tot : gaussLaw {g | g ∈ Up μ y J ∧ ∃ i, I ≤ i ∧ i < 2*I ∧ y + PhiFinite.drift μ g i ≤ H} ≤
      ENNReal.ofReal (2*K*(1+H)/√J) * ENNReal.ofReal (K'*(1+y)/√I) := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum one).trans ?_))
    rw [← Finset.mul_sum, ← measure_biUnion_finset hdis fun i _ => hA' i]
    refine mul_le_mul' le_rfl ?_
    have h3 : ⋃ i ∈ Finset.Ico I (2*I), A i ⊆ Up μ y I := by
      intro g hg
      simp only [mem_iUnion] at hg
      obtain ⟨i, hi, hg⟩ := hg
      exact Up_mono le_rfl (Finset.mem_Ico.1 hi).1 hg.1
    refine (measure_mono h3).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (hside I μ y hI ?_ hy)
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : I ≤ J)))
      (abs_nonneg μ)).trans hμ
  rw [← ENNReal.ofReal_mul (by positivity)] at tot
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) tot).trans (le_of_eq ?_)
  field_simp

/-- Geometric sums that are controlled by the last term. -/
theorem root_sum (n : ℕ) : ∑ r ∈ Finset.range (n+1), √((2:ℝ)^r) ≤ 4*√((2:ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : 4*√((2:ℝ)^n) ≤ 3*√((2:ℝ)^(n+1)) := by
      rw [pow_succ, Real.sqrt_mul (by positivity)]
      have h2 : (4:ℝ)/3 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      nlinarith [Real.sqrt_nonneg ((2:ℝ)^n)]
    linarith

/-- The ratio of the blocks in the noise term. -/
def qq : ℝ := (2:ℝ)^(-(1/8):ℝ)
theorem qq_pos : 0 < qq := by unfold qq; positivity
theorem qq_lt : qq < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem block_height {I i : ℕ} (hI : 1 ≤ I) (h : i < 2*I) :
    (i:ℝ)^(3/8:ℝ)/√I ≤ 2*(I:ℝ)^(-(1/8):ℝ) := by
  have hI0 : (0:ℝ) < I := by exact_mod_cast hI
  have h1 : (i:ℝ)^(3/8:ℝ) ≤ 2*(I:ℝ)^(3/8:ℝ) := by
    calc (i:ℝ)^(3/8:ℝ) ≤ (2*I:ℝ)^(3/8:ℝ) := by
          refine Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h.le) (by norm_num)
      _ = (2:ℝ)^(3/8:ℝ) * (I:ℝ)^(3/8:ℝ) := Real.mul_rpow (by norm_num) hI0.le
      _ ≤ _ := by
          gcongr
          calc (2:ℝ)^(3/8:ℝ) ≤ (2:ℝ)^(1:ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  rw [div_le_iff₀ (Real.sqrt_pos.2 hI0), Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hI0]
  convert h1 using 3; norm_num

theorem block_power (J₀ r : ℕ) :
    ((2^r*J₀:ℕ):ℝ)^(-(1/8):ℝ) = qq^r*(J₀:ℝ)^(-(1/8):ℝ) := by
  push_cast
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), qq, ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    mul_comm (r:ℝ)]

/-- **The walk rarely comes back**, under a height that grows with the time. -/
theorem stay_return : ∃ K : ℝ, 0 < K ∧ ∀ (J J₀ n : ℕ) (μ y a b c : ℝ), 1 ≤ J₀ → 4*n ≤ J →
    |μ| * √J ≤ 1 → 0 ≤ y → 0 ≤ a → 0 ≤ b → 0 ≤ c →
    gaussLaw.real {g | g ∈ Up μ y J ∧ ∃ i, J₀ ≤ i ∧ i ≤ n ∧
      y + PhiFinite.drift μ g i ≤ a + b*(i:ℝ)^(3/8:ℝ) + c*i} ≤
      K*(1+y)/√J * ((1+a)/√J₀ + b*(J₀:ℝ)^(-(1/8):ℝ) + c*√n) := by
  obtain ⟨K, hK, h⟩ := stay_near
  have q1 := qq_pos
  have q2 := qq_lt
  have hq : 0 < 1-qq := by linarith
  refine ⟨K*(4+2/(1-qq)+8), by positivity, fun J J₀ n μ y a b c hJ₀ hn hμ hy ha hb hc => ?_⟩
  rcases lt_or_ge n J₀ with hnJ | hnJ
  · have : {g | g ∈ Up μ y J ∧ ∃ i, J₀ ≤ i ∧ i ≤ n ∧
        y + PhiFinite.drift μ g i ≤ a + b*(i:ℝ)^(3/8:ℝ) + c*i} = ∅ := by
      ext g; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨-, i, h1, h2, -⟩; omega
    rw [this, measureReal_empty]; positivity
  have hJ₀0 : (0:ℝ) < J₀ := by exact_mod_cast hJ₀
  -- the blocks
  let R := Nat.log 2 (n/J₀)
  have hR : 2^R*J₀ ≤ n := by
    have h1 : 2^R ≤ n/J₀ := Nat.pow_log_le_self 2 (Nat.div_pos hnJ hJ₀).ne'
    exact (Nat.mul_le_mul_right _ h1).trans (Nat.div_mul_le_self _ _)
  let E (r : ℕ) : Set (ℕ → ℝ) := {g | g ∈ Up μ y J ∧ ∃ i, 2^r*J₀ ≤ i ∧ i < 2*(2^r*J₀) ∧
    y + PhiFinite.drift μ g i ≤ a + b*(2*((2^r*J₀:ℕ):ℝ)^(-(1/8):ℝ)*√((2^r*J₀:ℕ):ℝ)) +
      c*(2*(2^r*J₀:ℕ))}
  have hsub : {g | g ∈ Up μ y J ∧ ∃ i, J₀ ≤ i ∧ i ≤ n ∧
      y + PhiFinite.drift μ g i ≤ a + b*(i:ℝ)^(3/8:ℝ) + c*i} ⊆
        ⋃ r ∈ Finset.range (R+1), E r := by
    rintro g ⟨h1, i, h2, h3, h4⟩
    simp only [mem_iUnion]
    have hiJ : 0 < i/J₀ := Nat.div_pos h2 hJ₀
    refine ⟨Nat.log 2 (i/J₀), Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.log_mono_right (Nat.div_le_div_right h3))), h1, i, ?_, ?_, ?_⟩
    · exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hiJ.ne')).trans (Nat.div_mul_le_self _ _)
    · have h5 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (i/J₀)
      rw [Nat.div_lt_iff_lt_mul hJ₀] at h5
      rw [← mul_assoc, ← pow_succ']; exact h5
    · have h5 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (i/J₀)
      rw [Nat.div_lt_iff_lt_mul hJ₀] at h5
      have h6 : i < 2*(2^(Nat.log 2 (i/J₀))*J₀) := by rw [← mul_assoc, ← pow_succ']; exact h5
      have hpos : 1 ≤ 2^(Nat.log 2 (i/J₀))*J₀ := Nat.mul_pos (by positivity) hJ₀
      have h7 := block_height hpos h6
      rw [div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hpos))] at h7
      have h8 : (i:ℝ) ≤ 2*(2^(Nat.log 2 (i/J₀))*J₀:ℕ) := by exact_mod_cast h6.le
      refine h4.trans ?_
      gcongr
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have one (r : ℕ) (hr : r ∈ Finset.range (R+1)) : gaussLaw.real (E r) ≤
      K*(1+y)/√J * ((1+a)/√J₀*(1/√2)^r + 2*b*(J₀:ℝ)^(-(1/8):ℝ)*qq^r + 2*c*(√J₀*√((2:ℝ)^r))) := by
    have hr' : 2^r*J₀ ≤ n := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)))).trans hR
    have hpos : 1 ≤ 2^r*J₀ := Nat.mul_pos (by positivity) hJ₀
    have hp : (0:ℝ) < (2^r*J₀:ℕ) := by exact_mod_cast hpos
    have hs := Real.sqrt_pos.2 hp
    refine (h J (2^r*J₀) μ y _ hpos (by omega) hμ hy (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
    have e1 : √((2^r*J₀:ℕ):ℝ) = √((2:ℝ)^r)*√J₀ := by
      push_cast; exact Real.sqrt_mul (by positivity) _
    have e2 : √((2:ℝ)^r) = (√2)^r := (Real.sqrt_eq_iff_mul_self_eq (by positivity)
      (by positivity)).2 (by rw [← mul_pow, Real.mul_self_sqrt (by norm_num)])
    have e3 : ((2^r*J₀:ℕ):ℝ) = √((2^r*J₀:ℕ):ℝ)*√((2^r*J₀:ℕ):ℝ) := (Real.mul_self_sqrt hp.le).symm
    have e4 := block_power J₀ r
    rw [e4]
    have e5 : (1+(a + b*(2*(qq^r*(J₀:ℝ)^(-(1/8):ℝ))*√((2^r*J₀:ℕ):ℝ)) +
        c*(2*((2^r*J₀:ℕ):ℝ))))/√((2^r*J₀:ℕ):ℝ) = (1+a)/√((2^r*J₀:ℕ):ℝ) +
          2*b*(J₀:ℝ)^(-(1/8):ℝ)*qq^r + 2*c*√((2^r*J₀:ℕ):ℝ) := by
      have : c*(2*((2^r*J₀:ℕ):ℝ))/√((2^r*J₀:ℕ):ℝ) = 2*c*√((2^r*J₀:ℕ):ℝ) := by
        rw [div_eq_iff hs.ne']
        conv_lhs => rw [e3]
        ring
      rw [add_div, add_div, add_div, this, add_div]
      field_simp; ring
    rw [e5, e1]
    have hJs : 0 < √(J₀:ℝ) := Real.sqrt_pos.2 hJ₀0
    congr 1
    · congr 1
      rw [e2, one_div, inv_pow]
      field_simp
    · ring
  refine (Finset.sum_le_sum one).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have g1 : ∑ r ∈ Finset.range (R+1), (1/√2:ℝ)^r ≤ 4 := by
    have h2 : (4:ℝ)/3 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h3 : 1/√2 ≤ (3:ℝ)/4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    refine (Summable.sum_le_tsum _ (fun _ _ => by positivity)
      (summable_geometric_of_lt_one (by positivity) (by linarith))).trans ?_
    rw [tsum_geometric_of_lt_one (by positivity) (by linarith)]
    calc (1-1/√2)⁻¹ ≤ (1/4:ℝ)⁻¹ := by gcongr; linarith
      _ = 4 := by norm_num
  have g2 : ∑ r ∈ Finset.range (R+1), qq^r ≤ 1/(1-qq) := by
    refine (Summable.sum_le_tsum _ (fun _ _ => by positivity)
      (summable_geometric_of_lt_one q1.le q2)).trans ?_
    rw [tsum_geometric_of_lt_one q1.le q2, one_div]
  have g3 : √J₀ * ∑ r ∈ Finset.range (R+1), √((2:ℝ)^r) ≤ 4*√n := by
    have h1 : √J₀*√((2:ℝ)^R) ≤ √n := by
      rw [← Real.sqrt_mul hJ₀0.le]
      refine Real.sqrt_le_sqrt ?_
      have : ((2^R*J₀:ℕ):ℝ) ≤ n := by exact_mod_cast hR
      push_cast at this; linarith
    have := mul_le_mul_of_nonneg_left (root_sum R) (Real.sqrt_nonneg (J₀:ℝ))
    linarith
  have p1 : 0 ≤ (1+a)/√J₀ := by positivity
  have p2 : 0 ≤ b*(J₀:ℝ)^(-(1/8):ℝ) := by positivity
  have p3 : 0 ≤ c*√n := by positivity
  have p4 : 0 ≤ 2/(1-qq) := by positivity
  have t1 := mul_le_mul_of_nonneg_left g1 p1
  have t2 := mul_le_mul_of_nonneg_left g2 (by positivity : 0 ≤ 2*b*(J₀:ℝ)^(-(1/8):ℝ))
  have t3 := mul_le_mul_of_nonneg_left g3 (by positivity : 0 ≤ 2*c)
  have t4 : 2*b*(J₀:ℝ)^(-(1/8):ℝ)*(1/(1-qq)) = b*(J₀:ℝ)^(-(1/8):ℝ)*(2/(1-qq)) := by ring
  rw [t4] at t2
  have t5 : (1+a)/√J₀*4 + b*(J₀:ℝ)^(-(1/8):ℝ)*(2/(1-qq)) + 2*c*(4*√n) ≤
      (4+2/(1-qq)+8)*((1+a)/√J₀ + b*(J₀:ℝ)^(-(1/8):ℝ) + c*√n) := by
    nlinarith [mul_nonneg p4 p1, mul_nonneg p4 p3]
  calc _ ≤ K*(1+y)/√J * ((4+2/(1-qq)+8)*((1+a)/√J₀ + b*(J₀:ℝ)^(-(1/8):ℝ) + c*√n)) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ t5) (by positivity)
        linarith
    _ = _ := by ring

end OracleCount.MenuSharp
