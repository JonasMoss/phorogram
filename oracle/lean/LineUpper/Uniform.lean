module

public import H1Counts.Major

/-! The bound for all partitions of one sample at once, with explicit dependence on the density.
`H1Counts.Bound` has the same statement with a constant that depends on f in an unspecified way.
Here the constant is universal times 1 plus the variation of f. The proof is the same. -/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
open H1Counts (phi share)
variable {f g : ℝ → ℝ}

theorem uniform_majorant :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 →
      ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (iidLaw (densLaw f) n) ∧
        (∫ X, V X ∂iidLaw (densLaw f) n) ≤ C*(1+∫ x in (0:ℝ)..1, |g x|)*T^2 ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ allowed P, PartitionOn allowed P →
          (occupied X P:ℝ) ≤ V X + 24*T*((n:ℝ)*histLoss f X P) := by
  obtain ⟨M, hM, hch⟩ := general_charge
  refine ⟨118*(1+M), by positivity, ?_⟩
  intro f g hD n T hT2 hn
  have := hD.prob
  let TV := ∫ x in (0:ℝ)..1, |g x|
  have hTV : 0 ≤ TV := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => abs_nonneg _
  have hT : 0 < T := by linarith
  have hn0 : 0 < n := by exact_mod_cast (show (0:ℝ) < n by rw [hn]; positivity)
  obtain ⟨d, J, hd, hlast, hlev⟩ := upper_scales hT2 hn
  let μ := iidLaw (densLaw f) n
  let c (p : ℕ) := T/√((2:ℝ)^p)
  have hc0 (p : ℕ) : 0 < c p := by unfold c; positivity
  have hcs (p : ℕ) : c (p+1) ≤ c p := by
    unfold c
    refine div_le_div_of_nonneg_left hT.le (by positivity) (sqrt_le_sqrt ?_)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ p)
  have hr (e k : ℕ) : left e k + width e = right e k := by
    rw [← right_sub_left e k, add_sub_cancel]
  have hK (j k : ℕ) : ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧
      Integrable (fun X => K X ^ 4) μ ∧ (∫ X, K X ^ 4 ∂μ) ≤ M ∧
      ∀ᵐ X ∂μ, j ≤ J → k < 2^(d+j) → ∀ v s l, Starts (times f X) v s l →
        (j = J ∨ HasEnergyOn v (left (d+j) k) (right (d+j) k) 1) →
        ((inWindow s (left (d+j) k) (width (d+j))).card:ℝ) ≤ c j * K X := by
    by_cases h : j ≤ J ∧ k < 2^(d+j)
    · obtain ⟨h1, h2, h3⟩ := hlev j h.1
      obtain ⟨K, k1, k2, k3, k4, k5⟩ := hch f g hD n hn0 (left (d+j) k) (width (d+j))
        (left_nonneg _ _) (width_pos _) (by rw [hr]; exact right_le h.2) h1 h2
      refine ⟨K, k1, k2, k3, k4, ?_⟩
      filter_upwards [k5] with X hX _ _ v s l hs hstop
      refine (hX v s l hs ?_).trans (mul_le_mul_of_nonneg_right h3 (k2 X))
      rcases hstop with hj | hj
      · left; rw [hj]; exact hlast
      · right; rw [hr]; exact hj
    · refine ⟨fun _ => 0, measurable_const, fun _ => le_rfl, by simp, by simpa using hM,
        Eventually.of_forall fun X h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose K kM k0 kI k4 kC using hK
  have kI1 (j k : ℕ) : Integrable (K j k) μ ∧ (∫ X, K j k X ∂μ) ≤ 1+M := by
    have hle (X) : K j k X ≤ 1 + K j k X ^ 4 := by
      have := k0 j k X
      by_cases h : K j k X ≤ 1
      · linarith [show 0 ≤ K j k X ^ 4 by positivity]
      · have h1 := pow_le_pow_right₀ (not_le.mp h).le (show 1 ≤ 4 by norm_num)
        rw [pow_one] at h1; linarith
    have hi := (integrable_const (μ := μ) (1:ℝ)).add (kI j k)
    have h1 : Integrable (K j k) μ := hi.mono' (kM j k).aestronglyMeasurable
      (Eventually.of_forall fun X => by rw [Real.norm_of_nonneg (k0 j k X)]; exact hle X)
    refine ⟨h1, (integral_mono h1 hi hle).trans ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (kI j k), integral_const, probReal_univ, one_smul]
    linarith [k4 j k]
  let S (p q i : ℕ) (X : Fin n → ℝ) := share f d p q (K (p+1) i X)
  have sI (p q i : ℕ) : Integrable (S p q i) μ ∧ (∫ X, S p q i X ∂μ) ≤ (1+M)*rate f d p q := by
    unfold S share rate
    by_cases h : Hard f d p q
    · simp only [ite_eq_left h]
      refine ⟨(kI _ _).div_const _, ?_⟩
      rw [integral_div, mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith [k4 (p+1) i]) (by positivity)
    · simp only [ite_eq_right h, mul_one]
      exact kI1 _ _
  let V (X : Fin n → ℝ) := ∑ k ∈ Finset.range (2^d), T*K 0 k X +
    ∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), c p*(S p q (2*q) X + S p q (2*q+1) X)
  have hI1 (k) : Integrable (fun X => T*K 0 k X) μ := (kI1 0 k).1.const_mul T
  have hI2 (p q) : Integrable (fun X => c p*(S p q (2*q) X + S p q (2*q+1) X)) μ :=
    ((sI p q _).1.add (sI p q _).1).const_mul _
  have hI3 : Integrable (fun X => ∑ k ∈ Finset.range (2^d), T*K 0 k X) μ :=
    integrable_finsetSum _ fun k _ => hI1 k
  have hI4 : Integrable (fun X => ∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)),
      c p*(S p q (2*q) X + S p q (2*q+1) X)) μ :=
    integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hI2 p q
  -- deterministic sums over the tree
  have hone : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) := integrableOn_const (by simp)
  have hgi : IntegrableOn (fun x => |g x|) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hD.int 0 1).abs
  have hmass : ∀ e, ∑ k ∈ Finset.range (2^e), cellInt f (fun _ => 1) e k ≤ 1 := fun e =>
    (cellInt_total hD.cont hone (fun _ => zero_le_one) e).trans (by simp)
  have htree {h : ℝ → ℝ} (hh : IntegrableOn h (Ioc 0 1)) (h0 : ∀ x, 0 ≤ h x) :
      ∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)),
        phi (level' f d p q) * cellInt f h (d+p) q ≤ 12*∫ x in (0:ℝ)..1, h x :=
    (tree_sum (m := cellInt f h) (a := cellMin f) (cellInt_nonneg hD.cont h0) hD.cellMin_nonneg
      (cellInt_split hD.cont hh) (fun _ _ hk => (hD.cellMin_child hk).1)
      (fun _ _ hk => (hD.cellMin_child hk).2) d J).trans
      (mul_le_mul_of_nonneg_left (cellInt_total hD.cont hh h0 d) (by norm_num))
  have hV0 (X) : 0 ≤ V X := by
    refine add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg hT.le (k0 0 k X))
      (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => mul_nonneg (hc0 p).le ?_)
    have h (i : ℕ) : 0 ≤ S p q i X := by
      have := k0 (p+1) i X
      have : 0 ≤ level' f d p q := mul_nonneg (hD.cellMin_nonneg _ _) (sqrt_nonneg _)
      unfold S share; split_ifs <;> positivity
    exact add_nonneg (h _) (h _)
  refine ⟨V, hV0, hI3.add hI4, ?_, ?_⟩
  · have e1 : (∫ X, ∑ k ∈ Finset.range (2^d), T*K 0 k X ∂μ) ≤ 2*(1+M)*T^2 := by
      rw [integral_finsetSum _ fun k _ => hI1 k]
      calc _ ≤ ∑ k ∈ Finset.range (2^d), T*(1+M) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (kI1 0 k).2 hT.le
        _ = (2:ℝ)^d*(T*(1+M)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
        _ ≤ 2*T*(T*(1+M)) := by gcongr
        _ = _ := by ring
    have hJ : (J:ℝ) ≤ 10*√T := by
      refine depth_le hT ?_
      have h1 := (hlev J le_rfl).2.1
      have h2 := width_mul (d+J)
      push_cast at h2
      have h3 : (0:ℝ) < 2^(d+J) := by positivity
      have h4 : (2:ℝ)^(d+J) ≤ n := by
        have := mul_le_mul_of_nonneg_left h1 h3.le
        rw [mul_one] at this
        calc _ ≤ _ := this
          _ = (n:ℝ)*((2:ℝ)^(d+J)*width (d+J)) := by ring
          _ = n := by rw [h2, mul_one]
      rw [← hn]
      exact (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left J d)).trans h4
    have e2 : (∫ X, ∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)),
        c p*(S p q (2*q) X + S p q (2*q+1) X) ∂μ) ≤ 2*(1+M)*((48+10*(TV+1))*T^2) := by
      rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hI2 p q]
      simp_rw [fun p => integral_finsetSum (μ := μ) (Finset.range (2^(d+p))) fun q _ => hI2 p q]
      let φm (p q : ℕ) := phi (level' f d p q) * cellInt f (fun _ => 1) (d+p) q
      let w (p q : ℕ) := cellInt f (fun x => |g x|) (d+p) q + cellInt f (fun _ => 1) (d+p) q
      calc _ ≤ ∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)),
            2*(1+M)*(4*T^2*φm p q + T*√T*w p q) := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q hq => ?_
            rw [integral_const_mul, integral_add (sI p q _).1 (sI p q _).1]
            have h1 := hD.rate_le hT hd (Finset.mem_range.mp hq)
            have h2 := mul_le_mul_of_nonneg_left (add_le_add (sI p q (2*q)).2 (sI p q (2*q+1)).2)
              (hc0 p).le
            refine h2.trans ?_
            have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*(1+M))
            refine le_trans (le_of_eq ?_) h3
            unfold c; ring
        _ = 2*(1+M)*(4*T^2*(∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), φm p q) +
            T*√T*∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), w p q) := by
            simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ 2*(1+M)*(4*T^2*12 + T*√T*((J:ℝ)*(TV+1))) := by
            have h1 : (∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), φm p q) ≤ 12 :=
              (htree hone fun _ => zero_le_one).trans (by simp)
            have h2 : (∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), w p q) ≤ (J:ℝ)*(TV+1) := by
              refine (Finset.sum_le_sum (g := fun _ => TV+1) fun p _ => ?_).trans_eq (by simp; ring)
              unfold w
              rw [Finset.sum_add_distrib]
              exact add_le_add (cellInt_total hD.cont hgi (fun _ => abs_nonneg _) _) (hmass _)
            gcongr
        _ ≤ 2*(1+M)*(4*T^2*12 + T*√T*((10*√T)*(TV+1))) := by gcongr
        _ = 2*(1+M)*(48*T^2 + 10*T*(√T)^2*(TV+1)) := by ring
        _ = _ := by rw [sq_sqrt hT.le]; ring
    change (∫ X, (∑ k ∈ Finset.range (2^d), T*K 0 k X + _) ∂μ) ≤ _
    rw [integral_add hI3 hI4]
    have e3 : 2*(1+M)*T^2 + 2*(1+M)*((48+10*(TV+1))*T^2) ≤ 118*(1+M)*(1+TV)*T^2 := by
      have : 0 ≤ (1+M)*T^2 := by positivity
      nlinarith [mul_nonneg this hTV]
    linarith
  · have kC' : ∀ᵐ X ∂μ, ∀ j k, j ≤ J → k < 2^(d+j) → ∀ v s l, Starts (times f X) v s l →
        (j = J ∨ HasEnergyOn v (left (d+j) k) (right (d+j) k) 1) →
        ((inWindow s (left (d+j) k) (width (d+j))).card:ℝ) ≤ c j * K j k X :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => kC j k
    filter_upwards [kC', hD.reg n, hD.positive n] with X hX hreg hpos allowed P hP
    obtain ⟨s, l, hs, hst⟩ := hD.starts hP hreg hpos hT hn
    let h (x : ℝ) := (histogram X P x - f x)^2
    have hhi : IntegrableOn h (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (hP.integrate X (fun c z => (c - f z) ^ 2) (by intro c; have := hD.cont; fun_prop)).1
    have hh0 (x) : 0 ≤ h x := sq_nonneg _
    let b (e k : ℕ) := (n:ℝ)*cellInt f h e k
    have hb0 (e k) : 0 ≤ b e k := mul_nonneg (Nat.cast_nonneg n) (cellInt_nonneg hD.cont hh0 e k)
    obtain ⟨pass, hdef⟩ : ∃ pass : ℕ → ℕ → Prop, ∀ e k, pass e k ↔
      0 < cellMin f e k ∧ b e k ≤ cellMin f e k := ⟨_, fun _ _ => Iff.rfl⟩
    have hpass {e k : ℕ} (hk : k < 2^e) (h : pass e k) :
        HasEnergyOn (timeCurve f X P T) (left e k) (right e k) 1 :=
      hD.cell_energy hP hT hn hk ((hdef _ _).mp h).1 ((hdef _ _).mp h).2
    have hcount := stop_count pass d J (fun x hx => hst.range x hx)
    rw [hs] at hcount
    refine hcount.trans ?_
    have t1 : ∑ k ∈ Finset.range (2^d),
        (if J = 0 ∨ pass d k then ((inWindow s (left d k) (width d)).card:ℝ) else 0) ≤
        ∑ k ∈ Finset.range (2^d), T*K 0 k X := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk := Finset.mem_range.mp hk
      split_ifs with h1
      · have := hX 0 k (Nat.zero_le _) hk _ s l hst (h1.imp Eq.symm (hpass hk))
        refine this.trans_eq ?_
        unfold c; simp
      · exact mul_nonneg hT.le (k0 0 k X)
    have child (p q i : ℕ) (hp : p < J) (hi : i < 2^(d+p+1)) :
        (if ¬ pass (d+p) q ∧ (p+1 = J ∨ pass (d+p+1) i) then
          ((inWindow s (left (d+p+1) i) (width (d+p+1))).card:ℝ) else 0) ≤
          c p*S p q i X + T*(phi (level' f d p q)*b (d+p) q) := by
      split_ifs with h1
      · have h2 := hX (p+1) i hp hi _ s l hst (h1.2.imp id (hpass hi))
        have h3 := mul_le_mul_of_nonneg_right (hcs p) (k0 (p+1) i X)
        exact (h2.trans h3).trans (share_le hT (k0 _ _ X) (hb0 _ _) (hD.cellMin_nonneg _ _)
          (fun h4 => h1.1 ((hdef _ _).mpr h4)))
      · have h2 : 0 ≤ level' f d p q := mul_nonneg (hD.cellMin_nonneg _ _) (sqrt_nonneg _)
        have h3 := phi_nonneg h2
        have h4 : 0 ≤ S p q i X := by
          have := k0 (p+1) i X
          unfold S share; split_ifs <;> positivity
        have := hc0 p
        have := hb0 (d+p) q
        positivity
    have t2 := Finset.sum_le_sum (s := Finset.range J) fun p hp =>
      Finset.sum_le_sum (s := Finset.range (2^(d+p))) fun q hq => by
        have hp := Finset.mem_range.mp hp
        have hq := Finset.mem_range.mp hq
        exact add_le_add (child p q (2*q) hp (by rw [pow_succ]; omega))
          (child p q (2*q+1) hp (by rw [pow_succ]; omega))
    refine (add_le_add t1 t2).trans ?_
    have e3 : ∀ p q, (c p*S p q (2*q) X + T*(phi (level' f d p q)*b (d+p) q)) +
        (c p*S p q (2*q+1) X + T*(phi (level' f d p q)*b (d+p) q)) =
        c p*(S p q (2*q) X + S p q (2*q+1) X) +
          2*T*n*(phi (level' f d p q)*cellInt f h (d+p) q) := fun p q => by unfold b; ring
    simp_rw [e3, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h5 := mul_le_mul_of_nonneg_left (htree hhi hh0) (by positivity : 0 ≤ 2*T*n)
    have h6 : histLoss f X P = ∫ x in (0:ℝ)..1, h x := rfl
    rw [h6]
    unfold V
    simp_rw [← Finset.mul_sum] at h5 ⊢
    linarith

end OracleCount
