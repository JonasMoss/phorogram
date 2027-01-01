import LogNeeded.Rough
import RuleFails.Groups

/-! # Roughness and condition (A) of sums

The sums of b(I)^(2/3) are subadditive in the function. So condition (A) holds for g + u if it holds for g and u, and for
each f that such functions g approximate in this sense. It holds for finitely many spikes. -/

open Set MeasureTheory Function Filter
open scoped Topology
noncomputable section
namespace OracleCount.RuleFails
open SharpRisk RoughRisk LogNeeded

variable {u v w : ℝ → ℝ} {l r : ℝ} {F : Finset (ℝ × ℝ)}

/-- Bounded and measurable. -/
def Bdd (u : ℝ → ℝ) : Prop := Measurable u ∧ ∃ C, ∀ x, |u x| ≤ C

theorem Bdd.ii (h : Bdd u) (p q : ℝ) : IntervalIntegrable u volume p q :=
  let ⟨_, hC⟩ := h.2
  (intervalIntegrable_const).mono_fun' h.1.aestronglyMeasurable (ae_of_all _ hC)

theorem Bdd.sub (h : Bdd u) (h' : Bdd v) : Bdd fun x => u x - v x := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨D, hD⟩ := h'.2
  exact ⟨h.1.sub h'.1, C + D, fun x => (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

theorem Bdd.add (h : Bdd u) (h' : Bdd v) : Bdd fun x => u x + v x := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨D, hD⟩ := h'.2
  exact ⟨h.1.add h'.1, C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem bdd_const (c : ℝ) : Bdd fun _ => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem Bdd.sq (h : Bdd u) : Bdd fun x => u x ^ 2 := by
  obtain ⟨C, hC⟩ := h.2
  exact ⟨h.1.pow_const 2, C^2, fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2⟩

theorem Bdd.bias_le (h : Bdd u) (hl : l < r) (c : ℝ) : bias u l r ≤ ∫ x in l..r, (u x - c)^2 :=
  let ⟨_, hC⟩ := h.2
  bias_le_of_bdd h.1 hC hl c

/-- A function that stays within b of a constant. -/
theorem bias_near (h : Bdd u) (hl : l < r) {b c : ℝ} (hb : ∀ x, |u x - c| ≤ b) : bias u l r ≤ b^2 * (r-l) := by
  refine (h.bias_le hl c).trans ?_
  have := intervalIntegral.integral_mono_on (μ := volume) hl.le ((h.sub (bdd_const c)).sq.ii l r)
    (intervalIntegrable_const (c := b^2)) fun x _ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

/-- The cube root of the squared distance from the mean is subadditive. -/
theorem cube_add (hu : Bdd u) (hv : Bdd v) (hl : l < r) :
    bias (fun x => u x + v x) l r ^ (1/3:ℝ) ≤ bias u l r ^ (1/3:ℝ) + bias v l r ^ (1/3:ℝ) := by
  have n1 := bias_nonneg (f := u) hl.le
  have n2 := bias_nonneg (f := v) hl.le
  have n3 := bias_nonneg (f := fun x => u x + v x) hl.le
  set A := bias u l r ^ (1/3:ℝ) with hA
  set B := bias v l r ^ (1/3:ℝ) with hB
  have cube {t : ℝ} (ht : 0 ≤ t) : (t ^ (1/3:ℝ))^3 = t := by rw [← Real.rpow_mul_natCast ht]; norm_num
  have a0 : 0 ≤ A := Real.rpow_nonneg n1 _
  have b0 : 0 ≤ B := Real.rpow_nonneg n2 _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set p := A + ε/2
  set q := B + ε/2
  have hp : 0 < p := by positivity
  have hq : 0 < q := by positivity
  set c := (prim u r - prim u l)/(r-l)
  set d := (prim v r - prim v l)/(r-l)
  have iu := (hu.sub (bdd_const c)).sq.ii l r
  have iv := (hv.sub (bdd_const d)).sq.ii l r
  have h1 : bias (fun x => u x + v x) l r ≤ (1 + q/p) * bias u l r + (1 + p/q) * bias v l r := by
    refine ((hu.add hv).bias_le hl (c+d)).trans ?_
    have e : (1 + q/p) * bias u l r + (1 + p/q) * bias v l r =
        ∫ x in l..r, ((1 + q/p) * (u x - c)^2 + (1 + p/q) * (v x - d)^2) := by
      rw [intervalIntegral.integral_add (iu.const_mul _) (iv.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]; rfl
    rw [e]
    refine intervalIntegral.integral_mono_on hl.le (((hu.add hv).sub (bdd_const (c+d))).sq.ii l r)
      ((iu.const_mul _).add (iv.const_mul _)) fun x _ => ?_
    have e2 : (1 + q/p) * (u x - c)^2 + (1 + p/q) * (v x - d)^2 - (u x + v x - (c+d))^2 =
        (q * (u x - c) - p * (v x - d))^2/(p*q) := by field_simp; ring
    have : 0 ≤ (q * (u x - c) - p * (v x - d))^2/(p*q) := by positivity
    linarith
  have h2 : bias u l r ≤ p^3 := (cube n1).symm.le.trans (pow_le_pow_left₀ a0 (le_add_of_nonneg_right (by positivity)) 3)
  have h3 : bias v l r ≤ q^3 := (cube n2).symm.le.trans (pow_le_pow_left₀ b0 (le_add_of_nonneg_right (by positivity)) 3)
  have h4 : bias (fun x => u x + v x) l r ≤ (p+q)^3 := by
    calc _ ≤ (1 + q/p) * p^3 + (1 + p/q) * q^3 := h1.trans (by gcongr)
      _ = (p+q)*(p^2+q^2) := by field_simp; ring
      _ ≤ _ := by nlinarith [mul_pos hp hq, mul_pos (add_pos hp hq) (mul_pos hp hq)]
  calc _ ≤ ((p+q)^3)^(1/3:ℝ) := Real.rpow_le_rpow n3 h4 (by norm_num)
    _ = p + q := by rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
    _ = _ := by ring

theorem rough_add (hu : Bdd u) (hv : Bdd v) (hF : Family F) :
    rough (fun x => u x + v x) F ≤ rough u F + rough v F := by
  rw [rough, rough, rough, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun I hI => cube_add hu hv (hF.sub I hI).2.1

/-- The sums of a function near a constant. -/
theorem rough_near (h : Bdd u) (hF : Family F) {b c : ℝ} (hb : ∀ x, |u x - c| ≤ b) :
    rough u F ≤ F.card * (b^2)^(1/3:ℝ) := by
  rw [rough, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun I hI => Real.rpow_le_rpow (bias_nonneg (hF.sub I hI).2.1.le) ?_ (by norm_num)
  obtain ⟨h0, h1, h2⟩ := hF.sub I hI
  exact (bias_near h h1 hb).trans (mul_le_of_le_one_right (sq_nonneg b) (by linarith))

theorem rough_shift (h : Bdd u) (hF : Family F) (c : ℝ) : rough (fun x => u x + c) F ≤ rough u F := by
  refine (rough_add h (bdd_const c) hF).trans ?_
  have := rough_near (bdd_const c) hF (b := 0) (c := c) (by simp)
  norm_num at this
  linarith

/-! ### Condition (A) -/

theorem noGather_add (hu : Bdd u) (hv : Bdd v) (h1 : NoGather u) (h2 : NoGather v) : NoGather fun x => u x + v x := by
  intro ε hε
  obtain ⟨η, hη, h1⟩ := h1 (ε/2) (by positivity)
  obtain ⟨δ, hδ, h2⟩ := h2 (ε/2) (by positivity)
  refine ⟨min η δ, lt_min hη hδ, fun S hS hl => (rough_add hu hv hS).trans ?_⟩
  linarith [h1 S hS (hl.trans (min_le_left _ _)), h2 S hS (hl.trans (min_le_right _ _))]

/-- **Condition (A) passes to limits** in the sense of the sums of b(I)^(2/3). -/
theorem noGather_lim (hu : Bdd u) (h : ∀ ε > 0, ∃ g, Bdd g ∧ NoGather g ∧
    ∀ F, Family F → rough (fun x => u x - g x) F ≤ ε) : NoGather u := by
  intro ε hε
  obtain ⟨g, hg, hA, hd⟩ := h (ε/2) (by positivity)
  obtain ⟨η, hη, hA⟩ := hA (ε/2) (by positivity)
  refine ⟨η, hη, fun S hS hl => ?_⟩
  have h1 := rough_add (hu.sub hg) hg hS
  simp only [sub_add_cancel] at h1
  linarith [hA S hS hl, hd S hS]

/-- Each spike has 3 jumps, and each jump is in at most one interval. -/
theorem jumps_le (m : ℕ) (S : Finset ℕ) (hF : Family F) : ∑ I ∈ F, LogNeeded.jumps m S I ≤ 3 * S.card := by
  simp only [LogNeeded.jumps]
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _j : Fin 3, 1 := Finset.sum_le_sum fun j _ => ?_
    _ = 3 := by simp
  rw [← Finset.card_filter, Finset.card_le_one]
  intro I hI J hJ
  rw [Finset.mem_filter] at hI hJ
  exact hF.disj.elim_set hI.1 hJ.1 _ (Ioo_subset_Ioc_self hI.2) (Ioo_subset_Ioc_self hJ.2)

variable {m : ℕ} {a : ℝ} {S : Finset ℕ}

theorem teeth_bdd (hm : 0 < m) (ha : 0 ≤ a) : Bdd (teeth m a S) := ⟨teeth_meas, a, teeth_near hm ha⟩

theorem spikes_through (hm : 0 < m) (ha : 0 ≤ a) : Through m a S (spikes m a S) :=
  ⟨spikes_meas, fun x => (spikes_near hm ha x).trans (by linarith), fun _ _ h => h, fun _ h => h⟩

theorem spikes_bdd (hm : 0 < m) (ha : 0 ≤ a) : Bdd (spikes m a S) :=
  ⟨spikes_meas, 1 + a, fun x => by
    have := abs_le.mp (spikes_near (S := S) hm ha x)
    rw [abs_le]; constructor <;> linarith⟩

theorem teeth_shift (F : Finset (ℝ × ℝ)) (hF : Family F) (hm : 0 < m) (ha : 0 ≤ a) :
    rough (teeth m a S) F ≤ rough (spikes m a S) F := by
  have : teeth m a S = fun x => spikes m a S x + (-1) := funext fun x => by rw [teeth_eq]; ring
  rw [this]; exact rough_shift (spikes_bdd hm ha) hF _

/-- The sums for spikes. -/
theorem teeth_rough (hm : 0 < m) (ha : 0 ≤ a) (hF : Family F) :
    rough (teeth m a S) F ≤ 3 * S.card * (9*a^2/m)^(1/3:ℝ) :=
  (teeth_shift F hF hm ha).trans (rough_spikes hm (spikes_through hm ha) hF)

/-- **Finitely many spikes have condition (A).** -/
theorem teeth_noGather (hm : 0 < m) (ha : 0 ≤ a) (ha1 : a ≤ 1) : NoGather (teeth m a S) := by
  intro ε hε
  set D : ℝ := 3 * S.card + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨(ε/D)^3, by positivity, fun F hF hl => (teeth_shift F hF hm ha).trans ?_⟩
  have h1 (I) (hI : I ∈ F) : bias (spikes m a S) I.1 I.2 ^ (1/3:ℝ) ≤ ε/D * LogNeeded.jumps m S I := by
    have hl1 := (hF.sub I hI).2.1
    have n0 := bias_nonneg (f := spikes m a S) hl1.le
    rcases Nat.eq_zero_or_pos (LogNeeded.jumps m S I) with h | h
    · have := bias_jumps hm (spikes_through (S := S) hm ha) hl1
      rw [h, Nat.cast_zero, mul_zero] at this
      rw [le_antisymm this n0, h]; norm_num
    · have h2 : bias (spikes m a S) I.1 I.2 ≤ (ε/D)^3 := by
        refine (bias_near (spikes_bdd hm ha) hl1 (spikes_near hm ha)).trans ?_
        have h3 : I.2 - I.1 ≤ len F :=
          Finset.single_le_sum (f := fun I : ℝ × ℝ => I.2 - I.1) (fun J hJ => (sub_pos.mpr (hF.sub J hJ).2.1).le) hI
        have h4 : a^2 ≤ 1 := pow_le_one₀ ha ha1
        nlinarith [sub_pos.mpr hl1]
      calc _ ≤ ((ε/D)^3)^(1/3:ℝ) := Real.rpow_le_rpow n0 h2 (by norm_num)
        _ = ε/D := by rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by exact_mod_cast h)
  have h5 : ((∑ I ∈ F, LogNeeded.jumps m S I : ℕ) : ℝ) ≤ D := by
    have : ((∑ I ∈ F, LogNeeded.jumps m S I : ℕ) : ℝ) ≤ (3 * S.card : ℕ) := by exact_mod_cast jumps_le m S hF
    push_cast at this ⊢; linarith
  calc _ ≤ ∑ I ∈ F, ε/D * LogNeeded.jumps m S I := Finset.sum_le_sum h1
    _ = ε/D * (∑ I ∈ F, LogNeeded.jumps m S I : ℕ) := by rw [← Finset.mul_sum]; push_cast; rfl
    _ ≤ ε/D * D := by gcongr
    _ = ε := by field_simp

/-- **Squares.** If f is bounded and has condition (A), so does f². -/
theorem noGather_sq (hu : Bdd u) (h0 : ∀ x, 0 ≤ u x ∧ u x ≤ 2) (h : NoGather u) : NoGather fun x => u x ^ 2 := by
  intro ε hε
  obtain ⟨η, hη, h⟩ := h (ε/3) (by positivity)
  refine ⟨η, hη, fun F hF hl => ?_⟩
  have h1 (I) (hI : I ∈ F) : bias (fun x => u x ^ 2) I.1 I.2 ^ (1/3:ℝ) ≤ 3 * bias u I.1 I.2 ^ (1/3:ℝ) := by
    have hl1 := (hF.sub I hI).2.1
    have n0 := bias_nonneg (f := u) hl1.le
    set c := (prim u I.2 - prim u I.1)/(I.2-I.1) with hc
    have hp : prim u I.2 - prim u I.1 = ∫ x in I.1..I.2, u x :=
      intervalIntegral.integral_interval_sub_left (hu.ii _ _) (hu.ii _ _)
    have c0 : 0 ≤ c := div_nonneg (by
      rw [hp]; exact intervalIntegral.integral_nonneg_of_forall hl1.le fun x => (h0 x).1) (sub_pos.mpr hl1).le
    have c2 : c ≤ 2 := by
      rw [hc, div_le_iff₀ (sub_pos.mpr hl1), hp]
      have := intervalIntegral.integral_mono_on (μ := volume) hl1.le (hu.ii _ _) (intervalIntegrable_const (c := 2))
        fun x _ => (h0 x).2
      rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
    have h2 : bias (fun x => u x ^ 2) I.1 I.2 ≤ 27 * bias u I.1 I.2 := by
      refine (hu.sq.bias_le hl1 (c^2)).trans ?_
      have e : 27 * bias u I.1 I.2 = ∫ x in I.1..I.2, 27 * (u x - c)^2 := by
        rw [intervalIntegral.integral_const_mul]; rfl
      rw [e]
      refine intervalIntegral.integral_mono_on hl1.le ((hu.sq.sub (bdd_const _)).sq.ii _ _)
        (((hu.sub (bdd_const c)).sq.ii _ _).const_mul _) fun x _ => ?_
      have e2 : (u x ^ 2 - c^2)^2 = (u x + c)^2 * (u x - c)^2 := by ring
      rw [e2]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [h0 x]
    calc _ ≤ (27 * bias u I.1 I.2)^(1/3:ℝ) := Real.rpow_le_rpow (bias_nonneg hl1.le) h2 (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) n0, show (27:ℝ) = 3^3 by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
        norm_num
  calc _ ≤ ∑ I ∈ F, 3 * bias u I.1 I.2 ^ (1/3:ℝ) := Finset.sum_le_sum h1
    _ = 3 * rough u F := by rw [← Finset.mul_sum]; rfl
    _ ≤ 3 * (ε/3) := by gcongr; exact h F hF hl
    _ = ε := by ring

end OracleCount.RuleFails
