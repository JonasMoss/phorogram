import LogNeeded.Groups

/-! # Hidden spikes on top of any density near 1

`LogNeeded.groups` hides one spike in each group on top of the density 1. Here the density below the spikes is any g with
|g - 1| ≤ b, and a + b ≤ 1/2. The place of each spike is as hard to find as before. -/

open Set MeasureTheory Function
open scoped ENNReal
noncomputable section
namespace OracleCount.RuleFails
open GeneralPilot LocalMinimax ClassRisk LogNeeded

variable {K G n m : ℕ} {a b : ℝ} {g : ℝ → ℝ} {S : Finset ℕ}

/-- Spikes of height a in the cells of S. They are `spikes` without the 1. -/
def teeth (m : ℕ) (a : ℝ) (S : Finset ℕ) (x : ℝ) : ℝ := a * ∑ k ∈ S, bump m k x

theorem teeth_eq (x : ℝ) : teeth m a S x = spikes m a S x - 1 := by rw [teeth, spikes]; ring

theorem teeth_meas : Measurable (teeth m a S) := (Finset.measurable_fun_sum _ fun _ _ => bump_meas).const_mul a

theorem teeth_near (hm : 0 < m) (ha : 0 ≤ a) (x : ℝ) : |teeth m a S x| ≤ a := by
  rw [teeth_eq]; exact spikes_near hm ha x

theorem teeth_mass (hm : 0 < m) (hS : ∀ k ∈ S, k < m) : ∫ x, teeth m a S x ∂unif = 0 := by
  simp only [teeth]
  rw [integral_const_mul, integral_finsetSum _ fun k _ => bump_int hm,
    Finset.sum_eq_zero fun k hk => bump_zero hm (hS k hk), mul_zero]

/-- The density with one spike in each group on top of g. -/
def onTop (g : ℝ → ℝ) (a : ℝ) (θ : Fin K → Fin G) (x : ℝ) : ℝ := g x + teeth (K*G) a (chosen θ) x

theorem onTop_update (i : Fin K) (θ : Fin K → Fin G) (j : Fin G) (x : ℝ) :
    onTop g a (update θ i j) x = g x + teeth (K*G) a (others i θ) x + a * bump (K*G) (LogNeeded.place i j) x := by
  rw [onTop, teeth, chosen_update, Finset.sum_insert (others_not i θ j), teeth]; ring

theorem onTop_meas (hg : Measurable g) {θ : Fin K → Fin G} : Measurable (onTop g a θ) := hg.add teeth_meas

/-- The loss in one group. -/
def groupLoss (est : (Fin n → ℝ) → ℝ → ℝ) (g : ℝ → ℝ) (a : ℝ) (i : Fin K) (θ : Fin K → Fin G) : ℝ≥0∞ :=
  ∫⁻ X, (∫⁻ x in box K i, ENNReal.ofReal ((est X x - onTop g a θ x)^2)) ∂sampleLaw (onTop g a θ) n

theorem one_group (hg : Measurable g) (hb : ∀ x, |g x - 1| ≤ b) (hab : a + b ≤ 1/2) (h1 : ∫ x, g x ∂unif = 1)
    (i : Fin K) (θ : Fin K → Fin G) (ha : 0 ≤ a) (hn : (1 + 2*a^2/(K*G:ℕ))^n ≤ (G:ℝ)/4)
    {est : (Fin n → ℝ) → ℝ → ℝ} (hest : Measurable (uncurry est)) :
    ENNReal.ofReal (G * (a^2/(4*(K*G:ℕ)))) ≤ ∑ j, groupLoss est g a i (update θ i j) := by
  have hG : 0 < G := (θ i).pos
  have hm : 0 < K*G := Nat.mul_pos i.pos hG
  have : Nonempty (Fin G) := ⟨θ i⟩
  set m := K*G with hmd
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hc (S : Finset ℕ) (x : ℝ) : 1/2 ≤ g x + teeth m a S x ∧ g x + teeth m a S x ≤ 3/2 := by
    have e1 := abs_le.mp (hb x)
    have e2 := abs_le.mp (teeth_near (S := S) hm ha x)
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have mt (S : Finset ℕ) : Measurable fun x => g x + teeth m a S x := hg.add teeth_meas
  have gi : Integrable g unif := (integrable_const (1+b)).mono' hg.aestronglyMeasurable (ae_of_all _ fun x => by
    have := abs_le.mp (hb x)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
  have ti (S : Finset ℕ) : Integrable (teeth m a S) unif := (integrable_const a).mono' teeth_meas.aestronglyMeasurable
    (ae_of_all _ fun x => teeth_near hm ha x)
  have mass (S : Finset ℕ) (hS : ∀ k ∈ S, k < m) : ∫ x, (g x + teeth m a S x) ∂unif = 1 := by
    rw [integral_add gi (ti S), h1, teeth_mass hm hS, add_zero]
  have ho : ∀ k ∈ others i θ, k < m := fun k hk => chosen_lt θ k (by
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have i1 (k) : Integrable (bump m k) unif := bump_int hm
  have i2 (k) : Integrable (fun x => bump m k x ^ 2) unif := (integrable_const (1:ℝ)).mono'
    (bump_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]; exact bump_bdd hm x)
  have key := hidden (ι := Fin G) (n := n) (f₀ := fun x => g x + teeth m a (others i θ) x)
    (f := fun j => onTop g a (update θ i j)) (E := box K i) (s := a^2/(2*m)) (mt _) (fun _ => mt _)
    (fun x => (hc _ x).1) (fun x => by linarith [(hc (others i θ) x).2])
    (fun j x => le_trans (by norm_num) (hc (chosen (update θ i j)) x).1)
    (fun j x => (hc (chosen (update θ i j)) x).2.trans (by norm_num))
    (mass _ ho) (fun j => mass _ (chosen_lt _)) (fun j => ?_) (by positivity) (fun j j' hj => ?_) hest
  · rw [Fintype.card_fin] at key
    refine le_trans (le_of_eq ?_) key
    congr 1; ring
  · -- the second moment of one likelihood ratio
    rw [Fintype.card_fin]
    have r0 (x : ℝ) : 0 ≤ onTop g a (update θ i j) x ^ 2 / (g x + teeth m a (others i θ) x) :=
      div_nonneg (sq_nonneg _) (by linarith [(hc (others i θ) x).1])
    refine le_trans (pow_le_pow_left₀ (integral_nonneg r0) ?_ n) hn
    have e (x : ℝ) : onTop g a (update θ i j) x ^ 2 / (g x + teeth m a (others i θ) x) ≤
        g x + teeth m a (others i θ) x + 2*a * bump m (LogNeeded.place i j) x + 2*a^2 * bump m (LogNeeded.place i j) x ^ 2 := by
      have h0 := (hc (others i θ) x).1
      rw [onTop_update, div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg (bump m (LogNeeded.place i j) x))) (sub_nonneg.mpr h0)]
    have j1 : Integrable (fun x => g x + teeth m a (others i θ) x + 2*a * bump m (LogNeeded.place i j) x) unif :=
      (gi.add (ti (others i θ))).add ((i1 (LogNeeded.place i j)).const_mul (2*a))
    have j0 : Integrable (fun x => g x + teeth m a (others i θ) x) unif := gi.add (ti (others i θ))
    have j2 := (i2 (LogNeeded.place i j)).const_mul (2*a^2)
    refine (integral_mono_of_nonneg (ae_of_all _ r0) (j1.add j2) (ae_of_all _ e)).trans (le_of_eq ?_)
    have hz : ∫ x, bump m (LogNeeded.place i j) x ∂unif = 0 := bump_zero hm (place_lt i j)
    simp only [Pi.add_apply]
    rw [integral_add j1 j2, integral_add j0 ((i1 _).const_mul _)]
    rw [mass _ ho, integral_const_mul, integral_const_mul, unif_bump_sq hm (place_lt i j), hz]
    ring
  · -- two places are far apart
    have hne : LogNeeded.place i j ≠ LogNeeded.place i j' := fun h => hj (place_inj h).2
    have e (x : ℝ) : (onTop g a (update θ i j) x - onTop g a (update θ i j') x)^2 =
        a^2 * (bump m (LogNeeded.place i j) x ^ 2 + bump m (LogNeeded.place i j') x ^ 2) := by
      rw [onTop_update, onTop_update]
      linear_combination -2*a^2 * bump_mul hm hne x
    have hs (j : Fin G) : Integrable (fun x => bump m (LogNeeded.place i j) x ^ 2) (volume.restrict (box K i)) :=
      (i2 _).mono_measure (Measure.restrict_mono_set _ (box_sub i.pos i.2))
    have hv (j : Fin G) : ∫ x in box K i, bump m (LogNeeded.place i j) x ^ 2 = 1/m := by
      have hb : MeasurableSet (box m (LogNeeded.place i j)) := measurableSet_Ioc
      simp only [bump_sq hm]
      rw [integral_indicator_one hb, measureReal_restrict_apply hb, inter_eq_left.mpr (place_sub i j), box_vol hm]
    simp only [e]
    have h1 : Integrable (fun x => a^2 * (bump m (LogNeeded.place i j) x ^ 2 + bump m (LogNeeded.place i j') x ^ 2))
        (volume.restrict (box K i)) := ((hs j).add (hs j')).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun x => by positivity),
      integral_const_mul, integral_add (hs j) (hs j'), hv, hv]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp; ring

theorem group_losses (hg : Measurable g) {est : (Fin n → ℝ) → ℝ → ℝ} (hest : Measurable (uncurry est))
    (θ : Fin K → Fin G) : ∑ i, groupLoss est g a i θ ≤ risk est (onTop g a θ) := by
  have hm2 : Measurable fun z : (Fin n → ℝ) × ℝ => ENNReal.ofReal ((est z.1 z.2 - onTop g a θ z.2)^2) :=
    ((hest.sub ((onTop_meas hg).comp measurable_snd)).pow_const 2).ennreal_ofReal
  simp only [groupLoss]
  rw [← lintegral_finsetSum _ fun i _ => hm2.lintegral_prod_right', risk]
  refine lintegral_mono fun X => ?_
  beta_reduce
  rw [← tsum_fintype (L := .unconditional _)]
  refine (lintegral_iUnion (s := fun i : Fin K => box K i) (fun i => measurableSet_Ioc) (fun i j hij => ?_) _).symm.trans_le
    (lintegral_mono_set (iUnion_subset fun i => box_sub i.pos i.2))
  change Disjoint (box K i) (box K j)
  rw [Set.disjoint_left]
  exact fun x hx hy => hij (Fin.ext (box_unique i.pos hx hy))

/-- **Hidden spikes on top of g.** For some places θ the mean loss is at least a²/(4G). -/
theorem groups_onTop (hg : Measurable g) (hb : ∀ x, |g x - 1| ≤ b) (hab : a + b ≤ 1/2) (h1 : ∫ x, g x ∂unif = 1)
    (hK : 0 < K) (hG : 0 < G) (ha : 0 ≤ a) (hn : (1 + 2*a^2/(K*G:ℕ))^n ≤ (G:ℝ)/4)
    {est : (Fin n → ℝ) → ℝ → ℝ} (hest : Measurable (uncurry est)) :
    ∃ θ : Fin K → Fin G, ENNReal.ofReal (a^2/(4*G)) ≤ risk est (onTop g a θ) := by
  have hK0 : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hG0 : (0:ℝ) < G := Nat.cast_pos.mpr hG
  have : Nonempty (Fin K → Fin G) := ⟨fun _ => ⟨0, hG⟩⟩
  have h1 (i : Fin K) : ∑ _θ : Fin K → Fin G, ENNReal.ofReal (a^2/(4*(K*G:ℕ))) ≤
      ∑ θ : Fin K → Fin G, groupLoss est g a i θ := by
    have h := Finset.sum_le_sum fun θ (_ : θ ∈ Finset.univ) => one_group hg hb hab h1 i θ ha hn hest
    rw [sum_again i (groupLoss est g a i)] at h
    simp only [ENNReal.ofReal_mul hG0.le, ENNReal.ofReal_natCast] at h
    rw [← Finset.mul_sum] at h
    exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hG.ne') (ENNReal.natCast_ne_top G)).mp h
  by_contra! hcon
  refine absurd (ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun θ _ => hcon θ) (not_lt.mpr ?_)
  calc _ = ∑ _θ : Fin K → Fin G, ∑ _i : Fin K, ENNReal.ofReal (a^2/(4*(K*G:ℕ))) := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        congr 1; simp; field_simp
    _ = ∑ _i : Fin K, ∑ _θ : Fin K → Fin G, ENNReal.ofReal (a^2/(4*(K*G:ℕ))) := Finset.sum_comm
    _ ≤ ∑ i, ∑ θ : Fin K → Fin G, groupLoss est g a i θ := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ θ : Fin K → Fin G, ∑ i, groupLoss est g a i θ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun θ _ => group_losses hg hest θ

end OracleCount.RuleFails
