import LogNeeded.Spikes
import LogNeeded.Hidden

/-! # One hidden spike in each group

Cut [0,1] into K groups of G cells and put one spike into each group, in the cell θ i of the group i. The lemma
`hidden` holds in every group, whatever the other spikes are. So the loss in every group is at least about that of
missing its spike, in the mean over all θ. -/

open Set MeasureTheory Function
open scoped ENNReal
noncomputable section
namespace OracleCount.LogNeeded
open GeneralPilot LocalMinimax ClassRisk

variable {K G n : ℕ} {a : ℝ}

/-- The cell j of the group i. -/
def place (i : Fin K) (j : Fin G) : ℕ := i * G + j

theorem place_lt (i : Fin K) (j : Fin G) : place i j < K * G := by
  have h1 : ((i:ℕ)+1) * G ≤ K * G := Nat.mul_le_mul_right G i.2
  have := j.2
  unfold place; nlinarith

theorem place_inj {i i' : Fin K} {j j' : Fin G} (h : place i j = place i' j') : i = i' ∧ j = j' := by
  have hG : 0 < G := j.pos
  have h1 : (place i j) / G = i := by rw [place, mul_comm, Nat.mul_add_div hG, Nat.div_eq_of_lt j.2, add_zero]
  have h2 : (place i' j') / G = i' := by rw [place, mul_comm, Nat.mul_add_div hG, Nat.div_eq_of_lt j'.2, add_zero]
  have h3 : i = i' := Fin.ext (by rw [← h1, ← h2, h])
  subst h3
  exact ⟨rfl, Fin.ext (by unfold place at h; omega)⟩

/-- The cells with a spike. -/
def chosen (θ : Fin K → Fin G) : Finset ℕ := Finset.univ.image fun i => place i (θ i)

/-- The density with one spike in each group. -/
def dense (a : ℝ) (θ : Fin K → Fin G) : ℝ → ℝ := spikes (K*G) a (chosen θ)

theorem chosen_lt (θ : Fin K → Fin G) : ∀ k ∈ chosen θ, k < K*G := by
  intro k hk
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
  exact place_lt _ _

theorem chosen_card (θ : Fin K → Fin G) : (chosen θ).card = K := by
  rw [chosen, Finset.card_image_of_injective _ fun i i' h => (place_inj h).1]; simp

/-- The other spikes. -/
def others (i : Fin K) (θ : Fin K → Fin G) : Finset ℕ := (Finset.univ.erase i).image fun i => place i (θ i)

theorem others_not (i : Fin K) (θ : Fin K → Fin G) (j : Fin G) : place i j ∉ others i θ := by
  intro h
  obtain ⟨i', hi, h⟩ := Finset.mem_image.mp h
  exact Finset.ne_of_mem_erase hi (place_inj h).1

theorem chosen_update (i : Fin K) (θ : Fin K → Fin G) (j : Fin G) :
    chosen (update θ i j) = insert (place i j) (others i θ) := by
  rw [chosen, ← Finset.insert_erase (Finset.mem_univ i), Finset.image_insert, update_self, others]
  congr 1
  exact Finset.image_congr fun k hk => by simp [Finset.ne_of_mem_erase hk]

theorem dense_update (i : Fin K) (θ : Fin K → Fin G) (j : Fin G) (x : ℝ) :
    dense a (update θ i j) x = spikes (K*G) a (others i θ) x + a * bump (K*G) (place i j) x := by
  rw [dense, chosen_update, spikes_insert (others_not i θ j)]

/-- The cells of a group are in the group. -/
theorem place_sub (i : Fin K) (j : Fin G) : box (K*G) (place i j) ⊆ box K i := by
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr i.pos
  have hG : (0:ℝ) < G := Nat.cast_pos.mpr j.pos
  have hj : ((j:ℕ):ℝ) + 1 ≤ G := by exact_mod_cast j.2
  have hKG : (0:ℝ) < (K*G:ℕ) := by push_cast; positivity
  refine Ioc_subset_Ioc ?_ ?_
  · rw [place, div_le_div_iff₀ hK hKG]; push_cast; nlinarith [mul_nonneg hK.le (Nat.cast_nonneg (α := ℝ) (j:ℕ))]
  · rw [place, div_le_div_iff₀ hKG hK]; push_cast; nlinarith

/-- The loss in one group. -/
def groupRisk (est : (Fin n → ℝ) → ℝ → ℝ) (a : ℝ) (i : Fin K) (θ : Fin K → Fin G) : ℝ≥0∞ :=
  ∫⁻ X, (∫⁻ x in box K i, ENNReal.ofReal ((est X x - dense a θ x)^2)) ∂sampleLaw (dense a θ) n

theorem unif_bump_sq (hm : 0 < K*G) {k : ℕ} (hk : k < K*G) : ∫ x, bump (K*G) k x ^ 2 ∂unif = 1/(K*G:ℕ) := by
  have hb : MeasurableSet (box (K*G) k) := measurableSet_Ioc
  simp only [bump_sq hm]
  change ∫ x in Ioc (0:ℝ) 1, _ = _
  rw [integral_indicator_one hb, measureReal_restrict_apply hb, inter_eq_left.mpr (box_sub hm hk), box_vol hm]

theorem group_sum (i : Fin K) (θ : Fin K → Fin G) (ha : 0 ≤ a) (ha1 : a ≤ 1/2)
    (hn : (1 + a^2/(K*G:ℕ))^n ≤ (G:ℝ)/4) {est : (Fin n → ℝ) → ℝ → ℝ} (hest : Measurable (uncurry est)) :
    ENNReal.ofReal (G * (a^2/(4*(K*G:ℕ)))) ≤ ∑ j, groupRisk est a i (update θ i j) := by
  have hG : 0 < G := (θ i).pos
  have hm : 0 < K*G := Nat.mul_pos i.pos hG
  have : Nonempty (Fin G) := ⟨θ i⟩
  set m := K*G with hmd
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hb (S : Finset ℕ) (x : ℝ) := abs_le.mp (spikes_near (S := S) hm ha x)
  have mass (S : Finset ℕ) (hS : ∀ k ∈ S, k < m) : ∫ x, spikes m a S x ∂unif = 1 := by
    have := spikes_mass (a := a) hm hS
    rwa [intervalIntegral.integral_of_le zero_le_one] at this
  have ho : ∀ k ∈ others i θ, k < m := fun k hk => chosen_lt θ k (by
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have i0 : Integrable (spikes m a (others i θ)) unif := (integrable_const (2:ℝ)).mono' spikes_meas.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hb (others i θ) x).1, (hb (others i θ) x).2])
  have i1 (k) : Integrable (bump m k) unif := bump_int hm
  have i2 (k) : Integrable (fun x => bump m k x ^ 2) unif := (integrable_const (1:ℝ)).mono'
    (bump_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]; exact bump_bdd hm x)
  have key := hidden (ι := Fin G) (n := n) (f₀ := spikes m a (others i θ)) (f := fun j => dense a (update θ i j))
    (E := box K i) (s := a^2/(2*m)) spikes_meas (fun _ => spikes_meas)
    (fun x => by linarith [(hb (others i θ) x).1]) (fun x => by linarith [(hb (others i θ) x).2])
    (fun j x => by unfold dense; linarith [(hb (chosen (update θ i j)) x).1])
    (fun j x => by unfold dense; linarith [(hb (chosen (update θ i j)) x).2])
    (mass _ ho) (fun j => mass _ (chosen_lt _)) (fun j => ?_) (by positivity) (fun j j' hj => ?_) hest
  · rw [Fintype.card_fin] at key
    refine le_trans (le_of_eq ?_) key
    congr 1; ring
  · -- the second moment of one likelihood ratio
    rw [Fintype.card_fin]
    refine le_trans (le_of_eq ?_) hn
    congr 1
    have e (x : ℝ) : dense a (update θ i j) x ^ 2 / spikes m a (others i θ) x =
        spikes m a (others i θ) x + 2*a * bump m (place i j) x + a^2 * bump m (place i j) x ^ 2 := by
      have h0 : 0 < spikes m a (others i θ) x := by linarith [(hb (others i θ) x).1]
      rw [dense_update, div_eq_iff h0.ne']
      by_cases hx : x ∈ box m (place i j)
      · rw [spikes_out hm fun k hk h => others_not i θ j (box_unique hm hx h ▸ hk)]; ring
      · rw [bump_out hm hx]; ring
    simp only [e]
    have h1 : Integrable (fun x => spikes m a (others i θ) x + 2*a * bump m (place i j) x) unif :=
      i0.add ((i1 _).const_mul _)
    rw [integral_add h1 ((i2 _).const_mul _), integral_add i0 ((i1 _).const_mul _), integral_const_mul, integral_const_mul, mass _ ho, unif_bump_sq hm (place_lt i j)]
    have : ∫ x, bump m (place i j) x ∂unif = 0 := bump_zero hm (place_lt i j)
    rw [this]; ring
  · -- two places are far apart
    have hne : place i j ≠ place i j' := fun h => hj (place_inj h).2
    have e (x : ℝ) : (dense a (update θ i j) x - dense a (update θ i j') x)^2 =
        a^2 * (bump m (place i j) x ^ 2 + bump m (place i j') x ^ 2) := by
      rw [dense_update, dense_update]
      linear_combination -2*a^2 * bump_mul hm hne x
    have hs (j : Fin G) : Integrable (fun x => bump m (place i j) x ^ 2) (volume.restrict (box K i)) :=
      (i2 _).mono_measure (Measure.restrict_mono_set _ (box_sub i.pos i.2))
    have hv (j : Fin G) : ∫ x in box K i, bump m (place i j) x ^ 2 = 1/m := by
      have hb : MeasurableSet (box m (place i j)) := measurableSet_Ioc
      simp only [bump_sq hm]
      rw [integral_indicator_one hb, measureReal_restrict_apply hb, inter_eq_left.mpr (place_sub i j), box_vol hm]
    simp only [e]
    have h1 : Integrable (fun x => a^2 * (bump m (place i j) x ^ 2 + bump m (place i j') x ^ 2))
        (volume.restrict (box K i)) := ((hs j).add (hs j')).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun x => by positivity),
      integral_const_mul, integral_add (hs j) (hs j'), hv, hv]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp; ring

/-- Choosing one place again does not change the sum, up to the factor G. -/
theorem sum_again (i : Fin K) (F : (Fin K → Fin G) → ℝ≥0∞) : ∑ θ, ∑ j, F (update θ i j) = G * ∑ θ, F θ := by
  have h1 : ∑ z : (Fin K → Fin G) × Fin G, F (update z.1 i z.2) = ∑ z : (Fin K → Fin G) × Fin G, F z.1 := by
    let e : (Fin K → Fin G) × Fin G → (Fin K → Fin G) × Fin G := fun z => (update z.1 i z.2, z.1 i)
    have he : Involutive e := fun z => by simp [e]
    exact Fintype.sum_equiv he.toPerm _ _ fun z => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  rw [h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ _ => by simp

theorem groups_risk {est : (Fin n → ℝ) → ℝ → ℝ} (hest : Measurable (uncurry est)) (θ : Fin K → Fin G) :
    ∑ i, groupRisk est a i θ ≤ risk est (dense a θ) := by
  have hm2 : Measurable fun z : (Fin n → ℝ) × ℝ => ENNReal.ofReal ((est z.1 z.2 - dense a θ z.2)^2) :=
    ((hest.sub (spikes_meas.comp measurable_snd)).pow_const 2).ennreal_ofReal
  simp only [groupRisk]
  rw [← lintegral_finsetSum _ fun i _ => hm2.lintegral_prod_right', risk]
  refine lintegral_mono fun X => ?_
  beta_reduce
  rw [← tsum_fintype (L := .unconditional _)]
  refine (lintegral_iUnion (s := fun i : Fin K => box K i) (fun i => measurableSet_Ioc) (fun i j hij => ?_) _).symm.trans_le
    (lintegral_mono_set (iUnion_subset fun i => box_sub i.pos i.2))
  change Disjoint (box K i) (box K j)
  rw [Set.disjoint_left]
  exact fun x hx hy => hij (Fin.ext (box_unique i.pos hx hy))

/-- **The loss with one hidden spike in each group** is at least a²/(4G) at one of the densities. -/
theorem groups (hK : 0 < K) (hG : 0 < G) (ha : 0 ≤ a) (ha1 : a ≤ 1/2) (hn : (1 + a^2/(K*G:ℕ))^n ≤ (G:ℝ)/4)
    {est : (Fin n → ℝ) → ℝ → ℝ} (hest : Measurable (uncurry est)) :
    ∃ θ : Fin K → Fin G, ENNReal.ofReal (a^2/(4*G)) ≤ risk est (dense a θ) := by
  have hK0 : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hG0 : (0:ℝ) < G := Nat.cast_pos.mpr hG
  have : Nonempty (Fin K → Fin G) := ⟨fun _ => ⟨0, hG⟩⟩
  have h1 (i : Fin K) : ∑ _θ : Fin K → Fin G, ENNReal.ofReal (a^2/(4*(K*G:ℕ))) ≤ ∑ θ : Fin K → Fin G, groupRisk est a i θ := by
    have h := Finset.sum_le_sum fun θ (_ : θ ∈ Finset.univ) => group_sum i θ ha ha1 hn hest
    rw [sum_again i (groupRisk est a i)] at h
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
    _ ≤ ∑ i, ∑ θ : Fin K → Fin G, groupRisk est a i θ := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ θ : Fin K → Fin G, ∑ i, groupRisk est a i θ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun θ _ => groups_risk hest θ

end OracleCount.LogNeeded
