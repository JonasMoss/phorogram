module

public import Count.BlockFrequency
public import GridCounts.Seq

/-! In every minimizer the empirical process minus the fit spends its fair
share of time near zero. The crossing theorem for one curve is applied to all
small vertical shifts of the same curve. A jump crosses at most one shift. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

/-- Observations up to x minus the fitted count. -/
def drift {n : ℕ} (X : Fin n → ℝ) (B : Bins) (x : ℝ) : ℝ :=
  (n:ℝ)*(leftCDF X x - ∫ z in (0:ℝ)..x, histogram X B z)

variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {T p d η β : ℝ}

theorem HasEnergyOn.add_const {u : ℝ → ℝ} {l r E : ℝ} (hu : HasEnergyOn u l r E) (c : ℝ) :
    HasEnergyOn (fun x => u x + c) l r E := by
  refine ⟨hu.nonneg,?_⟩
  intro ι _ s t h
  refine le_of_eq_of_le (Finset.sum_congr rfl ?_) (hu.bound h)
  intro i _
  rw [add_sub_add_right_eq_sub]

theorem shifted_crossings (hT : 0 < T) (hn : (n:ℝ) = T^3) (hd : 0 < d)
    (hm : 1 ≤ (n:ℝ)*(d/T)) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hi : Function.Injective (sampleTimes n X).2) (hβ : 0 < β)
    (hg : GoodCrossings η β (1/√((n:ℝ)*(d/T)))
      (windowJumps (p/T) (d/T) (sampleTimes n X)))
    (hu : HasEnergyOn (centerCurve X B T p d) 0 1 ((η/2)^2))
    (ha : ∀ t ∈ Icc (0:ℝ) 1, |centerCurve X B T p d t| ≤ η/2)
    (J : ℕ) (hJ : (J:ℝ)*(1/√((n:ℝ)*(d/T))) ≤ η/2) :
    J*(β*T*√d) ≤ ((Finset.univ.filter fun i : Fin n =>
      T*cdf (X i) ∈ Ioc p (p+d) ∧ |drift X B (X i)| ≤ J+1).card:ℝ) := by
  let D := √((n:ℝ)*(d/T))
  let ε := 1/D
  let τ := windowJumps (p/T) (d/T) (sampleTimes n X)
  let u := centerCurve X B T p d
  let A (j : ℕ) := crossings ε β τ (fun x => u x + j*ε)
  have hD : 0 < D := sqrt_pos.mpr (zero_lt_one.trans_le hm)
  have hε : 0 < ε := by unfold ε; positivity
  have hcard (j : ℕ) (hj : j ∈ Finset.range J) : β*T*√d ≤ ((A j).card:ℝ) := by
    have hjJ : (j:ℝ)*ε ≤ η/2 := by
      have : (j:ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.mp hj).le
      exact (mul_le_mul_of_nonneg_right this hε.le).trans hJ
    have hj0 : 0 ≤ (j:ℝ)*ε := by positivity
    have h := hg.2 (fun x => u x + j*ε)
      ((hu.add_const _).mono le_rfl le_rfl (by nlinarith)) (by
        intro t ht
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg hj0]
        linarith [ha t ht])
    change β/(1/D) ≤ ((A j).card:ℝ) at h
    unfold D at h
    rw [div_div_eq_mul_div,div_one,block_sqrt hT hn,← mul_assoc] at h
    exact h
  have hcross {j : ℕ} {t : ℝ} (ht : t ∈ A j) : t ∈ τ ∧
      preState ε τ t - u t < j*ε ∧ j*ε < preState ε τ t - u t + ε := by
    obtain ⟨ht',h1,h2⟩ := Finset.mem_filter.mp ht
    rw [postState_eq,ite_eq_left ht'] at h2
    have : 0 < β*ε := by positivity
    exact ⟨ht',by linarith,by linarith⟩
  have hdis : ((Finset.range J : Finset ℕ) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun t hti htj => ?_
    obtain ⟨_,h1,h2⟩ := hcross hti
    obtain ⟨_,h3,h4⟩ := hcross htj
    rcases Nat.lt_or_gt_of_ne hij with h|h
    · have h5 : ((i+1:ℕ):ℝ) ≤ j := by exact_mod_cast h
      push_cast at h5
      have := mul_le_mul_of_nonneg_right h5 hε.le
      linarith
    · have h5 : ((j+1:ℕ):ℝ) ≤ i := by exact_mod_cast h
      push_cast at h5
      have := mul_le_mul_of_nonneg_right h5 hε.le
      linarith
  let R := (Finset.range J).biUnion A
  have hR : J*(β*T*√d) ≤ (R.card:ℝ) := by
    unfold R
    rw [Finset.card_biUnion hdis]
    push_cast
    calc _ = ∑ _ ∈ Finset.range J, β*T*√d := by simp
      _ ≤ _ := Finset.sum_le_sum hcard
  refine hR.trans ?_
  have hsub : R ⊆ (Finset.univ.filter fun i : Fin n =>
      T*cdf (X i) ∈ Ioc p (p+d) ∧ |drift X B (X i)| ≤ J+1).image
        (fun i => (cdf (X i)-p/T)/(d/T)) := by
    intro t ht
    obtain ⟨j,hj,hj'⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hmem,h1,h2⟩ := hcross hj'
    unfold τ windowJumps at hmem
    rw [ite_eq_left hi] at hmem
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hmem
    have hw : cdf (X i) ∈ Ioc (p/T) (p/T+d/T) := (Finset.mem_filter.mp hi').2
    refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,rfl⟩
    · rw [← add_div] at hw
      exact ⟨by rw [mul_comm]; exact (div_lt_iff₀ hT).mp hw.1,
        by rw [mul_comm]; exact (le_div_iff₀ hT).mp hw.2⟩
    · have eq : preState ε τ ((cdf (X i)-p/T)/(d/T)) - u ((cdf (X i)-p/T)/(d/T)) = drift X B (X i)/D :=
        centered_preState hT hn hd hm hx hi (Ioo_subset_Icc_self (hx i)) hw B
      change preState ε τ ((cdf (X i)-p/T)/(d/T)) - u ((cdf (X i)-p/T)/(d/T)) < _ at h1
      change _ < preState ε τ ((cdf (X i)-p/T)/(d/T)) - u ((cdf (X i)-p/T)/(d/T)) + ε at h2
      rw [eq] at h1 h2
      have e1 : (j:ℝ)*ε = j/D := by unfold ε; ring
      have e2 : drift X B (X i)/D+ε = (drift X B (X i)+1)/D := by unfold ε; ring
      rw [e1] at h1 h2
      rw [e2] at h2
      have h3 := (div_lt_div_iff_of_pos_right hD).mp h1
      have h4 := (div_lt_div_iff_of_pos_right hD).mp h2
      have h5 : (j:ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.mp hj).le
      have h6 : (0:ℝ) ≤ j := Nat.cast_nonneg _
      have h7 : (0:ℝ) ≤ J := Nat.cast_nonneg _
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem cube_tendsto' : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop

/-- Observations at which the drift is at most a. A strip of height a out of
the natural height T receives at least the fraction c a/T. -/
theorem strip_frequency : ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ WithHighProbability (fun n X =>
    ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G → ∀ B, GridMinimizer X G B → ∀ a : ℝ, D ≤ a → a ≤ (n:ℝ)^(1/3:ℝ) →
      c*a*((n:ℝ)^(1/3:ℝ))^2 ≤ ((Finset.univ.filter fun i : Fin n => |drift X B (X i)| ≤ a).card:ℝ)) := by
  obtain ⟨η,β,hη,hβ,hcore⟩ := core_law
  obtain ⟨A,hA,hlaw⟩ := block_law
  let L := 100*(A+131)
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨d,ρ,γ,a⟩ := buffer_params (half_pos hη) (show 1 ≤ A+131 by linarith) (le_refl L)
  have hd := a.hd
  have hρ := a.fine
  have hγ := a.tube
  obtain ⟨α,hα,hf⟩ := block_frequency hA hL a.hd
    (hlaw L d γ η β hL a.hd a.tube (hcore d a.hd a.hd1))
  let κ := min (1/2) (η*√d/2)
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ1 : κ ≤ 1/2 := min_le_left _ _
  have hκ2 : κ ≤ η*√d/2 := min_le_right _ _
  let D := max (4/ρ) (2/κ)
  have hD2 : 4 ≤ D := by
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ hκ]; linarith
  refine ⟨α*(κ/2)*β*√d,D,by positivity,by linarith,hf.transfer ?_⟩
  filter_upwards [cube_tendsto'.eventually_ge_atTop (max (1/(γ/2)) (1/d+1))] with n hn'
  rintro X hx hi ⟨s,hs,hdis,hblock⟩ G hG B hB b hDb hbT
  obtain ⟨hn1,hn2⟩ := max_le_iff.mp hn'
  set T := (n:ℝ)^(1/3:ℝ) with hTd
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hn1
  have hn : (n:ℝ) = T^3 := (cube_scale n).2.1
  have hj : 1/T ≤ γ/2 :=
    (div_le_iff₀ ht).mpr (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hn1)
  have hT1 : 1 ≤ T := by have : 0 < 1/d := by positivity
                         linarith
  have hdT : 1 ≤ d*T := by
    have : 1/d ≤ T := by linarith
    rw [div_le_iff₀ hd] at this; linarith
  have hm : 1 ≤ (n:ℝ)*(d/T) := by
    rw [hn,show T^3*(d/T) = T*(d*T) by field_simp]
    nlinarith
  have hG' : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hG
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hmesh : 2*T/(G:ℝ) ≤ ρ/2 := by
    rw [div_le_iff₀ hG']
    have h1 : 4/ρ*T ≤ G := (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le).trans hG
    have h2 := mul_le_mul_of_nonneg_left h1 hρ.le
    have h3 : ρ*(4/ρ*T) = 4*T := by field_simp
    linarith
  have hκb : 2 ≤ κ*b := by
    have h1 : 2/κ ≤ b := (le_max_right _ _).trans hDb
    rw [div_le_iff₀ hκ] at h1; linarith
  have hb0 : 0 < b := by linarith
  let J := ⌊κ*b⌋₊
  have hJ1 : (J:ℝ) ≤ κ*b := Nat.floor_le (by positivity)
  have hJ2 : κ*b/2 ≤ J := by have := Nat.lt_floor_add_one (κ*b); change κ*b < (J:ℝ)+1 at this; linarith
  have hJ3 : (J:ℝ)+1 ≤ b := by nlinarith
  have hJε : (J:ℝ)*(1/√((n:ℝ)*(d/T))) ≤ η/2 := by
    have hsd : 0 < √d := by positivity
    rw [block_sqrt ht hn,mul_one_div,div_le_iff₀ (by positivity)]
    calc (J:ℝ) ≤ κ*b := hJ1
      _ ≤ (η*√d/2)*T := by gcongr
      _ = _ := by ring
  let S (q : ℝ) := Finset.univ.filter fun i : Fin n => T*cdf (X i) ∈ Ioc q (q+d) ∧ |drift X B (X i)| ≤ J+1
  have hS (q : ℝ) (hq : q ∈ s) : J*(β*T*√d) ≤ ((S q).card:ℝ) := by
    have hgood := (hblock q hq).1.good a ht hn hj hA hi hx ⟨(hblock q hq).2.1,
      fun u hu ha => (hblock q hq).2.2 u (hu.mono le_rfl le_rfl (by nlinarith))
        fun t ht => (ha t ht).trans (by linarith)⟩
    obtain ⟨l,r,hl,hlr,hr,hk,hk',hl₀,hl₁,hr₁,hz,hcost⟩ :=
      hB.buffer_loss a hgood.1 (fun _ => id) hG0 ht hn hmesh (by rw [mul_zero]; positivity)
    obtain ⟨hu,ha⟩ := hB.valid.buffer_energy hl hlr hr hk hk' ht hn hx hcost hz
      hl₀ hl₁ hr₁ a.hd a.hd1 a.eta a.anchor a.energy a.swing
    exact shifted_crossings ht hn hd hm hx hi hβ (hblock q hq).2 hu ha J hJε
  have hSdis : (s : Set ℝ).PairwiseDisjoint S := by
    intro q hq q' hq' hne
    refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
    exact Set.disjoint_left.mp (hdis hq hq' hne) (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hsub : s.biUnion S ⊆ Finset.univ.filter fun i : Fin n => |drift X B (X i)| ≤ b := by
    intro i hi'
    obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2.2.trans hJ3⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hSdis] at hc
  have hc' : ∑ q ∈ s, ((S q).card:ℝ) ≤ ((Finset.univ.filter fun i : Fin n => |drift X B (X i)| ≤ b).card:ℝ) := by
    exact_mod_cast hc
  refine le_trans ?_ hc'
  calc _ = α*T*((κ*b/2)*(β*T*√d)) := by ring
    _ ≤ (s.card:ℝ)*(J*(β*T*√d)) := by gcongr
    _ = ∑ _ ∈ s, J*(β*T*√d) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hS

end OracleCount
