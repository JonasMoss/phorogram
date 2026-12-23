module

public import GridCounts.Strip
public import H1Counts.Cross

/-! # Crossings of all small vertical shifts of the fitted curve

The crossing theorem for one curve is applied to J shifts of the same curve. A jump crosses at most
one shift, so there are J times as many observations with drift at most J + 1. The set D of bad
times is fixed. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {x T p d lo hi A B η β : ℝ} {P : Bins}
  {allowed : ℝ → Prop} {D : Set ℝ}

private theorem mid_drift (h : Dens f g) (s : Spot f lo hi A B) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hd : 0 < d) (hm : 1 ≤ (n:ℝ)*(d/T)) (hX : Reg f X)
    (hx : x ∈ Icc A B) (hw : prim f x ∈ Ioc (p/T) (p/T+d/T)) (P : Bins) :
    preState (1/√((n:ℝ)*(d/T))) (windowJumps (p/T) (d/T) (times f X))
        ((prim f x-p/T)/(d/T)) - midCurve f X P T A B p d ((prim f x-p/T)/(d/T)) =
      drift X P x / √((n:ℝ)*(d/T)) := by
  have hleft : leftCDF X x = before (times f X) (prim f x) / n := by
    change leftCDF X x = (∑ i, if prim f (X i) < prim f x then (1:ℝ) else 0) / n
    simp_rw [fun i => h.lt_iff (y := X i) (s.fpos hx)]
    rfl
  have hpre := window_preState hX.inj (div_pos hd hT) hm hw
  change preState (1/√((n:ℝ)*(d/T))) (windowJumps (p/T) (d/T) (times f X))
    ((prim f x-p/T)/(d/T)) = (before (times f X) (prim f x) - (n:ℝ)*prim f x -
    ((∑ i, if (times f X).2 i ≤ p/T then (1:ℝ) else 0) - (n:ℝ)*(p/T))) / √((n:ℝ)*(d/T)) at hpre
  rw [hpre, midCurve, show p+d*((prim f x-p/T)/(d/T)) = T*prim f x by field_simp; ring,
    s.curve_eq h hT hx, drift, hleft, batchZ, block_sqrt hT hn, hn]
  field_simp
  ring

theorem shift_cross (h : Dens f g) (s : Spot f lo hi A B) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hd : 0 < d) (hm : 1 ≤ (n:ℝ)*(d/T)) (hX : Reg f X) (hA : T*prim f A ≤ p)
    (hB : p+d ≤ T*prim f B) (hβ : 0 < β)
    (hg : GoodOff η β (1/√((n:ℝ)*(d/T))) D (windowJumps (p/T) (d/T) (times f X)))
    (hu : HasEnergyOn (midCurve f X P T A B p d) 0 1 ((η/2)^2))
    (ha : ∀ t ∈ Icc (0:ℝ) 1, |midCurve f X P T A B p d t| ≤ η/2)
    (J : ℕ) (hJ : (J:ℝ)*(1/√((n:ℝ)*(d/T))) ≤ η/2) :
    J*(β*T*√d) ≤ ((Finset.univ.filter fun i : Fin n => T*prim f (X i) ∈ Ioc p (p+d) ∧
      (T*prim f (X i) - p)/d ∉ D ∧ |drift X P (X i)| ≤ J+1).card:ℝ) := by
  let S := √((n:ℝ)*(d/T))
  let ε := 1/S
  let τ := windowJumps (p/T) (d/T) (times f X)
  let u := midCurve f X P T A B p d
  let C (j : ℕ) := (crossings ε β τ (fun x => u x + j*ε)).filter (· ∉ D)
  have hS : 0 < S := sqrt_pos.mpr (zero_lt_one.trans_le hm)
  have hε : 0 < ε := by unfold ε; positivity
  have hcard (j : ℕ) (hj : j ∈ Finset.range J) : β*T*√d ≤ ((C j).card:ℝ) := by
    have hjJ : (j:ℝ)*ε ≤ η/2 := by
      have : (j:ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.mp hj).le
      exact (mul_le_mul_of_nonneg_right this hε.le).trans hJ
    have hj0 : 0 ≤ (j:ℝ)*ε := by positivity
    have h := hg.2 (fun x => u x + j*ε)
      ((HasEnergyOn.add_const hu _).mono le_rfl le_rfl (by nlinarith)) (by
        intro t ht
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg hj0]
        linarith [ha t ht])
    change β/(1/S) ≤ ((C j).card:ℝ) at h
    unfold S at h
    rw [div_div_eq_mul_div, div_one, block_sqrt hT hn, ← mul_assoc] at h
    exact h
  have hcross {j : ℕ} {t : ℝ} (ht : t ∈ C j) : t ∈ τ ∧ t ∉ D ∧
      preState ε τ t - u t < j*ε ∧ j*ε < preState ε τ t - u t + ε := by
    obtain ⟨ht, htD⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', h1, h2⟩ := Finset.mem_filter.mp ht
    rw [postState_eq, ite_eq_left ht'] at h2
    have : 0 < β*ε := by positivity
    exact ⟨ht', htD, by linarith, by linarith⟩
  have hdis : ((Finset.range J : Finset ℕ) : Set ℕ).PairwiseDisjoint C := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun t hti htj => ?_
    obtain ⟨-, -, h1, h2⟩ := hcross hti
    obtain ⟨-, -, h3, h4⟩ := hcross htj
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have h5 : ((i+1:ℕ):ℝ) ≤ j := by exact_mod_cast h
      push_cast at h5
      have := mul_le_mul_of_nonneg_right h5 hε.le
      linarith
    · have h5 : ((j+1:ℕ):ℝ) ≤ i := by exact_mod_cast h
      push_cast at h5
      have := mul_le_mul_of_nonneg_right h5 hε.le
      linarith
  let R := (Finset.range J).biUnion C
  have hR : J*(β*T*√d) ≤ (R.card:ℝ) := by
    unfold R
    rw [Finset.card_biUnion hdis]
    push_cast
    calc _ = ∑ _ ∈ Finset.range J, β*T*√d := by simp
      _ ≤ _ := Finset.sum_le_sum hcard
  refine hR.trans ?_
  have hsub : R ⊆ (Finset.univ.filter fun i : Fin n => T*prim f (X i) ∈ Ioc p (p+d) ∧
      (T*prim f (X i) - p)/d ∉ D ∧ |drift X P (X i)| ≤ J+1).image
        (fun i => (prim f (X i)-p/T)/(d/T)) := by
    intro t ht
    obtain ⟨j, hj, hj'⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hmem, hD, h1, h2⟩ := hcross hj'
    unfold τ windowJumps at hmem
    rw [ite_eq_left hX.inj] at hmem
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hmem
    have hw : prim f (X i) ∈ Ioc (p/T) (p/T+d/T) := (Finset.mem_filter.mp hi').2
    have hw' : T*prim f (X i) ∈ Ioc p (p+d) := by
      rw [← add_div] at hw
      exact ⟨by rw [mul_comm]; exact (div_lt_iff₀ hT).mp hw.1,
        by rw [mul_comm]; exact (le_div_iff₀ hT).mp hw.2⟩
    have hAB : X i ∈ Icc A B := by
      constructor
      · by_contra! hlt
        have := mul_le_mul_of_nonneg_left (h.mono hlt.le) hT.le
        linarith [hw'.1]
      · by_contra! hlt
        have := mul_lt_mul_of_pos_left
          (h.prim_lt hlt (.inl (s.fpos (right_mem_Icc.mpr s.lt.le)))) hT
        linarith [hw'.2]
    have eD : (T*prim f (X i) - p)/d = ((times f X).2 i - p/T)/(d/T) := by
      change _ = (prim f (X i) - p/T)/(d/T); field_simp
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw',
      by rw [eD]; exact hD, ?_⟩, rfl⟩
    have eq : preState ε τ ((prim f (X i)-p/T)/(d/T)) - u ((prim f (X i)-p/T)/(d/T)) =
      drift X P (X i)/S := mid_drift h s hT hn hd hm hX hAB hw P
    change preState ε τ ((prim f (X i)-p/T)/(d/T)) - u ((prim f (X i)-p/T)/(d/T)) < _ at h1
    change _ < preState ε τ ((prim f (X i)-p/T)/(d/T)) - u ((prim f (X i)-p/T)/(d/T)) + ε at h2
    rw [eq] at h1 h2
    have e1 : (j:ℝ)*ε = j/S := by unfold ε; ring
    have e2 : drift X P (X i)/S+ε = (drift X P (X i)+1)/S := by unfold ε; ring
    rw [e1] at h1 h2
    rw [e2] at h2
    have h3 := (div_lt_div_iff_of_pos_right hS).mp h1
    have h4 := (div_lt_div_iff_of_pos_right hS).mp h2
    have h5 : (j:ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.mp hj).le
    have h6 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le

end OracleCount.GridH1
