module
public import RegularSecond.AIC.Joint

/-! # Very fine grids in the squared-error comparison
See oracle/notes/regular-ranking.md section 15.3. -/
open MeasureTheory Finset
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

variable {n m k : ℕ} {f f' : ℝ → ℝ}

def hits (m : ℕ) (X : Fin n → ℝ) (j : ℕ) :=
  univ.filter fun i => bin (1/m) 0 (X i) = (j:ℤ)

theorem hits_card (m : ℕ) (X : Fin n → ℝ) (J : Finset ℕ) :
    #(J.biUnion (hits m X)) = ∑ j ∈ J, #(hits m X j) := by
  apply card_biUnion
  intro i _ j _ hij
  refine disjoint_left.mpr fun a ha hb => hij ?_
  exact_mod_cast (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2

theorem hits_total (m : ℕ) (X : Fin n → ℝ) :
    ∑ j ∈ range m, #(hits m X j) ≤ n := by
  rw [← hits_card]
  simpa using card_le_univ ((range m).biUnion (hits m X))

def crowded (k m n : ℕ) : Set (Fin n → ℝ) :=
  {X | ∃ J ∈ (range m).powersetCard k, 2*k ≤ ∑ j ∈ J, #(hits m X j)}

theorem sparse (hk : 0 < k) (hm : k ≤ m) {X : Fin n → ℝ}
    (hx : X ∉ crowded k m n) :
    ∑ j ∈ range m, (#(hits m X j))^2 ≤ n + k*(2*k)^2 := by
  let c := fun j => #(hits m X j)
  let J := (range m).filter fun j => 2 ≤ c j
  have hj : #J ≤ k := by
    by_contra! h
    obtain ⟨s,hs,he⟩ := exists_subset_card_eq h.le
    apply hx
    refine ⟨s,mem_powersetCard.mpr ⟨hs.trans (filter_subset _ _),he⟩,?_⟩
    have a := sum_le_sum (s := s) (f := fun _ => 2) (g := c)
      (fun j hj => (mem_filter.mp (hs hj)).2)
    simpa [he, mul_comm] using a
  have hc (j : ℕ) (h : j ∈ range m) : c j ≤ 2*k := by
    obtain ⟨s,a,b,e⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr h)
      (by simp; omega : #({j} : Finset ℕ) ≤ k) (by simpa using hm)
    by_contra! g
    exact hx ⟨s,mem_powersetCard.mpr ⟨b,e⟩,g.le.trans
      (single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (a (mem_singleton_self _)))⟩
  calc
    _ ≤ ∑ j ∈ range m, (c j + if 2 ≤ c j then (2*k)^2 else 0) := by
      refine sum_le_sum fun j h => ?_
      change c j ^ 2 ≤ _
      split
      · exact (Nat.pow_le_pow_left (hc j h) 2).trans (Nat.le_add_left _ _)
      · have : c j = 0 ∨ c j = 1 := by omega
        rcases this with a|a <;> simp [a]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
      exact Nat.add_le_add (hits_total m X) (Nat.mul_le_mul_right _ hj)

theorem crowded_measurable (k m n : ℕ) : MeasurableSet (crowded k m n) := by
  unfold crowded
  simp only [Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iUnion fun J => MeasurableSet.inter (by simp) ?_
  exact measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun j _ =>
    measurable_count (1/m) 0 n (j:ℤ))

theorem crowded_bound (hf : UnitH1 f f') {F : ℝ} (hF : 0 ≤ F) (hb : ∀ x, f x ≤ F)
    (hm : 0 < m) (n k : ℕ) :
    sampleLaw f n (crowded k m n) ≤
      ENNReal.ofReal ((m:ℝ)^k * ((n:ℝ)^(2*k) * (k*(F/m))^(2*k))) := by
  let μ := volume.withDensity fun x => ENNReal.ofReal (f x)
  have : IsProbabilityMeasure μ := hf.isProbability
  let U := fun J : Finset ℕ => ⋃ j ∈ J, cell (1/m) 0 (j:ℤ)
  let B := fun (J : Finset ℕ) (I : Finset (Fin n)) =>
    (I : Set (Fin n)).pi (fun _ => U J)
  let Js := (range m).powersetCard k
  let Is := (univ : Finset (Fin n)).powersetCard (2*k)
  have cover : crowded k m n ⊆ ⋃ J ∈ Js, ⋃ I ∈ Is, B J I := by
    rintro X ⟨J,hJ,h⟩
    rw [← hits_card] at h
    obtain ⟨I,hi,e⟩ := exists_subset_card_eq h
    refine Set.mem_iUnion₂.mpr ⟨J,hJ,Set.mem_iUnion₂.mpr
      ⟨I,mem_powersetCard.mpr ⟨subset_univ _,e⟩,?_⟩⟩
    intro i hI
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp (hi hI)
    exact Set.mem_iUnion₂.mpr ⟨j,hj,(bin_eq_iff (by positivity)).mp (mem_filter.mp hx).2⟩
  have cellmass (j : ℕ) : μ (cell (1/m) 0 (j:ℤ)) ≤ ENNReal.ofReal (F/m) := by
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    exact (hf.law_real (measurableSet_cell _ _ _)).trans_le (hf.pr_le hm hb j)
  have hit (J : Finset ℕ) (hj : J ∈ Js) :
      μ (U J) ≤ ENNReal.ofReal (k*(F/m)) := by
    refine (measure_biUnion_finset_le J _).trans ((sum_le_sum fun j _ => cellmass j).trans ?_)
    rw [sum_const, (mem_powersetCard.mp hj).2, nsmul_eq_mul, ENNReal.ofReal_mul
      (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have pb (J : Finset ℕ) (hj : J ∈ Js) (I : Finset (Fin n)) (hi : I ∈ Is) :
      sampleLaw f n (B J I) ≤ ENNReal.ofReal ((k*(F/m))^(2*k)) := by
    change Measure.pi (fun _ : Fin n => μ) ((I : Set (Fin n)).pi (fun _ => U J)) ≤ _
    rw [Measure.pi_pi_finset, prod_const, (mem_powersetCard.mp hi).2,
      ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left (hit J hj) _
  have bound (J : Finset ℕ) (hj : J ∈ Js) :
      sampleLaw f n (⋃ I ∈ Is, B J I) ≤
        ENNReal.ofReal ((n:ℝ)^(2*k) * (k*(F/m))^(2*k)) := by
    refine (measure_biUnion_finset_le Is _).trans ((sum_le_sum (pb J hj)).trans ?_)
    rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity : 0 ≤ (n:ℝ)), ENNReal.ofReal_natCast]
    refine mul_le_mul_left ?_ _
    simp only [Is,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_le_pow n (2*k)
  refine (measure_mono cover).trans ((measure_biUnion_finset_le Js _).trans
    ((sum_le_sum bound).trans ?_))
  rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity : 0 ≤ (m:ℝ)^k),
    ENNReal.ofReal_pow (by positivity : 0 ≤ (m:ℝ)), ENNReal.ofReal_natCast]
  refine mul_le_mul_left ?_ _
  simp only [Js,card_powersetCard,card_range]
  exact_mod_cast Nat.choose_le_pow m k

end OracleCount.RegularSecond.AIC
