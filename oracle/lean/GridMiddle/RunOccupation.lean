module

public import GridMiddle.Affine
public import GridMiddle.Excursion

/-! Apply the simultaneous line bound on a run chosen by the fit.
The first hit fixes the intercept. The height there fixes the slope. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

variable {n G D k : ℕ} {X : Fin n → ℝ} {B : Bins} {L R C h A : ℝ}

theorem partition_increment {allowed : ℝ → Prop} (fit : PartitionOn allowed B) {x y c δ : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (ho : ∀ z ∈ Ioo x y, |histogram X B z - c| ≤ δ) :
    |(∫ z in (0:ℝ)..y, histogram X B z) - (∫ z in (0:ℝ)..x, histogram X B z) -
      c*(y-x)| ≤ δ*(y-x) := by
  have ht {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
      IntervalIntegrable (histogram X B) volume u v := by
    apply (fit.histogram_integrable X).mono_set
    rw [uIcc_of_le huv,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hu hv
  have hi := ht hx hxy hy
  rw [← intervalIntegral.integral_add_adjacent_intervals (ht le_rfl hx (hxy.trans hy)) hi,
    add_sub_cancel_left]
  have hu := intervalIntegral.integral_mono_on_of_le_Ioo hxy hi
    (intervalIntegrable_const (c := c+δ)) (by
      intro z hz; linarith [(abs_le.mp (ho z hz)).2])
  have hl := intervalIntegral.integral_mono_on_of_le_Ioo hxy
    (intervalIntegrable_const (c := c-δ)) hi (by
      intro z hz; linarith [(abs_le.mp (ho z hz)).1])
  rw [intervalIntegral.integral_const,smul_eq_mul] at hu hl
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem fit_increment (fit : GridMinimizer X G B) {x y c δ : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (ho : ∀ z ∈ Ioo x y, |histogram X B z - c| ≤ δ) :
    |(∫ z in (0:ℝ)..y, histogram X B z) - (∫ z in (0:ℝ)..x, histogram X B z) -
      c*(y-x)| ≤ δ*(y-x) :=
  partition_increment fit.valid hx hxy hy ho

theorem line_error (fit : GridMinimizer X G B) (hn : 0 < n) (hg : 0 < G)
    (hh : 1 ≤ h) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ G)
    (hi0 : |drift X B ((i:ℝ)/G)| ≤ h)
    {c δ : ℝ} (hc : 0 ≤ c)
    (ho : ∀ z ∈ Ioo ((i:ℝ)/G) ((j:ℝ)/G), |histogram X B z - c| ≤ δ)
    (hd : n*δ*((j:ℝ)/G-(i:ℝ)/G) ≤ h) :
    |(gridCum X G j:ℝ) - gridLine G i (gridCum X G i) ⌊n*c⌋₊ j - drift X B ((j:ℝ)/G)| ≤ 3*h := by
  have hg' : (0:ℝ) < G := by exact_mod_cast hg
  have hx : (0:ℝ) ≤ (i:ℝ)/G := by positivity
  have hxy : (i:ℝ)/G ≤ (j:ℝ)/G := by gcongr
  have hy : (j:ℝ)/G ≤ 1 := (div_le_one hg').mpr (by exact_mod_cast hj)
  have hi := fit_increment fit hx hxy hy ho
  have hh' : (0:ℝ) < n := by exact_mod_cast hn
  have eq (a : ℕ) : drift X B ((a:ℝ)/G) = (gridCum X G a:ℝ) -
      n*(∫ z in (0:ℝ)..((a:ℝ)/G), histogram X B z) := by
    rw [drift,leftCDF_gridCum,mul_sub,mul_div_cancel₀ _ hh'.ne']
  rw [eq] at hi0
  rw [eq]
  have hm := mul_le_mul_of_nonneg_left hi hh'.le
  rw [← mul_assoc] at hm
  have hm' := hm.trans hd
  rw [← abs_of_pos hh',← abs_mul] at hm'
  have hf := Nat.floor_le (mul_nonneg hh'.le hc)
  have hf' := Nat.lt_floor_add_one ((n:ℝ)*c)
  have hw := sub_nonneg.mpr hxy
  unfold gridLine
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hi0).1,(abs_le.mp hi0).2,(abs_le.mp hm').1,(abs_le.mp hm').2,hh,hx,hy,hw,
    mul_le_mul_of_nonneg_right hf hw,mul_le_mul_of_nonneg_right hf'.le hw]

theorem near_line (fit : GridMinimizer X G B) (hn : 0 < n) (hg : 0 < G)
    (hh : 1 ≤ h) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ G)
    (hi0 : |drift X B ((i:ℝ)/G)| ≤ h) (hj0 : |drift X B ((j:ℝ)/G)| ≤ h)
    {c δ : ℝ} (hc : 0 ≤ c)
    (ho : ∀ z ∈ Ioo ((i:ℝ)/G) ((j:ℝ)/G), |histogram X B z - c| ≤ δ)
    (hd : n*δ*((j:ℝ)/G-(i:ℝ)/G) ≤ h) :
    |(gridCum X G j:ℝ) - gridLine G i (gridCum X G i) ⌊n*c⌋₊ j| ≤ 4*h := by
  have he := line_error fit hn hg hh hij hj hi0 hc ho hd
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hj0).1,(abs_le.mp hj0).2]

/-- At most one line budget of sites from any short piece of a flat run.
No union over partitions or choices of the set S is needed. -/
theorem run_occupation (fit : GridMinimizer X G B) (hn : 0 < n) (hg : 0 < G)
    (hh : 1 ≤ h) (lines : LinesBounded X G k (4*h) C)
    (hr : R ≤ 1) (ha : 0 < A) (hd : A^2/(16*n) ≤ h)
    (osc : ∀ x ∈ Ico L R, ∀ y ∈ Ico L R, |histogram X B x - histogram X B y| ≤ A/n/128)
    (height : ∀ x ∈ Ico L R, histogram X B x ∈ Icc (0:ℝ) 2)
    (S : Finset ℕ) (hs : ∀ i ∈ S, (i:ℝ)/G ∈ Ico L R ∧ |drift X B ((i:ℝ)/G)| ≤ h)
    (short : ∀ i ∈ S, ∀ j ∈ S, (j:ℝ)/G-(i:ℝ)/G ≤ 2*A/n)
    (hD : 2*A*G/n ≤ D) :
    S.card ≤ k*hitBudget C n G (min G D) (4*h) := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  let i := S.min' hne
  have hi : i ∈ S := S.min'_mem hne
  have hg' : (0:ℝ) < G := by exact_mod_cast hg
  have hG (j) (hj : j ∈ S) : j ≤ G := by
    have hx := (hs j hj).1.2.le.trans hr
    exact_mod_cast (div_le_one hg').mp hx
  let c := histogram X B ((i:ℝ)/G)
  have hc : c ∈ Icc (0:ℝ) 2 := height _ (hs i hi).1
  have hb : ⌊(n:ℝ)*c⌋₊ ≤ 2*n := by
    have hf := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hc.1)
    have hx : (⌊(n:ℝ)*c⌋₊:ℝ) ≤ 2*n := by
      linarith [mul_le_mul_of_nonneg_left hc.2 (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast hx
  refine le_trans (Finset.card_le_card ?_) (lines _ (min_le_left G D) i (hG i hi)
    _ (gridCum_le X G i) _ hb)
  intro j hj
  have hij : i ≤ j := S.min'_le _ hj
  have hw := short i hi j hj
  have hji : j ≤ i + D := by
    rw [← sub_div,div_le_iff₀ hg'] at hw
    have hj' : (j:ℝ) ≤ i+D := by
      rw [div_mul_eq_mul_div] at hw
      linarith
    exact_mod_cast hj'
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hij,le_min (hG j hj) (by
    have := hG j hj; omega)⟩,?_⟩
  refine near_line (δ := A/n/128) fit hn hg hh hij (hG j hj) (hs i hi).2 (hs j hj).2 hc.1 ?_ ?_
  · intro z hz
    exact osc z ⟨(hs i hi).1.1.trans hz.1.le,hz.2.trans (hs j hj).1.2⟩ _ (hs i hi).1
  · refine le_trans (mul_le_mul_of_nonneg_left hw (by positivity)) (le_trans ?_ hd)
    field_simp
    nlinarith

/-- The signs are those of P-N. No restriction on where the two excursions
occur within the forward interval, apart from their order. -/
def Excursions (X : Fin n → ℝ) (B : Bins) (t U d : ℝ) : Prop :=
  ∃ x y : ℝ, t ≤ x ∧ x ≤ y ∧ y ≤ t+U/n ∧ -drift X B x < 0 ∧ 2*d ≤ -drift X B y

/-- Every site with the required excursions belongs to one of two short
end intervals. Each end uses the same simultaneous occupation bound. -/
theorem run_ends (fit : GridMinimizer X G B) (hx : ∀ i, 0 ≤ X i)
    (hn : 0 < n) (hg : 0 < G) (hh : 1 ≤ h) (lines : LinesBounded X G k (4*h) C)
    (hl : 0 ≤ L) (hr : R ≤ 1) (kl : IsKnot B L) (kr : IsKnot B R) (gr : OnGrid G R)
    (ha : 0 < A) (hmesh : 2*((n:ℝ)/G) ≤ A^2/(16*n)) (hd : A^2/(16*n) ≤ h)
    (osc : ∀ x ∈ Ico L R, ∀ y ∈ Ico L R, |histogram X B x - histogram X B y| ≤ A/n/128)
    (height : ∀ x ∈ Ico L R, histogram X B x ∈ Icc (0:ℝ) 2)
    (S : Finset ℕ) (hs : ∀ i ∈ S, (i:ℝ)/G ∈ Ico L R ∧ |drift X B ((i:ℝ)/G)| ≤ h)
    (he : ∀ i ∈ S, Excursions X B ((i:ℝ)/G) A (A^2/(16*n)))
    (hD : 2*A*G/n ≤ D) :
    S.card ≤ 2*(k*hitBudget C n G (min G D) (4*h)) := by
  let U := S.filter fun i : ℕ => (i:ℝ)/G-L < A/n
  let V := S.filter fun i : ℕ => R-(i:ℝ)/G < 2*A/n
  have sub : S ⊆ U ∪ V := by
    intro i hi
    obtain ⟨x,y,ht,hxy,hy,h1,h2⟩ := he i hi
    rcases excursion_end fit hx hn hg hl hr kl kr gr ha osc (by norm_num : (0:ℝ) ≤ 2)
        (fun z hz => (height z hz).2) hmesh ht hxy hy h1 h2 with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  rw [two_mul]
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (run_occupation fit hn hg hh lines hr ha hd osc height U
      (fun i hi => hs i (Finset.mem_filter.mp hi).1) ?_ hD)
    (run_occupation fit hn hg hh lines hr ha hd osc height V
      (fun i hi => hs i (Finset.mem_filter.mp hi).1) ?_ hD)))
  · intro i hi j hj
    rw [mul_div_assoc]
    linarith [(hs i (Finset.mem_filter.mp hi).1).1.1,(Finset.mem_filter.mp hj).2,
      show 0 < A/n by positivity]
  · intro i hi j hj
    linarith [(hs j (Finset.mem_filter.mp hj).1).1.2,(Finset.mem_filter.mp hi).2]

end OracleCount.GridMiddle
