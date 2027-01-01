import FloorTame.Peak
import FloorTame.Vary

/-! # Intervals with little mass

Let D be a finite set of dyadic intervals with mass at most t. The squared Haar coefficients of f on D have at most the
sum C peak(f,t) (`light_sum`). Here f has finitely many monotone pieces, and C depends only on their number.

The proof: cut f off at the height H = 2 peak(t)/t. What is above H holds at most peak(t) of ∫f². Below H, the squared
distance of f from its average on I is at most t times the variation on I. The variations add up to at most C H, and
t H = 2 peak(t). -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.FloorTame
open TameRisk (L2Dens MonoPieces)
open Good

variable {f h : ℝ → ℝ} {t H : ℝ} {j k : ℕ}

/-- The variation on a dyadic interval. -/
def vary (h : ℝ → ℝ) (i : ℕ × ℕ) : ℝ := (eVariationOn h (Set.Icc ((i.2:ℝ)/2^i.1) (((i.2:ℝ)+1)/2^i.1))).toReal

theorem cell_icc (hk : k < 2^j) : Set.Icc ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j) ⊆ Set.Icc 0 1 := by
  have h2 : (0:ℝ) < 2^j := by positivity
  exact Set.Icc_subset_Icc (by positivity) ((div_le_one h2).mpr (by exact_mod_cast hk))

theorem vary_fin (hv : eVariationOn h (Set.Icc 0 1) ≠ ⊤) (hk : k < 2^j) :
    eVariationOn h (Set.Icc ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) ≠ ⊤ :=
  ((eVariationOn.mono h (cell_icc hk)).trans_lt (lt_top_iff_ne_top.mpr hv)).ne

theorem vary_split (hv : eVariationOn h (Set.Icc 0 1) ≠ ⊤) (hk : k < 2^j) :
    vary h (j,k) = vary h (j+1, 2*k) + vary h (j+1, 2*k+1) := by
  have h2 : (0:ℝ) < 2^j := by positivity
  have e0 : (((2*k:ℕ):ℝ))/2^(j+1) = (k:ℝ)/2^j := by push_cast; rw [pow_succ]; field_simp
  have e1 : (((2*k+1:ℕ):ℝ)+1)/2^(j+1) = ((k:ℝ)+1)/2^j := by push_cast; rw [pow_succ]; field_simp; ring
  have e2 : (((2*k:ℕ):ℝ)+1)/2^(j+1) = ((2*k+1:ℕ):ℝ)/2^(j+1) := by push_cast; ring
  have hk1 : 2*k < 2^(j+1) := by rw [pow_succ]; omega
  have hk2 : 2*k+1 < 2^(j+1) := by rw [pow_succ]; omega
  have e := eVariationOn.Icc_add_Icc h (s := Set.univ) (cell_lt (j+1) (2*k)).le
    ((cell_lt (j+1) (2*k+1)).le.trans' e2.le) (Set.mem_univ _)
  simp only [Set.univ_inter] at e
  have f1 := vary_fin hv hk1
  have f2 := vary_fin hv hk2
  simp only [vary]
  rw [← ENNReal.toReal_add f1 f2, ← e0, ← e1, ← e, e2]

/-- What f has above the height H. -/
def excess (f : ℝ → ℝ) (H x : ℝ) : ℝ := (f x - min (f x) H)^2

theorem excess_int (h : L2Dens f) (hH : 0 ≤ H) : IntegrableOn (excess f H) (Set.Ioc 0 1) := by
  refine h.int_two.mono' ((h.meas.sub (h.meas.min measurable_const)).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h0 := h.nonneg x
  rw [excess, Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : 0 ≤ min (f x) H := le_min h0 hH
  have h2 : min (f x) H ≤ f x := min_le_left _ _
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- **One interval with little mass.** -/
theorem light_rest (h : L2Dens f) (hH : 0 ≤ H) (hv : eVariationOn (fun x => min (f x) H) (Set.Icc 0 1) ≠ ⊤)
    (hk : k < 2^j) (hm : mass f (j,k) ≤ t) :
    rest f (j,k) ≤ 2*t*vary (fun x => min (f x) H) (j,k) + 2*mass (excess f H) (j,k) := by
  set g : ℝ → ℝ := fun x => min (f x) H with hg
  set S := Set.Icc ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j) with hS
  set V := vary g (j,k) with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have g0 (x) : 0 ≤ g x := le_min (h.nonneg x) hH
  have gf (x) : g x ≤ f x := min_le_left _ _
  have bd : BddBelow (g '' S) := ⟨0, by rintro _ ⟨x, -, rfl⟩; exact g0 x⟩
  have ne : (g '' S).Nonempty := ⟨_, _, Set.left_mem_Icc.mpr (cell_lt j k).le, rfl⟩
  set c := sInf (g '' S) with hc
  have c0 : 0 ≤ c := le_csInf ne (by rintro _ ⟨x, -, rfl⟩; exact g0 x)
  have osc (x) (hx : x ∈ S) : 0 ≤ g x - c ∧ g x - c ≤ V := by
    refine ⟨sub_nonneg.mpr (csInf_le bd ⟨x, hx, rfl⟩), ?_⟩
    have : g x - V ≤ c := le_csInf ne (by
      rintro _ ⟨y, hy, rfl⟩
      have h1 := eVariationOn.edist_le g hx hy
      have h2 := ENNReal.toReal_mono (vary_fin hv hk) h1
      rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq] at h2
      have h3 : |g x - g y| ≤ V := h2
      linarith [le_abs_self (g x - g y)])
    linarith
  calc rest f (j,k) ≤ mass (fun x => (f x - c)^2) (j,k) := rest_le_const h.int_one h.int_two hk c
    _ ≤ mass (fun x => (2*V)*f x + 2*excess f H x) (j,k) := by
        refine mass_mono (sub_sq_int h.int_one h.int_two c)
          ((h.int_one.const_mul _).add ((excess_int h hH).const_mul 2)) hk fun x hx => ?_
        obtain ⟨a1, a2⟩ := osc x ⟨hx.1.le, hx.2.le⟩
        have a3 := gf x
        have a4 : (g x - c)^2 ≤ V*f x := by
          rw [pow_two]; exact mul_le_mul a2 (by linarith) a1 hV0
        have a5 : excess f H x = (f x - g x)^2 := rfl
        change (f x - c)^2 ≤ 2*V*f x + 2*excess f H x
        rw [a5]
        nlinarith [sq_nonneg ((f x - g x) - (g x - c))]
    _ = 2*V*mass f (j,k) + 2*mass (excess f H) (j,k) := by
        rw [mass_add (h.int_one.const_mul _) ((excess_int h hH).const_mul 2) hk, mass_mul, mass_mul]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hm hV0
        linarith

/-! ### The sum over a set of intervals -/

/-- The sum of c over the next d levels below an interval, and the interval itself. -/
def below (c : ℕ × ℕ → ℝ) : ℕ → ℕ × ℕ → ℝ
  | 0, _ => 0
  | d+1, i => c i + (below c d (i.1+1, 2*i.2) + below c d (i.1+1, 2*i.2+1))

theorem below_sum (c : ℕ × ℕ → ℝ) (d : ℕ) : ∀ j, ∑ k ∈ range (2^j), below c d (j,k) =
    ∑ l ∈ range d, ∑ k ∈ range (2^(j+l)), c (j+l,k) := by
  induction d with
  | zero => intro j; simp [below]
  | succ d ih =>
    intro j
    simp only [below]
    rw [sum_add_distrib, ← sum_double (fun k => below c d (j+1,k)), ← pow_succ', ih (j+1), sum_range_succ', add_comm]
    simp only [add_zero]
    congr 1
    exact sum_congr rfl fun l _ => by rw [show j+1+l = j+(l+1) by ring]

theorem below_rest (h : L2Dens f) {c : ℕ × ℕ → ℝ} (hc : ∀ i, c i ≤ coef f i ^ 2) (d : ℕ) : ∀ j k, k < 2^j →
    below c d (j,k) ≤ rest f (j,k) := by
  induction d with
  | zero => intro j k hk; exact rest_nonneg h hk
  | succ d ih =>
    intro j k hk
    have h1 := ih (j+1) (2*k) (by rw [pow_succ]; omega)
    have h2 := ih (j+1) (2*k+1) (by rw [pow_succ]; omega)
    have h3 := rest_split h hk
    have h4 := hc (j,k)
    change c (j,k) + (below c d (j+1,2*k) + below c d (j+1,2*k+1)) ≤ _
    linarith

/-- If B adds up over the halves and bounds the squared distance on each interval of D, it bounds the sum over D. -/
theorem below_le (h : L2Dens f) {D : Finset (ℕ × ℕ)} {B : ℕ × ℕ → ℝ} (h0 : ∀ j k, k < 2^j → 0 ≤ B (j,k))
    (hB : ∀ j k, k < 2^j → B (j,k) = B (j+1,2*k) + B (j+1,2*k+1))
    (hD : ∀ j k, k < 2^j → (j,k) ∈ D → rest f (j,k) ≤ B (j,k)) (d : ℕ) : ∀ j k, k < 2^j →
    below (fun i => if i ∈ D then coef f i ^ 2 else 0) d (j,k) ≤ B (j,k) := by
  induction d with
  | zero => intro j k hk; exact h0 j k hk
  | succ d ih =>
    intro j k hk
    by_cases hi : (j,k) ∈ D
    · refine (below_rest h (fun i => ?_) (d+1) j k hk).trans (hD j k hk hi)
      split_ifs
      exacts [le_rfl, sq_nonneg _]
    · have h1 := ih (j+1) (2*k) (by rw [pow_succ]; omega)
      have h2 := ih (j+1) (2*k+1) (by rw [pow_succ]; omega)
      rw [hB j k hk]
      simp only [below, ite_eq_right hi, zero_add]
      exact add_le_add h1 h2

theorem coef_sum_le (h : L2Dens f) {D : Finset (ℕ × ℕ)} {B : ℕ × ℕ → ℝ} (hk : ∀ i ∈ D, i.2 < 2^i.1)
    (h0 : ∀ j k, k < 2^j → 0 ≤ B (j,k)) (hB : ∀ j k, k < 2^j → B (j,k) = B (j+1,2*k) + B (j+1,2*k+1))
    (hD : ∀ j k, k < 2^j → (j,k) ∈ D → rest f (j,k) ≤ B (j,k)) : ∑ i ∈ D, coef f i ^ 2 ≤ B (0,0) := by
  classical
  set c : ℕ × ℕ → ℝ := fun i => if i ∈ D then coef f i ^ 2 else 0 with hc
  set d := D.sup Prod.fst + 1
  have h1 := below_sum c d 0
  have h2 : below c d (0,0) ≤ B (0,0) := below_le h h0 hB hD d 0 0 (by simp)
  simp only [pow_zero, range_one, sum_singleton, zero_add] at h1
  rw [h1] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [sum_sigma' (range d) (fun l => range (2^l)) fun l k => c (l,k)]
  have h3 : ∑ i ∈ D, coef f i ^ 2 = ∑ i ∈ D, c i := sum_congr rfl fun i hi => (ite_eq_left hi).symm
  rw [h3]
  refine sum_of_injOn (fun i => (⟨i.1, i.2⟩ : Σ _ : ℕ, ℕ)) (fun a _ b _ e => ?_) (fun i hi => ?_) (fun x _ hx => ?_)
    fun i _ => rfl
  · simp only [Sigma.mk.injEq, heq_eq_eq] at e; exact Prod.ext e.1 e.2
  · simp only [coe_sigma, Set.mem_sigma_iff, coe_range, Set.mem_Iio]
    exact ⟨Nat.lt_succ_of_le (le_sup (f := Prod.fst) hi), hk i hi⟩
  · exact ite_eq_right fun hi => hx ⟨_, hi, rfl⟩

/-- **Intervals with mass at most t.** -/
theorem light_sum (h : L2Dens f) (hp : MonoPieces f) : ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → t ≤ 1 → ∀ D : Finset (ℕ × ℕ),
    (∀ i ∈ D, i.2 < 2^i.1 ∧ mass f i ≤ t) → ∑ i ∈ D, coef f i ^ 2 ≤ C * peak f t := by
  obtain ⟨C, hC, hv⟩ := vary_cap h.nonneg hp
  refine ⟨4*C+2, by positivity, fun t ht ht1 D hD => ?_⟩
  have hP := peak_pos h ht ht1
  set H := 2*peak f t/t with hH
  have hH0 : 0 ≤ H := by positivity
  have hv := hv H hH0
  have hfin : eVariationOn (fun x => min (f x) H) (Set.Icc 0 1) ≠ ⊤ := (hv.trans_lt ENNReal.ofReal_lt_top).ne
  have io := excess_int h hH0
  refine (coef_sum_le h (B := fun i => 2*t*vary (fun x => min (f x) H) i + 2*mass (excess f H) i) (fun i hi => (hD i hi).1)
    (fun j k _ => ?_) (fun j k hk => ?_) fun j k hk hi => light_rest h hH0 hfin hk (hD _ hi).2).trans ?_
  · have a1 : 0 ≤ vary (fun x => min (f x) H) (j,k) := ENNReal.toReal_nonneg
    have a2 : 0 ≤ mass (excess f H) (j,k) := setIntegral_nonneg (cell_meas _) fun _ _ => sq_nonneg _
    positivity
  · rw [vary_split hfin hk, mass_split io hk]; ring
  · have a1 : vary (fun x => min (f x) H) (0,0) ≤ C*H := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
      rw [ENNReal.toReal_ofReal (by positivity)] at this
      simpa [vary] using this
    have hm : MeasurableSet {x | H < f x} := measurableSet_lt measurable_const h.meas
    have a2 : mass (excess f H) (0,0) ≤ peak f t := by
      have e : mass (excess f H) (0,0) = ∫ x in Set.Ioc (0:ℝ) 1, excess f H x := by simp [mass, cell]
      rw [e]
      refine le_trans ?_ (le_peak h Set.inter_subset_left (measurableSet_Ioc.inter hm) (above_mass h ht ht1 hH))
      rw [← setIntegral_indicator hm]
      refine setIntegral_mono_on io (h.int_two.indicator hm) measurableSet_Ioc fun x _ => ?_
      by_cases hx : x ∈ {x | H < f x}
      · rw [Set.indicator_of_mem hx]
        have hx' : H < f x := hx
        rw [excess, min_eq_right hx'.le]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      · rw [Set.indicator_of_notMem hx, excess, min_eq_left (not_lt.mp hx)]; simp
    have e : t*H = 2*peak f t := by rw [hH]; field_simp
    calc _ ≤ 2*t*(C*H) + 2*peak f t := by gcongr
      _ = 2*C*(t*H) + 2*peak f t := by ring
      _ = _ := by rw [e]; ring

end OracleCount.PrunedTree.FloorTame
