module
public import ManyFits.Family
import SharpCount.UpsLimitLoss
import H1Counts.Upper
import Mathlib.Tactic

/-! The mean of the extra loss. Only fourth moments of single bin counts are used. -/
open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.ManyFits
variable {f g : ℝ → ℝ} {n G q s L K : ℕ} {S l r : ℝ}

theorem mass_le (hD : Dens f g) (hS : ∀ x, f x ≤ S) (h : l ≤ r) :
    prim f r-prim f l ≤ S*(r-l) := by
  rw [prim_sub hD.cont]
  have := intervalIntegral.integral_mono_on h (hD.cont.intervalIntegrable l r (μ := volume))
    intervalIntegrable_const fun x _ => hS x
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at this

theorem nz_mean (hD : Dens f g) (hS : ∀ x, f x ≤ S) (hn : 0 < n) (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 1) : Integrable (fun X => nz f X l r) (iidLaw (densLaw f) n) ∧
      (∫ X, nz f X l r ∂iidLaw (densLaw f) n) ≤ S/n := by
  obtain ⟨h1,h2⟩ := hD.mass_var hn hl hlr.le hr
  have hd : 0 < r-l := sub_pos.mpr hlr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨h1.div_const _,?_⟩
  unfold nz
  rw [integral_div,div_le_iff₀ hd]
  refine h2.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mass_le hD hS hlr.le) hn'.le

theorem nz_square (hD : Dens f g) (hS : ∀ x, f x ≤ S) (hn : 0 < n) (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 1) (hw : 1 ≤ n*(r-l)) : Integrable (fun X => nz f X l r^2) (iidLaw (densLaw f) n) ∧
      (∫ X, nz f X l r^2 ∂iidLaw (densLaw f) n) ≤ 288*(1+S^2)/n^2 := by
  obtain ⟨h1,h2⟩ := SharpCount.mass_fourth hD hn hl hlr.le hr
  have hd : 0 < r-l := sub_pos.mpr hlr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e (X : Fin n → ℝ) : nz f X l r^2 = massErr f X l r^4/(r-l)^2 := by
    unfold nz; rw [div_pow,← pow_mul]
  simp_rw [e]
  refine ⟨h1.div_const _,?_⟩
  rw [integral_div,div_le_iff₀ (by positivity)]
  refine h2.trans ?_
  have hp0 : 0 ≤ prim f r-prim f l := sub_nonneg.mpr (hD.mono hlr.le)
  have hp := mass_le hD hS hlr.le
  set p := prim f r-prim f l
  set d := r-l
  have h3 : 1+n*p ≤ (n*d)*(1+S) := by nlinarith [mul_le_mul_of_nonneg_left hp hn'.le]
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  have h5 : (1+S)^2 ≤ 2*(1+S^2) := by nlinarith [sq_nonneg (1-S)]
  have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (n*d))
  rw [div_le_iff₀ (by positivity)]
  have e2 : 288*(1+S^2)/(n:ℝ)^2*d^2*n^4 = 144*((n*d)^2*(2*(1+S^2))) := by field_simp; ring
  rw [e2]
  rw [mul_pow] at h4
  linarith

theorem ends_mean (hD : Dens f g) (hS : ∀ x, f x ≤ S) (hn : 0 < n) (hG : 0 < G) (hGn : G ≤ n)
    {m : ℕ} (hm : m ≤ G) : Integrable (fun X => ends f X G m) (iidLaw (densLaw f) n) ∧
      (∫ X, ends f X G m ∂iidLaw (densLaw f) n) ≤ (G+1)*(288*(1+S^2)/n^2) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have key (j : ℕ) (hj : j ∈ Finset.range (G+1)) :
      Integrable (fun X => nz f X ((min j m : ℕ)/G) ((max j m : ℕ)/G)^2) (iidLaw (densLaw f) n) ∧
      (∫ X, nz f X ((min j m : ℕ)/G) ((max j m : ℕ)/G)^2 ∂iidLaw (densLaw f) n) ≤
        288*(1+S^2)/n^2 := by
    have hj := Finset.mem_range.mp hj
    rcases eq_or_ne j m with h|h
    · subst h
      simp only [min_self,max_self,nz,sub_self,div_zero]
      norm_num
      positivity
    · have h1 : min j m < max j m := min_lt_max.mpr h
      have h2 : ((min j m : ℕ):ℝ)+1 ≤ (max j m : ℕ) := by exact_mod_cast h1
      have h3 : ((max j m : ℕ):ℝ) ≤ G := by exact_mod_cast (by omega : max j m ≤ G)
      refine nz_square hD hS hn (by positivity) (div_lt_div_of_pos_right (by linarith) hG')
        ((div_le_one hG').mpr h3) ?_
      rw [← sub_div,mul_div_assoc',le_div_iff₀ hG',one_mul]
      have h4 : (G:ℝ) ≤ n := by exact_mod_cast hGn
      have h5 : (0:ℝ) ≤ n := by positivity
      nlinarith
  unfold ends
  refine ⟨integrable_finsetSum _ fun j hj => (key j hj).1,?_⟩
  rw [integral_finsetSum _ fun j hj => (key j hj).1]
  refine (Finset.sum_le_sum fun j hj => (key j hj).2).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; push_cast; ring

/-- The union of the windows. -/
def windows (G q s L K : ℕ) : Set ℝ :=
  ⋃ i ∈ Finset.range K, Ioc (left G L i) (right G q s L i)

/-- The size of the noise of the worst bin that ends at one given point of the grid. -/
def level (S : ℝ) (n G : ℕ) : ℝ := √((G+1)*(288*(1+S^2)/n^2))

theorem extra_mean (h : Layout G q s L K) (hD : Dens f g) (hS : ∀ x, f x ≤ S) (hn : 0 < n)
    (hGn : G ≤ n) :
    Integrable (fun X => extra f g X (level S n G) G q s L K) (iidLaw (densLaw f) n) ∧
      (∫ X, extra f g X (level S n G) G q s L K ∂iidLaw (densLaw f) n) ≤
        K*(8*level S n G+3*s*S/n)+(2*(q/G))^2*∫ x in windows G q s L K, g x^2 := by
  have := hD.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  have hG' : (0:ℝ) < G := by exact_mod_cast h.cells
  have hq : (0:ℝ) < q := by exact_mod_cast h.half
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 < level S n G := Real.sqrt_pos.mpr (by positivity)
  have hc2 : level S n G^2 = (G+1)*(288*(1+S^2)/n^2) := Real.sq_sqrt (by positivity)
  set c := level S n G
  have end1 {m : ℕ} (hm : m ≤ G) :
      Integrable (fun X => (ends f X G m/c+c)/2) (iidLaw (densLaw f) n) ∧
      (∫ X, (ends f X G m/c+c)/2 ∂iidLaw (densLaw f) n) ≤ c := by
    obtain ⟨h1,h2⟩ := ends_mean hD hS hn h.cells hGn hm
    refine ⟨((h1.div_const c).add (integrable_const c)).div_const 2,?_⟩
    rw [integral_div,integral_add (h1.div_const c) (integrable_const c),integral_div,
      integral_const,probReal_univ,one_smul]
    rw [← hc2] at h2
    have := div_le_div_of_nonneg_right h2 hc.le
    rw [show c^2/c = c by field_simp] at this
    linarith
  have fee1 (i : ℕ) (hi : i < K) (j : ℕ) (hj : j < s) :
      Integrable (fun X => fee f g X (left G L i) (q/G) j) (iidLaw (densLaw f) n) ∧
      (∫ X, fee f g X (left G L i) (q/G) j ∂iidLaw (densLaw f) n) ≤
        (2*(q/G))^2*(∫ x in (left G L i+2*j*(q/G))..(left G L i+(2*j+2)*(q/G)), g x^2)+3*S/n := by
    have hw : (0:ℝ) < q/G := by positivity
    have h0 : 0 ≤ left G L i := by unfold left; positivity
    have hj0 : 0 ≤ (j:ℝ)*(q/G) := by positivity
    have h1 : left G L i+(2*j+2)*(q/G) ≤ 1 := by
      have h1 := h.block hi
      have h2 : (2*j+2)*q ≤ 2*q*s := by
        calc
          (2*j+2)*q = 2*q*(j+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hj
      have h3 : ((i*L+(2*j+2)*q : ℕ):ℝ) ≤ G := by exact_mod_cast (by omega : i*L+(2*j+2)*q ≤ G)
      have e : left G L i+(2*j+2)*(q/G) = ((i*L+(2*j+2)*q : ℕ):ℝ)/G := by
        unfold left; push_cast; ring
      rw [e,div_le_one hG']; exact h3
    obtain ⟨a1,a2⟩ := nz_mean hD hS hn (l := left G L i+2*j*(q/G))
      (r := left G L i+(2*j+2)*(q/G)) (by linarith) (by linarith) h1
    obtain ⟨b1,b2⟩ := nz_mean hD hS hn (l := left G L i+2*j*(q/G))
      (r := left G L i+(2*j+1)*(q/G)) (by linarith) (by linarith) (by linarith)
    obtain ⟨c1,c2⟩ := nz_mean hD hS hn (l := left G L i+(2*j+1)*(q/G))
      (r := left G L i+(2*j+2)*(q/G)) (by linarith) (by linarith) h1
    unfold fee
    have i1 := (integrable_const (μ := iidLaw (densLaw f) n) ((2*((q:ℝ)/G))^2*
      (∫ x in (left G L i+2*j*(q/G))..(left G L i+(2*j+2)*(q/G)), g x^2))).add a1
    have i2 := i1.add b1
    refine ⟨i2.add c1,?_⟩
    erw [integral_add i2 c1,integral_add i1 b1,integral_add (integrable_const _) a1]
    rw [integral_const,probReal_univ,one_smul]
    have : 3*S/n = S/n+S/n+S/n := by ring
    linarith
  have row1 (i : ℕ) (hi : i ∈ Finset.range K) :
      Integrable (fun X => 4*((ends f X G (i*L)/c+c)/2+(ends f X G (i*L+2*q*s)/c+c)/2)+
        ∑ j ∈ Finset.range s, fee f g X (left G L i) (q/G) j) (iidLaw (densLaw f) n) ∧
      (∫ X, (4*((ends f X G (i*L)/c+c)/2+(ends f X G (i*L+2*q*s)/c+c)/2)+
        ∑ j ∈ Finset.range s, fee f g X (left G L i) (q/G) j) ∂iidLaw (densLaw f) n) ≤
        8*c+3*s*S/n+(2*(q/G))^2*∫ x in Ioc (left G L i) (right G q s L i), g x^2 := by
    have hi := Finset.mem_range.mp hi
    have hb := h.block hi
    obtain ⟨a1,a2⟩ := end1 (m := i*L) (by omega)
    obtain ⟨b1,b2⟩ := end1 hb
    have i1 := (a1.add b1).const_mul 4
    have i2 := integrable_finsetSum (Finset.range s) fun j hj => (fee1 i hi j (Finset.mem_range.mp hj)).1
    refine ⟨i1.add i2,?_⟩
    erw [integral_add i1 i2,integral_const_mul,integral_add a1 b1]
    rw [integral_finsetSum _ fun j hj => (fee1 i hi j (Finset.mem_range.mp hj)).1]
    have h1 := Finset.sum_le_sum fun j hj => (fee1 i hi j (Finset.mem_range.mp hj)).2
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul] at h1
    have h2 : ∑ j ∈ Finset.range s,
        (∫ x in (left G L i+2*j*(q/G))..(left G L i+(2*j+2)*(q/G)), g x^2) =
        ∫ x in Ioc (left G L i) (right G q s L i), g x^2 := by
      have h3 := intervalIntegral.sum_integral_adjacent_intervals (f := fun x => g x^2)
        (μ := volume) (n := s) (a := fun j : ℕ => left G L i+2*j*(q/G)) fun j _ => hD.sq _ _
      have h4 : left G L i ≤ right G q s L i :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) hG'.le
      rw [← intervalIntegral.integral_of_le h4]
      convert h3 using 2
      · push_cast; congr 1; ring
      · simp
      · unfold left right; push_cast; ring
    rw [h2] at h1
    have : (s:ℝ)*(3*S/n) = 3*s*S/n := by ring
    linarith
  unfold extra
  refine ⟨integrable_finsetSum _ fun i hi => (row1 i hi).1,?_⟩
  rw [integral_finsetSum _ fun i hi => (row1 i hi).1]
  refine (Finset.sum_le_sum fun i hi => (row1 i hi).2).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum]
  congr 2
  unfold windows
  symm
  refine integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) ?_ fun i _ => ?_
  · have hlt {i j : ℕ} (hij : i < j) :
        Disjoint (Ioc (left G L i) (right G q s L i)) (Ioc (left G L j) (right G q s L j)) := by
      have h1 : (i+1)*L ≤ j*L := Nat.mul_le_mul_right L hij
      have h2 := h.fits
      rw [Nat.succ_mul] at h1
      have h3 : right G q s L i ≤ left G L j :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : i*L+2*q*s ≤ j*L)) hG'.le
      exact disjoint_left.mpr fun x hx hx' => absurd (hx.2.trans h3) (not_le.mpr hx'.1)
    intro i _ j _ hij
    rcases hij.lt_or_gt with hij|hij
    exacts [hlt hij,(hlt hij).symm]
  · rcases le_total (left G L i) (right G q s L i) with h4|h4
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h4).mp (hD.sq _ _)
    · rw [Ioc_eq_empty (not_lt.mpr h4)]; exact integrableOn_empty

end OracleCount.ManyFits
