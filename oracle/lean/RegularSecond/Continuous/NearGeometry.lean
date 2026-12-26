module

public import RegularSecond.Continuous.Menu
public import RegularSecond.LineFormula.Stab

/-! # Geometry of rounding on the near region

Write n = u¹²⁰. The widths considered here lie between u⁻⁴¹
and u⁻³⁹. All relevant mesh cell indices have magnitude at most
⌈u⁴⁸⌉, and rounding moves these edges by less than u⁻²⁶⁰. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous.Rounding
open Upper LineFormula

variable {n R : ℕ} {u κ x h a w b : ℝ} {B : Set (ℝ × ℝ)}

def M (u : ℝ) : ℕ := ⌈u^48⌉₊

structure Width (u h : ℝ) : Prop where
  pos : 0 < h
  upper : h ≤ 1/u^39
  inv : 1/h ≤ u^41

theorem m_bound (hu : 100 ≤ u) : (M u : ℝ) + 1 ≤ u^49 := by
  have h : 1 ≤ u^48 := one_le_pow₀ (by linarith)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ u^48 by linarith)
  unfold M
  rw [pow_succ u 48]
  nlinarith

theorem m_card (hu : 100 ≤ u) : ((bins (M u)).card : ℝ) ≤ u^50 := by
  have hm := m_bound hu
  rw [bins,Int.card_Icc]
  have h : (((M u:ℤ)+1 - -(M u:ℤ)).toNat : ℤ) = 2 * M u + 1 := by omega
  have h1 : (((M u:ℤ)+1 - -(M u:ℤ)).toNat : ℝ) = 2 * M u + 1 := by exact_mod_cast h
  rw [h1,pow_succ]
  nlinarith [Nat.cast_nonneg (α := ℝ) (M u)]

theorem region_sub (R : ℕ) : region (mid R) ⊆ Ioc (-(R:ℝ)) R := by
  refine iUnion₂_subset fun i hi => ?_
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hi
  exact Ioc_subset_Ioc (by exact_mod_cast hl) (by exact_mod_cast hr)

theorem index_mem (hu : 100 ≤ u) (hR : (R:ℝ) ≤ u) (hw : Width u w)
    (hb : |b/w| ≤ 1) (hx : x ∈ region (mid R)) : bin w b x ∈ bins (M u) := by
  let j := bin w b x
  have hp := hw.pos
  have h0 : 1 ≤ u := by linarith
  have hx1 : |x| ≤ u := by
    have h := region_sub R hx
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have h1 : |x/w| ≤ u^42 := by
    rw [abs_div,abs_of_pos hp,div_eq_mul_one_div,pow_succ,mul_comm (u^41)]
    exact mul_le_mul hx1 hw.inv (by positivity) (by linarith)
  have h2 : x ∈ cell w b j := (bin_eq_iff hp).mp rfl
  have h3 : b/w+j < x/w := by
    rw [add_comm,← lt_sub_iff_add_lt,← sub_div,lt_div_iff₀ hp]
    linarith [h2.1]
  have h4 : x/w ≤ b/w+((j:ℝ)+1) := by
    rw [add_comm,← sub_le_iff_le_add,← sub_div,div_le_iff₀ hp]
    linarith [h2.2]
  have hm : u^42 + 2 ≤ M u := by
    have h5 : u^43 ≤ u^48 := pow_le_pow_right₀ h0 (by norm_num)
    rw [pow_succ] at h5
    exact le_trans (by nlinarith [one_le_pow₀ h0 (n := 42)]) (Nat.le_ceil _)
  have hj : -(M u:ℝ) ≤ (j:ℝ) ∧ (j:ℝ) ≤ M u := by
    constructor <;> linarith [abs_le.mp h1,abs_le.mp hb]
  rw [bins,Finset.mem_Icc]
  exact_mod_cast hj

theorem near (hu : 100 ≤ u) (hn : (n:ℝ) = u^120) (hw : Width u w) (hh : Width u h)
    (hb : |b/w| ≤ 1) (ha : adjacent n (h,a) (w,b)) :
    Near w b (1/u^260) (M u) h a := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hh0 := hh.pos
  have hw0 := hw.pos
  have hb1 : |b| ≤ w := by rw [abs_div,abs_of_pos hw0,div_le_one hw0] at hb;exact hb
  obtain ⟨h1,h2⟩ := ha
  dsimp only at h1 h2
  intro j hj hj'
  have h3 : |(j:ℝ)| ≤ u^49 := by
    refine le_trans (abs_le.mpr ⟨?_,?_⟩) (m_bound hu)
    · exact_mod_cast (by omega : -((M u:ℤ)+1) ≤ j)
    · exact_mod_cast hj'
  have h4 : |b + j*w| ≤ 1 + u^10 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact hb1.trans (hw.upper.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ hu1)))
    rw [abs_mul,abs_of_pos hw0]
    exact (mul_le_mul h3 hw.upper hw0.le (by positivity)).trans_eq (by field_simp)
  have eq : a+j*h-(b+j*w) = ((a/h-b/w)-(b+j*w)*(1/h-1/w))*h := by field_simp;ring
  rw [eq,abs_mul,abs_of_pos hh0]
  refine (mul_le_mul (show |a/h-b/w-(b+j*w)*(1/h-1/w)| ≤
      1/(n:ℝ)^2 + (1+u^10)*(1/n^2) from (abs_sub _ _).trans (add_le_add h2 (by
        rw [abs_mul];exact mul_le_mul h4 h1 (abs_nonneg _) (by positivity)))) hh.upper hh0.le
          (by positivity)).trans ?_
  rw [hn]
  have h5 : u^11 ≤ u^19 := pow_le_pow_right₀ hu1 (by norm_num)
  rw [pow_succ] at h5
  field_simp
  nlinarith [one_le_pow₀ hu1 (n := 10)]

theorem same_bin (hw : Width u w) (hh : Width u h) (hn : Near w b (1/u^260) (M u) h a)
    (hj : bin w b x ∈ bins (M u)) (hx : x ∉ rim w b (1/u^260) (M u)) :
    bin h a x = bin w b x := by
  apply (bin_eq_iff hh.pos).mpr
  refine core_subset hn hj ?_
  have h0 : Near w b (1/u^260) (M u) w b := fun _ _ _ => by rw [sub_self,abs_zero];positivity
  exact by_contra fun h => hx (cell_diff_subset h0 hj ⟨(bin_eq_iff hw.pos).mp rfl,h⟩)

theorem rim_vol (hu : 100 ≤ u) (w b : ℝ) :
    volume.real (rim w b (1/u^260) (M u)) ≤ 1/u^209 := by
  have hu0 : 0 < u := by linarith
  have hm := m_bound hu
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc _ ≤ ∑ _j ∈ Finset.Icc (-(M u):ℤ) (M u + 1), 2/u^260 :=
        Finset.sum_le_sum fun j _ => by
          rw [volume_real_Ioc_of_le (by linarith [show 0 ≤ 1/u^260 by positivity])]
          exact le_of_eq (by ring)
    _ = (2*M u+2) * (2/u^260) := by
        rw [Finset.sum_const,nsmul_eq_mul,Int.card_Icc]
        congr 1
        have : ((M u + 1 + 1 - -(M u:ℤ)).toNat : ℤ) = 2*M u + 2 := by omega
        exact_mod_cast this
    _ ≤ 2*u^49 * (2/u^260) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by field_simp;nlinarith

theorem rim_finite (w b u : ℝ) : volume (rim w b (1/u^260) (M u)) < ⊤ :=
  measure_biUnion_lt_top (Finset.finite_toSet _) (fun _ _ => measure_Ioc_lt_top)

end OracleCount.RegularSecond.Continuous.Rounding
