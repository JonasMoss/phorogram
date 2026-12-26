module
public import Penalised.BlockCompare
import Mathlib.Tactic

/-! Finiteness of the block infimum for arbitrary heights and tilts. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {n J : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {x w F p q : ℝ} {l : List Bin}

private theorem empirical_bin_bdd (hf : H1Density f) (hx : 0 ≤ x) (hw : 0 < w)
    (hr : x+w*J ≤ 1) (X : Fin n → ℝ) (F p q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 ≤ a → a+1 ≤ b → b ≤ J →
      |empiricalBlockCost f X x w F p q (a,b)| ≤ C := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.dens.cont.continuousOn (s := Icc (0:ℝ) 1))
  refine ⟨n*((1/w+|F|)^2 + |q| * (M+1/w)^2) + |p| * (1/w),by positivity,?_⟩
  intro a b ha hab hb
  let u := x+w*a
  let v := x+w*b
  let g := sampleHeight X u v
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : v ≤ 1 := (add_le_add_right (mul_le_mul_of_nonneg_left hb hw.le) x).trans hr
  have hlen : w ≤ v-u := by
    unfold v u
    linarith [mul_le_mul_of_nonneg_left hab hw.le]
  have hpos := hw.trans_le hlen
  have hle : v-u ≤ 1 := by linarith
  obtain ⟨hm,hm'⟩ := mass_bounds X u v
  have hg : |g| ≤ 1/w := by
    rw [abs_of_nonneg (show 0 ≤ g from div_nonneg hm hpos.le)]
    exact (div_le_div_of_nonneg_right hm' hpos.le).trans
      (div_le_div_of_nonneg_left zero_le_one hw hlen)
  have hi : |∫ t in u..v, (f t - g)^2| ≤ (M+1/w)^2 := by
    have h : ∀ t ∈ uIoc u v, ‖(f t - g)^2‖ ≤ (M+1/w)^2 := by
      intro t ht
      rw [uIoc_of_le (sub_nonneg.mp hpos.le)] at ht
      have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hu.trans ht.1.le,ht.2.trans hv⟩
      have ht'' := hM t ht'
      rw [ext_eq ht',Real.norm_eq_abs] at ht''
      rw [norm_pow,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ht'' hg)) _
    rw [← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const h).trans
    rw [abs_of_pos hpos]
    exact mul_le_of_le_one_right (sq_nonneg _) hle
  change |n * (-(v-u)*(g-F)^2 + q * (∫ t in u..v, (f t-g)^2)) +
    p*g*(1-sampleMass X u v)| ≤ _
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_neg,abs_of_pos hpos,abs_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) hle).trans
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hg le_rfl)) 2)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hm')]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hm)).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hg (abs_nonneg _))

theorem empiricalBlockValue_bddBelow (hf : H1Density f) (hx : 0 ≤ x) (hw : 0 < w)
    (hr : x+w*J ≤ 1) :
    BddBelow (range fun l : {k // Tiles 0 J k} =>
      total (empiricalBlockCost f X x w F p q) l.val) := by
  obtain ⟨C,hC,h⟩ := empirical_bin_bdd hf hx hw hr X F p q
  have bound {a b : ℝ} {k : List Bin} (ht : Tiles a b k) (ha : 0 ≤ a) (hb : b ≤ J) :
      -C*(b-a) ≤ total (empiricalBlockCost f X x w F p q) k := by
    induction ht with
    | nil => simp [total]
    | @cons a t b k hat ht ih =>
      have h₁ := (abs_le.mp (h a t ha hat (ht.ordered.trans hb))).1
      have h₂ := ih (by linarith) hb
      change _ ≤ _ + total _ k
      linarith [mul_le_mul_of_nonneg_left hat hC]
  refine ⟨-C*(J-0),?_⟩
  rintro _ ⟨l,rfl⟩
  exact bound l.property le_rfl le_rfl

theorem empiricalBlockValue_le (hf : H1Density f) (hx : 0 ≤ x) (hw : 0 < w)
    (hr : x+w*J ≤ 1) (ht : Tiles 0 J l) :
    empiricalBlockValue f X x w F p q J ≤ total (empiricalBlockCost f X x w F p q) l :=
  ciInf_le (empiricalBlockValue_bddBelow hf hx hw hr) ⟨l,ht⟩

end OracleCount.Penalised.Local
