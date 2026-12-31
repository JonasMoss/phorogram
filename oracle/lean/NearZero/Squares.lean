module
public import NearZero.Split
import Mathlib.Tactic

/-! The sum of squared cell masses near zero controls the least squares score of all bins there. -/
noncomputable section
@[expose] public section
namespace OracleCount.NearZero
open Set MeasureTheory Penalised Real SharpRisk
open Penalised.Extreme.Fast (criterion penalty)
open Penalised.Extreme.Fast.ShapeReplace
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {D E : Bins} {w t p q a b l s : ℝ} {f g : ℝ → ℝ}

/-- The sum of the squared masses of the first k cells of width w. -/
def squares (X : Fin n → ℝ) (w : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, sampleMass X (j*w) ((j+1:ℕ)*w)^2

theorem squares_mono (X : Fin n → ℝ) (w : ℝ) : Monotone (squares X w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => sq_nonneg _

theorem squares_nonneg (X : Fin n → ℝ) (w : ℝ) (k : ℕ) : 0 ≤ squares X w k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- By Cauchy's inequality. -/
theorem bin_square (hw : 0 < w) (hl : 0 ≤ l) (hs : w ≤ s-l) :
    (s-l)*sampleHeight X l s^2 ≤ 3/w*(squares X w ⌈s/w⌉₊-squares X w ⌊l/w⌋₊) := by
  obtain ⟨h1,h2,h3,h4⟩ := cell_range hw hl hs
  have h5 : squares X w ⌈s/w⌉₊-squares X w ⌊l/w⌋₊ =
      ∑ j ∈ Finset.Ico ⌊l/w⌋₊ ⌈s/w⌉₊, sampleMass X (j*w) ((j+1:ℕ)*w)^2 :=
    (Finset.sum_Ico_eq_sub _ h1).symm
  have h6 : sampleMass X l s^2 ≤ ((⌈s/w⌉₊:ℝ)-⌊l/w⌋₊)*(squares X w ⌈s/w⌉₊-squares X w ⌊l/w⌋₊) := by
    refine (pow_le_pow_left₀ (mass_bounds X _ _).1 (mass_mono X h2 (by linarith) h3) 2).trans ?_
    rw [mass_cells hw h1,h5]
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    rw [Nat.card_Ico,Nat.cast_sub h1]
  have hls : 0 < s-l := hw.trans_le hs
  have h7 : 0 ≤ squares X w ⌈s/w⌉₊-squares X w ⌊l/w⌋₊ := sub_nonneg.mpr (squares_mono X w h1)
  have h8 : ((⌈s/w⌉₊:ℝ)-⌊l/w⌋₊) ≤ 3*(s-l)/w := (le_div_iff₀ hw).mpr h4
  have h9 := h6.trans (mul_le_mul_of_nonneg_right h8 h7)
  rw [sampleHeight,div_pow]
  rw [show (s-l)*(sampleMass X l s^2/(s-l)^2) = sampleMass X l s^2/(s-l) by field_simp,div_le_iff₀ hls]
  refine h9.trans_eq ?_
  field_simp

theorem height_sq (hw : 0 < w) (hl : 0 ≤ l) (hs : w ≤ s-l) {k : ℕ} (hk : s ≤ k*w) :
    sampleHeight X l s ≤ √(3*squares X w k)/w := by
  have h1 := bin_square (X := X) hw hl hs
  have h2 : squares X w ⌈s/w⌉₊ ≤ squares X w k :=
    squares_mono X w (Nat.ceil_le.mpr ((div_le_iff₀ hw).mpr hk))
  have h3 := squares_nonneg X w ⌊l/w⌋₊
  have h4 : w*sampleHeight X l s^2 ≤ 3/w*squares X w k := by
    refine (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans (h1.trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [le_div_iff₀ hw]
  refine le_sqrt_of_sq_le ?_
  have h5 := mul_le_mul_of_nonneg_left h4 hw.le
  have h6 : w*(3/w*squares X w k) = 3*squares X w k := by field_simp
  nlinarith

/-- All bins of a partition of [0,a) together. -/
theorem piece_squares (hw : 0 < w) (hE : Feasible w 0 a E) (ha : 0 ≤ a) {k : ℕ} (hk : a ≤ k*w) :
    ∑ e ∈ E, (e.2-e.1)*sampleHeight X e.1 e.2^2 ≤ 6/w*squares X w k := by
  let G := fun x : ℝ => squares X w ⌊x/w⌋₊+squares X w ⌈x/w⌉₊
  have h1 (e) (he : e ∈ E) : (e.2-e.1)*sampleHeight X e.1 e.2^2 ≤ 3/w*(G e.2-G e.1) := by
    have h0 := hE.1.proper e he
    refine (bin_square hw h0.1 (hE.2 e he)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h2 : ⌈e.1/w⌉₊ ≤ ⌊e.2/w⌋₊ := by
      have h3 := Nat.ceil_lt_add_one (div_nonneg h0.1 hw.le)
      have h4 : e.1/w+1 ≤ e.2/w := by
        rw [div_add_one hw.ne']
        exact div_le_div_of_nonneg_right (by linarith [hE.2 e he]) hw.le
      have h5 := Nat.lt_floor_add_one (e.2/w)
      have h6 : (⌈e.1/w⌉₊:ℝ) < ⌊e.2/w⌋₊+1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast h6)
    have := squares_mono X w h2
    simp only [G]; linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum,piece_telescope hE.1 ha]
  have h2 : ⌈a/w⌉₊ ≤ k := Nat.ceil_le.mpr ((div_le_iff₀ hw).mpr hk)
  have h3 := squares_mono X w h2
  have h4 := squares_mono X w ((Nat.floor_le_ceil (a/w)).trans h2)
  have h5 : 0 ≤ G 0 := add_nonneg (squares_nonneg _ _ _) (squares_nonneg _ _ _)
  have h6 : G a-G 0 ≤ 2*squares X w k := by simp only [G] at h5 ⊢; linarith
  refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq (by ring)

/-- Replacing the bins before a costs little least squares score. -/
theorem swap_score (hw : 0 < w) (hD : Valid w D) (ha0 : 0 ≤ a) (ha : a ≤ 1) (hk : IsKnot D a)
    (hE : Feasible w 0 a E) (hp : 0 ≤ p) {k : ℕ} (hak : a ≤ k*w) :
    criterion 1 p X D-(n*(6/w*squares X w k)+p*∑ e ∈ E, sampleHeight X e.1 e.2) ≤
      criterion 1 p X (swap D a E) := by
  have h1 := swap_criterion hD ha hk hE 1 p X
  have hi := inside hD le_rfl ha (knot_zero hD.1) hk
  have h2 : criterion 1 p X (insideBins D 0 a) ≤ n*(6/w*squares X w k)-n*sampleMass X 0 a := by
    refine le_trans ?_ (sub_le_sub_right (mul_le_mul_of_nonneg_left (piece_squares (X := X) hw hi ha0 hak)
      (Nat.cast_nonneg n)) _)
    rw [criterion_one,← piece_mass hi.1 ha0 X,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have h3 := (hi.1.proper e he).2.1
    have h4 : (e.2-e.1)*sampleHeight X e.1 e.2 = sampleMass X e.1 e.2 :=
      mul_div_cancel₀ _ (sub_pos.mpr h3).ne'
    have h5 : 0 ≤ p*(sampleHeight X e.1 e.2*(1-sampleMass X e.1 e.2)) :=
      mul_nonneg hp (mul_nonneg (height_nn X h3.le) (sub_nonneg.mpr (mass_bounds X _ _).2))
    rw [mul_sub (e.2-e.1),h4]
    linarith
  have h6 : -(n*sampleMass X 0 a)-p*∑ e ∈ E, sampleHeight X e.1 e.2 ≤ criterion 1 p X E := by
    rw [criterion_one,← piece_mass hE.1 ha0 X,Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have h3 := (hE.1.proper e he).2.1
    have h4 : (e.2-e.1)*sampleHeight X e.1 e.2 = sampleMass X e.1 e.2 :=
      mul_div_cancel₀ _ (sub_pos.mpr h3).ne'
    have h5 : p*(sampleHeight X e.1 e.2*(1-sampleMass X e.1 e.2)) ≤ p*sampleHeight X e.1 e.2 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (height_nn X h3.le)
        (by linarith [(mass_bounds X e.1 e.2).1])) hp
    have h7 : 0 ≤ (n:ℝ)*((e.2-e.1)*sampleHeight X e.1 e.2^2) := by
      have := sub_pos.mpr h3; positivity
    rw [mul_sub (e.2-e.1),h4]
    linarith
  linarith

/-- The mean of the squared masses. -/
theorem squares_mean (hf : Dens f g) (hn : 0 < n) (hw : 0 < w) {k : ℕ} (hk : (k:ℝ)*w ≤ 1) {Q : ℝ}
    (hQ0 : 0 ≤ Q)
    (hQ : ∀ j < k, prim f ((j+1:ℕ)*w)-prim f (j*w) ≤ Q) :
    Integrable (fun X => squares X w k) (iidLaw (densLaw f) n) ∧
    (∫ X, squares X w k ∂iidLaw (densLaw f) n) ≤ k*(2*Q^2+2*(Q/n)) := by
  have := hf.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi (j : ℕ) : Integrable (fun X : Fin n → ℝ => sampleMass X (j*w) ((j+1:ℕ)*w)^2)
      (iidLaw (densLaw f) n) :=
    Integrable.of_bound ((measurable_sampleMass n _ _).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun X => by
        have := mass_bounds X (j*w) ((j+1:ℕ)*w)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ this.1 this.2)
  refine ⟨integrable_finsetSum _ fun j _ => hi j,?_⟩
  unfold squares
  rw [integral_finsetSum _ fun j _ => hi j]
  refine (Finset.sum_le_card_nsmul _ _ (2*Q^2+2*(Q/n)) fun j hj => ?_).trans_eq (by simp; ring)
  have hj' := Finset.mem_range.mp hj
  have h1 : (j:ℝ)*w ≤ (j+1:ℕ)*w := by gcongr; simp
  have h2 : ((j+1:ℕ):ℝ)*w ≤ 1 := le_trans (by gcongr; exact hj') hk
  obtain ⟨i1,i2⟩ := hf.mass_var hn (by positivity : (0:ℝ) ≤ j*w) h1 h2
  have h3 := hQ j hj'
  have h4 : 0 ≤ prim f ((j+1:ℕ)*w)-prim f (j*w) := sub_nonneg.mpr (hf.mono h1)
  refine (integral_mono (hi j) ((integrable_const (2*Q^2)).add (i1.const_mul 2)) fun X => ?_).trans ?_
  · have h5 : sampleMass X (j*w) ((j+1:ℕ)*w) = massErr f X (j*w) ((j+1:ℕ)*w)+
        (prim f ((j+1:ℕ)*w)-prim f (j*w)) := by unfold massErr; ring
    have h6 := pow_le_pow_left₀ h4 h3 2
    simp only [Pi.add_apply]
    rw [h5]
    nlinarith [sq_nonneg (massErr f X (j*w) ((j+1:ℕ)*w)-(prim f ((j+1:ℕ)*w)-prim f (j*w)))]
  · rw [integral_add' (integrable_const _) (i1.const_mul 2),integral_const,probReal_univ,one_smul]
    simp only [integral_const_mul]
    have : (prim f ((j+1:ℕ)*w)-prim f (j*w))/n ≤ Q/n := div_le_div_of_nonneg_right h3 hn'.le
    linarith

end OracleCount.NearZero
