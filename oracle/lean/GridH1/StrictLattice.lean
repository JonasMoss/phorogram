module

public import GridFine.StrictStep
public import GridH1.LevelBound
public import GridH1.NoEmpty

/-! Strict adjacent pairs. Group widths before counting lattice points, so
the rounding error for a single width does not enter the estimate. -/
open Real Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridFine
abbrev Pt := ℕ × ℕ

def detCount (P Q R : Pt) : ℝ :=
  ((R.2:ℝ)-Q.2)*((Q.1:ℝ)-P.1) - ((Q.2:ℝ)-P.2)*((R.1:ℝ)-Q.1)

private theorem signed_card {P Q : Pt} (hp : P.1 < Q.1) {D : ℕ} (hd : 0 < D)
    {W : ℝ} (hw : 0 ≤ W) (σ : ℤ) (hs : σ ≠ 0) (S : Finset Pt)
    (h : ∀ R ∈ S, Q.1+D ≤ R.1 ∧ R.1 < Q.1+2*D ∧ 0 < σ*detCount P Q R ∧
      σ*detCount P Q R < W*((Q.1:ℝ)-P.1)*(2*D)) :
    (S.card:ℝ) ≤ 2*W*D*(((Q.1:ℝ)-P.1)+D) := by
  let u (R : Pt) : ℤ × ℤ := ((R.1:ℤ)-Q.1,σ*((R.2:ℤ)-Q.2))
  have inj : Function.Injective u := by
    intro x y he
    simp only [u,Prod.mk.injEq,mul_right_inj' hs] at he
    exact Prod.ext (by omega) (by omega)
  have hq : 0 < (Q.1:ℝ)-P.1 := sub_pos.mpr (by exact_mod_cast hp)
  have hc := lattice_count (q := (Q.1:ℤ)-P.1) (k := σ*((Q.2:ℤ)-P.2)) (D := D)
    (L := W*((Q.1:ℝ)-P.1)*(2*D)) (by omega) (by exact_mod_cast hd) (by positivity)
    (S.image u) (by
      intro x hx
      obtain ⟨R,hR,rfl⟩ := mem_image.mp hx
      obtain ⟨h1,h2,h3,h4⟩ := h R hR
      simp only [u]
      refine ⟨by omega,?_,?_⟩
      · apply Int.cast_pos (R := ℝ) |>.mp
        push_cast
        unfold detCount at h3
        linarith
      · push_cast
        unfold detCount at h4
        linarith)
  rw [card_image_of_injective _ inj] at hc
  push_cast at hc
  exact hc.trans_eq (by field_simp; ring)

theorem lattice_weight {P Q : Pt} (hp : P.1 < Q.1) {W L : ℝ} (hw : 0 ≤ W) (hl : 1 ≤ L)
    (S : Finset Pt) (h : ∀ R ∈ S, Q.1 < R.1 ∧ (R.1:ℝ)-P.1 ≤ L ∧
      0 < |detCount P Q R| ∧ |detCount P Q R| < W*((Q.1:ℝ)-P.1)*((R.1:ℝ)-Q.1)) :
    ∑ R ∈ S, 1/√((R.1:ℝ)-Q.1) ≤ 28*W*L*√L := by
  let i (R : Pt) := Nat.log 2 (R.1-Q.1)
  have hm : ∀ R ∈ S, i R ∈ range (S.sup i+1) :=
    fun R hr => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := i) hr))
  rw [← sum_fiberwise_of_maps_to hm]
  have hf (j : ℕ) : ∑ R ∈ S.filter (fun R => i R = j), 1/√((R.1:ℝ)-Q.1) ≤
      4*W*L*dyad L j := by
    let F := S.filter fun R => i R = j
    have hl0 : 0 < L := by linarith
    change ∑ R ∈ F, _ ≤ _
    rcases F.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty]; unfold dyad; positivity
    have hq : 0 < (Q.1:ℝ)-P.1 := sub_pos.mpr (by exact_mod_cast hp)
    have bounds (R) (hr : R ∈ F) : Q.1+2^j ≤ R.1 ∧ R.1 < Q.1+2*2^j ∧
        (2:ℝ)^j ≤ (R.1:ℝ)-Q.1 ∧ 0 < |detCount P Q R| ∧
        |detCount P Q R| < W*((Q.1:ℝ)-P.1)*(2*((2^j:ℕ):ℝ)) := by
      obtain ⟨h1,h2⟩ := mem_filter.mp hr
      obtain ⟨h3,_,h4,h5⟩ := h R h1
      have lo := Nat.pow_log_le_self 2 (show R.1-Q.1 ≠ 0 by omega)
      have hi := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (R.1-Q.1)
      change Nat.log 2 (R.1-Q.1) = j at h2
      rw [h2] at lo hi
      rw [pow_succ] at hi
      refine ⟨by omega,by omega,?_,h4,h5.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
      · rw [← Nat.cast_sub h3.le]; exact_mod_cast lo
      · rw [← Nat.cast_sub h3.le]; exact_mod_cast (by omega : R.1-Q.1 ≤ 2*2^j)
    obtain ⟨r,hr⟩ := he
    have hb : (Q.1:ℝ)-P.1+2^j ≤ L := by
      linarith [(bounds r hr).2.2.1,(h r (mem_filter.mp hr).1).2.1]
    have hc (σ : ℤ) (hs : σ = 1 ∨ σ = -1) :
        ((F.filter fun R => 0 < σ*detCount P Q R).card:ℝ) ≤ 2*W*2^j*L := by
      refine (signed_card hp (D := 2^j) (by positivity) hw σ (by omega) _ ?_).trans ?_
      swap
      · push_cast; gcongr
      intro R hR
      obtain ⟨hh,hs'⟩ := mem_filter.mp hR
      obtain ⟨u,v,_,_,w⟩ := bounds R hh
      refine ⟨u,v,hs',lt_of_le_of_lt ?_ w⟩
      rcases hs with rfl|rfl <;> simp [le_abs_self,neg_le_abs]
    have hc' : (F.card:ℝ) ≤ 4*W*2^j*L := by
      have sub : F ⊆ (F.filter fun R => 0 < (1:ℤ)*detCount P Q R) ∪
          (F.filter fun R => 0 < (-1:ℤ)*detCount P Q R) := by
        intro R hR
        have hn := (abs_pos.mp (bounds R hR).2.2.2.1).lt_or_gt
        rcases hn with hn|hn <;> simp [hR,hn]
      have hh := (card_le_card sub).trans (card_union_le _ _)
      have hh' := Nat.cast_le (α := ℝ) |>.mpr hh
      rw [Nat.cast_add] at hh'
      linarith [hc 1 (.inl rfl),hc (-1) (.inr rfl)]
    have hj : 0 < (2:ℝ)^j := by positivity
    have hz : 1 ≤ L/2^j := (one_le_div hj).mpr (by linarith)
    unfold dyad
    rw [min_eq_left (one_le_pow₀ hz),mul_one]
    refine (sum_le_card_nsmul F _ (1/√((2:ℝ)^j)) (fun R hR =>
      one_div_le_one_div_of_le (by positivity) (sqrt_le_sqrt (bounds R hR).2.2.1))).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq ?_
    rw [← mul_div_assoc,mul_one,div_eq_iff (by positivity),mul_assoc (4*W*L),Real.mul_self_sqrt hj.le]
    ring
  refine (sum_le_sum (fun j _ => hf j)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (dyad_sum hl _) (by positivity)).trans_eq (by ring)

end OracleCount.GridH1
