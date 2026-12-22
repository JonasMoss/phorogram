module

public import Count.Grid

/-! Reduced costs for histograms with two observations. The integral of
the squared density is common to all partitions and is omitted here. -/

noncomputable section
@[expose] public section
namespace OracleCount

def edge (p l r : ℝ) : ℝ := p^2 / (r-l) - p*(1+l+r)

theorem edge_one {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    -1 ≤ edge 1 l r := by
  have h : r + l ≤ 1 / (r-l) := by
    apply (le_div_iff₀ (sub_pos.mpr hlr)).mpr
    nlinarith only [pow_le_pow_left₀ (hl.trans hlr.le) hr 2, sq_nonneg l]
  unfold edge
  rw [one_pow, one_mul]
  linarith only [h]

private lemma edge_extend {l r t : ℝ} (hlr : l < r) (hrt : r ≤ t) :
    edge (1/2) l t ≤ edge (1/2) l r := by
  refine sub_le_sub ?_ (by linarith only [hrt])
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hlr) (sub_le_sub_right hrt l)

theorem edge_two {l r t s : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hrt : r ≤ t)
    (hts : t < s) (hs : s ≤ 1) (ht : t < 705/1000) :
    edge (1/2) 0 t + edge (1/2) t 1 ≤ edge (1/2) l r + edge (1/2) t s := by
  refine add_le_add (le_trans ?_ (edge_extend hlr hrt)) (edge_extend hts hs)
  have hlt := hlr.trans_le hrt
  have ht0 := hl.trans_lt hlt
  have htl := sub_pos.mpr hlt
  have h : t*(t-l) ≤ 1/2 := by
    nlinarith only [mul_nonneg ht0.le hl, pow_le_pow_left₀ ht0.le ht.le 2]
  have hd : l/2 ≤ (1/2:ℝ)^2/(t-l) - (1/2:ℝ)^2/t := by
    rw [div_sub_div _ _ htl.ne' ht0.ne']
    apply (le_div_iff₀ (mul_pos htl ht0)).mpr
    linarith only [mul_le_mul_of_nonneg_left h hl]
  unfold edge
  rw [sub_zero]
  linarith only [hd]

private lemma edge_inc_right {u t : ℝ} (hu : 700/1000 < u) (hut : u < t)
    (ht : t ≤ 705/1000) :
    edge (1/2) 0 u + edge (1/2) u 1 < edge (1/2) 0 t + edge (1/2) t 1 := by
  have hu0 : 0 < u := by linarith
  have ht0 := hu0.trans hut
  have ht1 : 0 < 1-t := by linarith
  have hu1 : 0 < 1-u := by linarith
  have hleft : (1/2:ℝ)^2/u - (1/2:ℝ)^2/t ≤ t-u := by
    have h : 1/4 ≤ u*t := by
      nlinarith only [mul_le_mul_of_nonneg_left hut.le hu0.le,
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 700/1000) hu.le 2]
    rw [div_sub_div _ _ hu0.ne' ht0.ne']
    apply (div_le_iff₀ (mul_pos hu0 ht0)).mpr
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hut.le)]
  have hright : 2*(t-u) < (1/2:ℝ)^2/(1-t) - (1/2:ℝ)^2/(1-u) := by
    have h : (1-t)*(1-u) < 1/8 := by
      have h₁ : 1-u ≤ 3/10 := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right (sub_le_sub_left hut.le 1) hu1.le,
        pow_le_pow_left₀ hu1.le h₁ 2]
    rw [div_sub_div _ _ ht1.ne' hu1.ne']
    apply (lt_div_iff₀ (mul_pos ht1 hu1)).mpr
    linarith only [mul_lt_mul_of_pos_left h (sub_pos.mpr hut)]
  unfold edge
  rw [sub_zero, sub_zero]
  linarith only [hleft, hright]

theorem edge_inc {u t : ℝ} (hu : 700/1000 < u) (hut : u < t) (ht : t < 705/1000) :
    edge (1/2) 0 u + edge (1/2) u 1 < edge (1/2) 0 t + edge (1/2) t 1 :=
  edge_inc_right hu hut ht.le

theorem edge_better {t : ℝ} (ht : 700/1000 < t) (ht' : t < 705/1000) :
    edge (1/2) 0 t + edge (1/2) t 1 < -1 := by
  refine (edge_inc_right ht ht' le_rfl).trans ?_
  norm_num [edge]

/-- For the increasing linear density, merging adjacent bins strictly
improves the realized loss whenever their empirical heights jump down. -/
theorem merge_of_downward {n : ℕ} {X : Fin n → ℝ} {l x r : ℝ}
    (hlx : l < x) (hxr : x < r) (hd : sampleHeight X x r < sampleHeight X l x) :
    sampleLoss X l r < sampleLoss X l x + sampleLoss X x r := by
  have ha := sub_pos.mpr hlx
  have hb := sub_pos.mpr hxr
  have hw := sub_pos.mpr (hlx.trans hxr)
  rw [sampleHeight, sampleHeight, div_lt_div_iff₀ hb ha] at hd
  have hz : fittedCDF X l r x - leftCDF X x < 0 := by
    rw [fittedCDF, sampleHeight, ← mul_div_assoc,
      show leftCDF X x = leftCDF X l + sampleMass X l x by rw [sampleMass_eq X hlx.le]; ring,
      add_sub_add_left_eq_sub, sub_neg, div_lt_iff₀ hw,
      ← sampleMass_split X hlx.le hxr.le]
    linarith only [hd]
  rw [← sub_neg, ← sampleGain, sampleGain_eq X hlx hxr, gain]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (add_pos ha hb) hz)
    (sub_pos.mpr (hz.trans (mul_pos ha hb)))) (mul_pos ha hb)

end OracleCount
