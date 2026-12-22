module

public import Count.Replacement
public import Count.BufferBase

/-! An empty buffer would admit a profitable split near its center.
All widths are measured in the original coordinates for the chord
comparison, and in probability time for locating the grid point. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount

variable {n G : ℕ} {X : Fin n → ℝ} {allowed : ℝ → Prop} {B : Bins}
    {ε T c H L q l x r : ℝ}

private theorem chord_centered (hlx : l < x) (hxr : x < r)
    (hz : ∀ z ∈ Icc l r, |empZ X T c z| ≤ 3*T*(r-l)) :
    |chordError (leftCDF X) T l x r| ≤ 6*T*(r-l) := by
  have hw := sub_pos.mpr (hlx.trans hxr)
  have hl := hz l ⟨le_rfl,(hlx.trans hxr).le⟩
  have hr := hz r ⟨(hlx.trans hxr).le,le_rfl⟩
  have he : chordError (leftCDF X) T l x r =
      empZ X T c x - ((r-x) * empZ X T c l + (x-l) * empZ X T c r) / (r-l) := by
    unfold chordError empZ
    dsimp
    field_simp
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  have hch : |((r-x) * empZ X T c l + (x-l) * empZ X T c r) / (r-l)| ≤ 3*T*(r-l) := by
    rw [abs_div,abs_of_pos hw,div_le_iff₀ hw]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (sub_pos.mpr hxr),abs_of_pos (sub_pos.mpr hlx)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hxr.le))
      (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hlx.le))).trans_eq (by ring)
  linarith only [hch, hz x ⟨hlx.le,hxr.le⟩]

private theorem wide_split_impossible (h : GridSplitBound X G l r ε) (hg : OnGrid G x)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (htol : (n:ℝ)*ε ≤ 1)
    (ha : 64 ≤ T*(x-l)) (hb : 64 ≤ T*(r-x))
    (hz : ∀ z ∈ Icc l r, |empZ X T c z| ≤ 3*T*(r-l)) : False := by
  have hlx := sub_pos.mp (pos_of_mul_pos_right (by linarith only [ha] : 0 < T*(x-l)) hT.le)
  have hxr := sub_pos.mp (pos_of_mul_pos_right (by linarith only [hb] : 0 < T*(r-x)) hT.le)
  have hw : 128 ≤ T*(r-l) := by linarith only [ha,hb]
  have hab : 32*(T*(r-l)) ≤ T*(x-l)*(T*(r-x)) := by
    have ha' : 0 ≤ T*(x-l) := by linarith only [ha]
    have hb' : 0 ≤ T*(r-x) := by linarith only [hb]
    linarith only [mul_le_mul_of_nonneg_left hb ha',mul_le_mul_of_nonneg_right ha hb']
  have he : ε < (r-l)*(x-l)*(r-x)/8 := by
    apply lt_of_mul_lt_mul_left _ (pow_nonneg hT.le 3)
    rw [hn] at htol
    have h1 : 1 ≤ T*(x-l)*(T*(r-x)) := by linarith only [hw,hab]
    linarith only [htol,hw,mul_le_mul_of_nonneg_left h1 (by linarith only [hw] : 0 ≤ T*(r-l))]
  linarith only [h.chord hT hg hlx hxr he, chord_centered hlx hxr hz, hab, hw]

/-- Every buffer with the stated linear envelope on the empirical process
contains an interior knot, even for an approximate minimizer. -/
theorem NearFit.force_knot (h : NearFit X allowed B ε)
    (hall : ∀ x, OnGrid G x → allowed x) (hG : 0 < G) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hmesh : 2*T/(G:ℝ) ≤ 1) (htol : (n:ℝ)*ε ≤ 1)
    (hH : 1 ≤ H) (hL : 100*H ≤ L) (hq : 0 ≤ q) (hq' : q+4*L ≤ T)
    (hz : ∀ x ∈ Icc (0:ℝ) 1, |empZ X T c x| ≤ H + |T*cdf x - (q+2*L)|) :
    ∃ x ∈ Ioo (0:ℝ) 1, IsKnot B x ∧ T*cdf x ∈ Ioo q (q+4*L) := by
  have h0 : T*cdf 0 = 0 := by norm_num [cdf]
  have h1 : T*cdf 1 = T := by norm_num [cdf]
  have hm {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      T*cdf x ≤ T*cdf y := mul_le_mul_of_nonneg_left
    (strictMonoOn_cdf.monotoneOn ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩ hxy) hT.le
  obtain ⟨x,hx,hg,hx₁,hx₂⟩ := time_grid hG hT
    (show 0 ≤ q+2*L by linarith) (by linarith)
  have hx' : x < 1 := hx.2.lt_of_ne (fun e => by rw [e,h1] at hx₁; linarith)
  obtain ⟨⟨l,r⟩,he,hlx,hxr⟩ := h.valid.covers x ⟨hx.1,hx'⟩
  obtain ⟨hl,hlr,hr⟩ := h.valid.proper _ he
  change 0 ≤ l at hl
  change r ≤ 1 at hr
  change l ≤ x at hlx
  change x < r at hxr
  have kl : IsKnot B l := by
    intro e he' hlt
    rcases h.valid.sep _ he' _ he with h' | h' | h'
    · rw [h'] at hlt; exact (lt_irrefl _ hlt).elim
    · exact h'
    · exact (hlt.not_ge (hlr.le.trans h')).elim
  have kr : IsKnot B r := by
    intro e he' hlt
    rcases h.valid.sep _ he' _ he with h' | h' | h'
    · rw [h']
    · exact h'.trans hlr.le
    · exact (hlt.not_ge h').elim
  by_contra hex
  have hno (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) (hk : IsKnot B z)
      (ht : T*cdf z ∈ Ioo q (q+4*L)) : False := by
    have hz₀ := hz.1.lt_of_ne (fun e => by rw [← e,h0] at ht; exact ht.1.not_ge hq)
    have hz₁ := hz.2.lt_of_ne (fun e => by rw [e,h1] at ht; exact ht.2.not_ge hq')
    exact hex ⟨z,⟨hz₀,hz₁⟩,hk,ht⟩
  have hleft : T*cdf l ≤ q := by
    by_contra! hlt
    exact hno l ⟨hl, hlx.trans hx.2⟩ kl ⟨hlt,by linarith [hm hl hlx hx.2]⟩
  have hright : q+4*L ≤ T*cdf r := by
    by_contra! hlt
    exact hno r ⟨hx.1.trans hxr.le,hr⟩ kr ⟨by linarith [hm hx.1 hxr.le hr],hlt⟩
  have ha : 64*H ≤ T*(x-l) := by linarith [(time_width hT hl hlx hx.2).2]
  have hb : 64*H ≤ T*(r-x) := by linarith [(time_width hT hx.1 hxr.le hr).2]
  apply wide_split_impossible (c := c) (h.gridSplitBound hall he) hg hT hn htol
    (by linarith) (by linarith)
  intro z hz'
  refine (hz z ⟨hl.trans hz'.1, hz'.2.trans hr⟩).trans ?_
  have hz₁ := hm hl hz'.1 (hz'.2.trans hr)
  have hz₂ := hm (hl.trans hz'.1) hz'.2 hr
  have hw := (time_width hT hl (hlx.trans hxr.le) hr).2
  rw [← le_sub_iff_add_le', abs_le]
  constructor <;> linarith

end OracleCount
