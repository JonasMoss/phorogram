module

public import Count.BufferPatch
public import GridCounts.Strip

/-! A two-bin comparison for the linear target. All distances and masses in
the analytic estimates are normalized by n. -/

open MeasureTheory Set intervalIntegral
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {l t r a c z : ℝ}

private theorem restrictInt {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) : IntervalIntegrable f volume l r := by
  apply hf.mono_set
  rw [uIcc_of_le hlr,uIcc_of_le zero_le_one]
  exact Icc_subset_Icc hl hr

private theorem edge_error {f : ℝ → ℝ} {p : ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hl : 0 ≤ l) (hlp : l ≤ p)
    (hpr : p ≤ r) (hr : r ≤ 1)
    (h : ∀ x ∈ Ioo l r, |f x - c| ≤ a/128)
    (edge : (r-p = a ∧ ∀ x ∈ Ioo l p, f x = c) ∨
      (p-l = a ∧ ∀ x ∈ Ioo p r, f x = c)) :
    (∫ x in l..r, |f x - c|) ≤ a^2/128 := by
  have hi := (restrictInt hf hl hlp (hpr.trans hr) |>.sub (intervalIntegrable_const (c := c))).abs
  have hj := (restrictInt hf (hl.trans hlp) hpr hr |>.sub (intervalIntegrable_const (c := c))).abs
  have bound {u v b : ℝ} (huv : u ≤ v)
      (hi : IntervalIntegrable (fun x => |f x - c|) volume u v)
      (hb : ∀ x ∈ Ioo u v, |f x - c| ≤ b) :
      (∫ x in u..v, |f x - c|) ≤ (v-u)*b := by
    simpa using integral_mono_on_of_le_Ioo huv hi (intervalIntegrable_const (c := b)) hb
  rw [← integral_add_adjacent_intervals hi hj]
  rcases edge with ⟨ha,he⟩|⟨ha,he⟩
  · have h1 := bound (b := 0) hlp hi (by intro x hx; simp [he x hx])
    have h2 := bound hpr hj (fun x hx => h x ⟨hlp.trans_lt hx.1,hx.2⟩)
    rw [ha] at h2
    linarith
  · have h1 := bound (b := 0) hpr hj (by intro x hx; simp [he x hx])
    have h2 := bound hlp hi (fun x hx => h x ⟨hx.1,hx.2.trans_le hpr⟩)
    rw [ha] at h2
    linarith

/-- Linearize the squared loss at the competing height. The centered
linear term integrates to zero against the constant outer height. -/
private theorem side {f : ℝ → ℝ} {m : ℝ} (hlr : l < r)
    (hi : IntervalIntegrable f volume l r)
    (hj : IntervalIntegrable (fun x => (f x - density x)^2) volume l r)
    (he : (∫ x in l..r, |f x - c|) ≤ a^2/128)
    (hm : (∫ x in l..r, f x) = m + z) :
    binLoss l r m + 2*(m/(r-l) - (1+l+r)/2)*z - (r-l)*(a^2/128) ≤
      ∫ x in l..r, (f x - density x)^2 := by
  let b := m/(r-l)
  let k := 2*(b - (1+l+r)/2)
  have i1 : IntervalIntegrable (fun x => (density x - b)^2) volume l r := by
    apply Continuous.intervalIntegrable; unfold density; fun_prop
  have i2 := (hi.sub (intervalIntegrable_const (c := b))).const_mul k
  have i3 : IntervalIntegrable (fun x => (l+r-2*x)*(c-b)) volume l r := by
    apply Continuous.intervalIntegrable; fun_prop
  have i4 := (hi.sub (intervalIntegrable_const (c := c))).abs.const_mul (r-l)
  have hp := integral_mono_on_of_le_Ioo hlr.le (((i1.add i2).add i3).sub i4) hj (by
    intro x hx
    dsimp only [k,density]
    have hb : -(r-l) ≤ l+r-2*x ∧ l+r-2*x ≤ r-l := by constructor <;> linarith [hx.1,hx.2]
    have h := mul_le_mul_of_nonneg_right (abs_le.mpr hb) (abs_nonneg (f x-c))
    rw [← abs_mul] at h
    linarith only [neg_le_abs ((l+r-2*x)*(f x-c)), h, sq_nonneg (f x-b)])
  have hzero : (∫ x in l..r, (l+r-2*x)*(c-b)) = 0 := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_id.const_mul 2),intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
    simp only [smul_eq_mul]; ring
  rw [intervalIntegral.integral_sub ((i1.add i2).add i3) i4,intervalIntegral.integral_add (i1.add i2) i3,intervalIntegral.integral_add i1 i2,
    hzero,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi intervalIntegrable_const,hm,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul] at hp
  have hb : (r-l)*b = m := mul_div_cancel₀ _ (sub_ne_zero.mpr hlr.ne')
  rw [hb,add_sub_cancel_left] at hp
  change binLoss l r m + k*z - _ ≤ _
  unfold binLoss
  linarith only [hp,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hlr.le)]

set_option maxHeartbeats 800000 in
private theorem compare_cut (h : GridMinimizer X G B) (hX : ∀ i, 0 ≤ X i)
    (hl : 0 ≤ l) (hr : r ≤ 1) (kl : IsKnot B l) (kr : IsKnot B r)
    (gl : OnGrid G l) (gt : OnGrid G t) (gr : OnGrid G r)
    (ha : 0 < a) (hlA : l ≤ t-a) (hrA : t+a ≤ r)
    (osc : ∀ x ∈ Ico l r, ∀ y ∈ Ico l r, |histogram X B x - histogram X B y| ≤ a/128)
    (left : ∀ x ∈ Ioo l (t-a), histogram X B x = histogram X B l)
    (right : ∃ y ∈ Ico l r, ∀ x ∈ Ioo (t+a) r, histogram X B x = histogram X B y)
    (hz : (∫ x in (0:ℝ)..t, histogram X B x) - leftCDF X t = z)
    (hz0 : a^2/16 ≤ z) (hz1 : z ≤ a^2/8) : False := by
  have hlt : l < t := by linarith
  have htr : t < r := by linarith
  have hlr := hlt.trans htr
  have ht := h.valid.histogram_integrable X
  have hi := restrictInt ht hl hlt.le (htr.le.trans hr)
  have hj := restrictInt ht (hl.trans hlt.le) htr.le hr
  have i0 := restrictInt ht le_rfl hl (hlr.le.trans hr)
  have il := h.valid.at_knot hX ⟨hl,hlr.le.trans hr⟩ kl
  have ir := h.valid.at_knot hX ⟨hl.trans hlr.le,hr⟩ kr
  have ml : (∫ x in l..t, histogram X B x) = sampleMass X l t + z := by
    rw [sampleMass_eq X hlt.le]
    linarith only [hz,il,integral_add_adjacent_intervals i0 hi]
  have mr : (∫ x in t..r, histogram X B x) = sampleMass X t r + -z := by
    rw [sampleMass_eq X htr.le]
    linarith only [hz,ir,integral_add_adjacent_intervals (i0.trans hi) hj]
  have hlmem : l ∈ Ico l r := ⟨le_rfl,hlr⟩
  obtain ⟨y,hy,hy'⟩ := right
  have el := edge_error ht hl hlA (by linarith : t-a ≤ t) (htr.le.trans hr)
    (fun x hx => osc x ⟨hx.1.le,hx.2.trans htr⟩ l hlmem) (.inl ⟨by ring,left⟩)
  have er := edge_error ht (hl.trans hlt.le) (by linarith : t ≤ t+a) hrA hr
    (fun x hx => osc x ⟨hlt.le.trans hx.1.le,hx.2⟩ y hy) (.inr ⟨by ring,hy'⟩)
  have ii := restrictInt (h.valid.loss_integrable X) hl hlt.le (htr.le.trans hr)
  have ij := restrictInt (h.valid.loss_integrable X) (hl.trans hlt.le) htr.le hr
  have sl := side hlt hi ii el ml
  have sr := side htr hj ij er mr
  have pl := Patch.singleton hlt gl gt
  have pr := Patch.singleton htr gt gr
  have hp := h.replace_loss hl hlr hr kl kr (pl.append pr hlt.le htr.le)
  rw [h.valid.inside_loss X hl hlr hr kl kr,← integral_add_adjacent_intervals ii ij,
    pl.loss_append pr X] at hp
  simp only [totalLoss,Finset.sum_singleton,sampleLoss,add_zero] at hp
  have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz0
  have bl : histogram X B l - a/6 ≤ sampleMass X l t / (t-l) := by
    rw [le_div_iff₀ (sub_pos.mpr hlt)]
    have hb := integral_mono_on_of_le_Ioo hlt.le
      (intervalIntegrable_const (c := histogram X B l - a/128)) hi (by
        intro x hx
        linarith [(abs_le.mp (osc x ⟨hx.1.le,hx.2.trans htr⟩ l hlmem)).1])
    rw [ml,intervalIntegral.integral_const,smul_eq_mul] at hb
    linarith only [hb,hz1,mul_le_mul_of_nonneg_right hlA ha.le,sq_nonneg a]
  have br : sampleMass X t r / (r-t) ≤ histogram X B l + a/6 := by
    rw [div_le_iff₀ (sub_pos.mpr htr)]
    have hb := integral_mono_on_of_le_Ioo htr.le hj
      (intervalIntegrable_const (c := histogram X B l + a/128)) (by
        intro x hx
        linarith [(abs_le.mp (osc x ⟨hlt.le.trans hx.1.le,hx.2⟩ l hlmem)).2])
    rw [mr,intervalIntegral.integral_const,smul_eq_mul] at hb
    linarith only [hb,hz1,mul_le_mul_of_nonneg_right hrA ha.le,sq_nonneg a]
  have hb : (r-l)/4 ≤ r-l + 2*(sampleMass X l t/(t-l)-sampleMass X t r/(r-t)) := by
    linarith
  linarith only [hp,sl,sr,mul_le_mul_of_nonneg_right hb hz'.le,
    mul_le_mul_of_nonneg_left hz0 (sub_pos.mpr hlr).le,
    show 0 < (r-l)*a^2 from mul_pos (sub_pos.mpr hlr) (by positivity)]

/-- Tube exclusion in count coordinates. The run consists of whole bins.
The site t may coincide with any old cut or observation. -/
theorem tube_drift {L R A : ℝ} (h : GridMinimizer X G B) (hX : ∀ i, 0 ≤ X i)
    (hn : 0 < n) (hL : 0 ≤ L) (hR : R ≤ 1) (kL : IsKnot B L) (kR : IsKnot B R)
    (gR : OnGrid G R) (gt : OnGrid G t) (hA : 0 < A)
    (hlA : L ≤ t-A/n) (hrA : t+A/n ≤ R)
    (osc : ∀ x ∈ Ico L R, ∀ y ∈ Ico L R,
      |histogram X B x - histogram X B y| ≤ A/n/128) :
    -drift X B t ∉ Icc (A^2/(16*n)) (2*(A^2/(16*n))) := by
  let a := A/(n:ℝ)
  have ha : 0 < a := by unfold a; positivity
  change L ≤ t-a at hlA
  change t+a ≤ R at hrA
  obtain ⟨e,he,he'⟩ := h.valid.covers (t-a) ⟨by linarith,by linarith⟩
  have hel : L ≤ e.1 := le_of_not_gt fun hh => he'.2.not_ge ((kL e he hh).trans hlA)
  have kel : IsKnot B e.1 := by
    intro f hf hf'
    rcases h.valid.sep f hf e he with rfl|h'|h'
    · exact (lt_irrefl _ hf').elim
    · exact h'
    · linarith [(h.valid.proper e he).2.1]
  have hleft : ∀ x ∈ Ioo e.1 (t-a), histogram X B x = histogram X B e.1 := by
    intro x hx
    rw [h.valid.histogram_eq X he ⟨hx.1.le,hx.2.trans he'.2⟩,
      h.valid.histogram_eq X he ⟨le_rfl,(h.valid.proper _ he).2.1⟩]
  obtain ⟨r,hrA',hrR,kr,gr,right⟩ : ∃ r, t+a ≤ r ∧ r ≤ R ∧ IsKnot B r ∧ OnGrid G r ∧
      ∃ y ∈ Ico e.1 r, ∀ x ∈ Ioo (t+a) r, histogram X B x = histogram X B y := by
    rcases hrA.eq_or_lt with heq|hlt
    · refine ⟨R,hrA,le_rfl,kR,gR,t,⟨by linarith [he'.1],by linarith⟩,?_⟩
      intro x hx
      linarith [hx.1,hx.2]
    obtain ⟨f,hf,hf'⟩ := h.valid.covers (t+a) ⟨by linarith,hlt.trans_le hR⟩
    refine ⟨f.2,hf'.2.le,kR f hf (hf'.1.trans_lt hlt),?_,(h.valid.knots _ hf).2,
      t+a,⟨by linarith [he'.1],hf'.2⟩,?_⟩
    · intro g hg hg'
      rcases h.valid.sep g hg f hf with rfl|h'|h'
      · exact le_rfl
      · exact h'.trans (h.valid.proper f hf).2.1.le
      · exact (hg'.not_ge h').elim
    · intro x hx
      rw [h.valid.histogram_eq X hf ⟨hf'.1.trans hx.1.le,hx.2⟩,
        h.valid.histogram_eq X hf hf']
  rintro ⟨hz,hz'⟩
  refine compare_cut h hX (hL.trans hel) (hrR.trans hR) kel kr (h.valid.knots _ he).1 gt gr
    ha he'.1 hrA' (fun x hx y hy => osc x (Ico_subset_Ico hel hrR hx) y
      (Ico_subset_Ico hel hrR hy)) hleft right rfl ?_ ?_ <;>
    unfold drift at hz hz' <;> unfold a <;> field_simp at hz hz' ⊢ <;> linarith

/-- For a block boundary inside a bin, use the entire original bin.
Neither block endpoint needs to be a knot. -/
theorem boundary_tube {A : ℝ} (h : GridMinimizer X G B) (hX : ∀ i, 0 ≤ X i)
    (hn : 0 < n) (he : (l,r) ∈ B) (gt : OnGrid G t) (hA : 0 < A)
    (hlA : l ≤ t-A/n) (hrA : t+A/n ≤ r) :
    -drift X B t ∉ Icc (A^2/(16*n)) (2*(A^2/(16*n))) := by
  obtain ⟨hl,hlr,hr⟩ := h.valid.proper _ he
  change l < r at hlr
  refine tube_drift h hX hn hl hr ?_ ?_ (h.valid.knots _ he).2 gt hA hlA hrA ?_
  · intro e hm hx
    have hs := h.valid.sep _ hm _ he
    simp only at hs
    rcases hs with rfl|hs|hs
    · exact (lt_irrefl _ hx).elim
    · exact hs
    · linarith
  · intro e hm hx
    have hs := h.valid.sep _ hm _ he
    simp only at hs
    rcases hs with rfl|hs|hs
    · exact le_rfl
    · exact hs.trans hlr.le
    · linarith
  · intro x hx y hy
    rw [h.valid.histogram_eq X he hx,h.valid.histogram_eq X he hy,sub_self,abs_zero]
    positivity

end OracleCount.GridMiddle
