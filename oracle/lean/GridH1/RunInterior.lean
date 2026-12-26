module

public import GridH1.RunCompare
public import GridH1.RunBlocks

/-! Excluding interior grid contacts by a two-bin replacement.
The derivative is tested in mean on the actual replacement interval. -/
open MeasureTheory Set intervalIntegral
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {l t r a c z w L R : ℝ}
  {f g : ℝ → ℝ}

private theorem restrictInt {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) : IntervalIntegrable f volume l r := by
  apply hf.mono_set
  rw [uIcc_of_le hlr,uIcc_of_le zero_le_one]
  exact Icc_subset_Icc hl hr

private theorem edge_error {f : ℝ → ℝ} {p : ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hl : 0 ≤ l) (hlp : l ≤ p)
    (hpr : p ≤ r) (hr : r ≤ 1)
    (h : ∀ x ∈ Ioo l r, |f x - c| ≤ |a| *w/2048)
    (edge : (r-p = w ∧ ∀ x ∈ Ioo l p, f x = c) ∨
      (p-l = w ∧ ∀ x ∈ Ioo p r, f x = c)) :
    (∫ x in l..r, |f x - c|) ≤ |a| *w^2/2048 := by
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
    linarith only [h1,h2]
  · have h1 := bound (b := 0) hpr hj (by intro x hx; simp [he x hx])
    have h2 := bound hlp hi (fun x hx => h x ⟨hx.1,hx.2.trans_le hpr⟩)
    rw [ha] at h2
    linarith only [h1,h2]


private theorem compare_cut (h : GridFit f X G B) (hf : Dens f g)
    (hs : NearSlope g a l r) (hX : ∀ i, 0 ≤ X i)
    (hl : 0 ≤ l) (hr : r ≤ 1) (kl : IsKnot B l) (kr : IsKnot B r)
    (gl : OnGrid G l) (gt : OnGrid G t) (gr : OnGrid G r)
    (hw : 0 < w) (hlA : l ≤ t-w) (hrA : t+w ≤ r)
    (osc : ∀ x ∈ Ico l r, ∀ y ∈ Ico l r, |histogram X B x - histogram X B y| ≤ |a| *w/2048)
    (left : ∀ x ∈ Ioo l (t-w), histogram X B x = histogram X B l)
    (right : ∃ y ∈ Ico l r, ∀ x ∈ Ioo (t+w) r, histogram X B x = histogram X B y)
    (hz : (∫ x in (0:ℝ)..t, histogram X B x) - leftCDF X t = z)
    (sign : 0 < a*z) (hz0 : |a| *w^2/32 ≤ |z|) (hz1 : |z| ≤ |a| *w^2/16) : False := by
  have hlt : l < t := by linarith
  have htr : t < r := by linarith
  have hlr := hlt.trans htr
  have ht := h.1.histogram_integrable X
  have hi := restrictInt ht hl hlt.le (htr.le.trans hr)
  have hj := restrictInt ht (hl.trans hlt.le) htr.le hr
  have i0 := restrictInt ht le_rfl hl (hlr.le.trans hr)
  have il := h.1.at_knot hX ⟨hl,hlr.le.trans hr⟩ kl
  have ir := h.1.at_knot hX ⟨hl.trans hlr.le,hr⟩ kr
  have ml : (∫ x in l..t, histogram X B x) = sampleMass X l t + z := by
    rw [sampleMass_eq X hlt.le]
    linarith only [hz,il,integral_add_adjacent_intervals i0 hi]
  have mr : (∫ x in t..r, histogram X B x) = sampleMass X t r + -z := by
    rw [sampleMass_eq X htr.le]
    linarith only [hz,ir,integral_add_adjacent_intervals (i0.trans hi) hj]
  have hlmem : l ∈ Ico l r := ⟨le_rfl,hlr⟩
  obtain ⟨y,hy,hy'⟩ := right
  have el := edge_error ht hl hlA (by linarith : t-w ≤ t) (htr.le.trans hr)
    (fun x hx => osc x ⟨hx.1.le,hx.2.trans htr⟩ l hlmem) (.inl ⟨by ring,left⟩)
  have er := edge_error ht (hl.trans hlt.le) (by linarith : t ≤ t+w) hrA hr
    (fun x hx => osc x ⟨hlt.le.trans hx.1.le,hx.2⟩ y hy) (.inr ⟨by ring,hy'⟩)

  have loss : IntervalIntegrable (fun x => (histogram X B x - f x)^2) volume 0 1 :=
    (h.1.integrate X (fun c x => (c - f x)^2) (by intro c; exact (continuous_const.sub hf.cont).pow 2)).1
  have ii := restrictInt loss hl hlt.le (htr.le.trans hr)
  have ij := restrictInt loss (hl.trans hlt.le) htr.le hr
  have pl := Patch.singleton hlt gl gt
  have pr := Patch.singleton htr gt gr
  have hp := fit_replace h hf.cont hl hlr hr kl kr (pl.append pr hlt.le htr.le)
  rw [h.1.inside_lossOf hf.cont X hl hlr hr kl kr,pl.lossOf_append pr f X] at hp
  simp only [lossOf,Finset.sum_singleton] at hp
  exact (run_improvement hf hs hw hlA hrA sign hz0 hz1
    (fun x hx => osc x ⟨hx.1.le,hx.2⟩ l hlmem) hi hj ii ij ml mr el er).not_ge hp

/-- A local slope certificate at t, only for intervals reaching w on each side. -/
def RunSlope (g : ℝ → ℝ) (a L R t w : ℝ) : Prop :=
  ∀ l r, L ≤ l → l ≤ t-w → t+w ≤ r → r ≤ R → NearSlope g a l r

/-- A signed contact at count depth comparable with n |a| w². -/
def RunContact (X : Fin n → ℝ) (B : Bins) (a w t : ℝ) : Prop :=
  0 < a*(-drift X B t) ∧ n*(|a| *w^2/32) ≤ |drift X B t| ∧
    |drift X B t| ≤ n*(|a| *w^2/16)

theorem run_interior (h : GridFit f X G B) (hf : Dens f g) (hX : ∀ i, 0 ≤ X i)
    (hn : 0 < n) (hL : 0 ≤ L) (hR : R ≤ 1) (kL : IsKnot B L) (kR : IsKnot B R)
    (gR : OnGrid G R) (gt : OnGrid G t) (hw : 0 < w)
    (hlA : L ≤ t-w) (hrA : t+w ≤ R) (hs : RunSlope g a L R t w)
    (osc : ∀ x ∈ Ico L R, ∀ y ∈ Ico L R,
      |histogram X B x - histogram X B y| ≤ |a| *w/2048) :
    ¬ RunContact X B a w t := by
  obtain ⟨e,he,he'⟩ := h.1.covers (t-w) ⟨by linarith,by linarith⟩
  have hel : L ≤ e.1 := le_of_not_gt fun hh => he'.2.not_ge ((kL e he hh).trans hlA)
  have kel : IsKnot B e.1 := by
    intro f hf hf'
    rcases h.1.sep f hf e he with rfl|h'|h'
    · exact (lt_irrefl _ hf').elim
    · exact h'
    · linarith [(h.1.proper e he).2.1]
  have hleft : ∀ x ∈ Ioo e.1 (t-w), histogram X B x = histogram X B e.1 := by
    intro x hx
    rw [h.1.histogram_eq X he ⟨hx.1.le,hx.2.trans he'.2⟩,
      h.1.histogram_eq X he ⟨le_rfl,(h.1.proper _ he).2.1⟩]
  obtain ⟨r,hrA',hrR,kr,gr,right⟩ : ∃ r, t+w ≤ r ∧ r ≤ R ∧ IsKnot B r ∧ OnGrid G r ∧
      ∃ y ∈ Ico e.1 r, ∀ x ∈ Ioo (t+w) r, histogram X B x = histogram X B y := by
    rcases hrA.eq_or_lt with heq|hlt
    · refine ⟨R,hrA,le_rfl,kR,gR,t,⟨by linarith [he'.1],by linarith⟩,?_⟩
      intro x hx
      linarith [hx.1,hx.2]
    obtain ⟨f,hf,hf'⟩ := h.1.covers (t+w) ⟨by linarith,hlt.trans_le hR⟩
    refine ⟨f.2,hf'.2.le,kR f hf (hf'.1.trans_lt hlt),?_,(h.1.knots _ hf).2,
      t+w,⟨by linarith [he'.1],hf'.2⟩,?_⟩
    · intro g hg hg'
      rcases h.1.sep g hg f hf with rfl|h'|h'
      · exact le_rfl
      · exact h'.trans (h.1.proper f hf).2.1.le
      · exact (hg'.not_ge h').elim
    · intro x hx
      rw [h.1.histogram_eq X hf ⟨hf'.1.trans hx.1.le,hx.2⟩,
        h.1.histogram_eq X hf hf']

  rintro ⟨sign,hz,hz'⟩
  have hn' : (0:ℝ) < n := by positivity
  unfold drift at sign hz hz'
  rw [abs_mul,abs_of_pos hn',abs_sub_comm] at hz hz'
  refine compare_cut h hf (hs _ _ hel he'.1 hrA' hrR) hX (hL.trans hel) (hrR.trans hR)
    kel kr (h.1.knots _ he).1 gt gr hw he'.1 hrA'
    (fun x hx y hy => osc x (Ico_subset_Ico hel hrR hx) y (Ico_subset_Ico hel hrR hy))
    hleft right rfl ?_ (le_of_mul_le_mul_left hz hn') (le_of_mul_le_mul_left hz' hn')
  apply pos_of_mul_pos_left _ hn'.le
  linarith only [sign]

end OracleCount.GridH1
