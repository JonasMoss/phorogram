module
public import HistogramAIC.LikelihoodLocalSlack
import Mathlib.Tactic

/-! Likelihood changes on short strips using the population averages.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace Strip

variable {n K : ℕ} {X : Sample n} {l r L R x y a b u v d J p δ : ℝ}

def avg (l r : ℝ) := density ((l+r)/2)

theorem floor (hl : 0 ≤ l) (hr : l ≤ r) : 1/2 ≤ avg l r := by
  unfold avg density
  linarith

theorem upper {g h E : ℝ} (hg : 1/2 ≤ g) (hh : 1/2 ≤ h)
    (hd : |g-h| ≤ d) (he : |(binCount X x y:ℝ) - n*(y-x)*h| ≤ E) :
    Trade.trial X x y g - Trade.trial X x y h ≤ 2*d*E := by
  have hp : 0 < h := by linarith
  have hq : 0 < g := by linarith
  have hs := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne',div_sub_one hp.ne'] at hs
  have hz := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (binCount X x y))
  have hdiv : |(g-h)/h| ≤ 2*d := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    nlinarith [(abs_nonneg _).trans hd]
  have hm := mul_le_mul he hdiv (abs_nonneg _) ((abs_nonneg _).trans he)
  rw [← abs_mul] at hm
  have hc := (le_abs_self _).trans hm
  have hi : (n:ℝ)*(y-x)*h*((g-h)/h) = n*(y-x)*(g-h) := by field_simp
  rw [sub_mul,hi] at hc
  unfold Trade.trial
  linarith

def fee (n : ℕ) (k : ℕ) (J d w : ℝ) := 2*d*(error k J + n*w*d)

structure Region (X : Sample n) (l r L R J : ℝ) (K : ℕ) : Prop where
  scan : Window X 0 1 J
  left : 0 ≤ l
  right : r ≤ 1
  lo : l ≤ L
  hi : R ≤ r
  count : binCount X L R ≤ K

variable [NeZero n]

theorem Region.approx (s : Region X l r L R J K)
    (hx : L ≤ x) (hy : y ≤ R) (hxy : x ≤ y)
    (ha : l ≤ a) (hb : b ≤ r) (hab : a ≤ b) :
    |(binCount X x y:ℝ) - n*(y-x)*avg a b| ≤ error K J + n*(R-L)*(r-l) := by
  have hc := s.count
  rw [count_add X hx (hxy.trans hy),count_add X hxy hy] at hc
  have he := s.scan.err ((s.left.trans s.lo).trans hx) ((hy.trans s.hi).trans s.right)
    hxy (show binCount X x y ≤ K by omega)
  rw [abs_sub_comm] at he
  have hm : Rate.mass n x y = (n:ℝ)*(y-x)*avg x y := by unfold Rate.mass cdf avg density; ring
  rw [hm] at he
  have hd : |avg x y - avg a b| ≤ r-l := by
    unfold avg density
    exact abs_le.mpr ⟨by linarith [s.lo,s.hi],by linarith [s.lo,s.hi]⟩
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hw := mul_nonneg hn (sub_nonneg.mpr hxy)
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : y-x ≤ R-L) hn)
    hd (abs_nonneg _) (by linarith [mul_le_mul_of_nonneg_left (by linarith : y-x ≤ R-L) hn])
  rw [← abs_of_nonneg hw,← abs_mul,mul_sub] at ht
  exact (abs_sub_le _ _ _).trans (add_le_add he ht)

theorem Region.change (s : Region X l r L R J K)
    (hx : L ≤ x) (hy : y ≤ R) (hxy : x ≤ y)
    (ha : l ≤ a) (hb : b ≤ r) (hab : a ≤ b)
    (hu : l ≤ u) (hv : v ≤ r) (huv : u ≤ v) :
    Trade.trial X x y (avg a b) - Trade.trial X x y (avg u v) ≤
      fee n K J (r-l) (R-L) := by
  apply upper (floor (s.left.trans ha) hab) (floor (s.left.trans hu) huv) _
    (s.approx hx hy hxy hu hv huv)
  unfold avg density
  exact abs_le.mpr ⟨by linarith,by linarith⟩


open Replace

theorem Region.freeze (s : Region X l r L R J K)
    (hx : L ≤ x) (hy : y ≤ R) (hxy : x ≤ y)
    (ha : l ≤ a) (hb : b ≤ r) (hab : a ≤ b)
    (hu : l ≤ u) (hv : v ≤ r) (huv : u ≤ v) :
    |frozen X l r x y (avg a b) (avg u v) - base X l r L R (avg a b) (avg u v)| ≤
      3*fee n K J (r-l) (R-L) := by
  have hl := s.lo
  have hr := s.hi
  have h₁ := s.change le_rfl (hxy.trans hy) hx ha hb hab hl (hx.trans (hxy.trans (hy.trans hr))) le_rfl
  have h₂ := s.change hx hy hxy (hl.trans hx) (hy.trans hr) hxy hl (hx.trans (hxy.trans (hy.trans hr))) le_rfl
  have h₃ := s.change (hx.trans hxy) le_rfl hy hu hv huv hl (hx.trans (hxy.trans (hy.trans hr))) le_rfl
  have hL := hx.trans (hxy.trans (hy.trans hr))
  have h₄ := s.change le_rfl (hxy.trans hy) hx hl hL le_rfl ha hb hab
  have h₅ := s.change hx hy hxy hl hL le_rfl (hl.trans hx) (hy.trans hr) hxy
  have h₆ := s.change (hx.trans hxy) le_rfl hy hl hL le_rfl hu hv huv
  unfold frozen base
  rw [Trade.add_trial hl hx,Trade.add_trial hy hr,
    Trade.add_trial hx (hxy.trans hy),Trade.add_trial hxy hy]
  have he : avg L L = density L := by unfold avg; congr 1; ring
  rw [← he]
  change |Trade.trial X l L (avg a b) + Trade.trial X L x (avg a b) +
    Trade.trial X x y (avg x y) + _ - _| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Region.compare (s : Region X l r L R J K)
    (hx : L ≤ x) (hy : y ≤ R) (ha : L ≤ a) (hb : b ≤ R)
    (f : Bin X l x) (e : Bin X x y) (g : Bin X y r)
    (f' : Bin X l a) (e' : Bin X a b) (g' : Bin X b r) :
    excess X a b - excess X x y ≤ three X l r a b - three X l r x y +
      excess X l x + excess X y r + 6*fee n K J (r-l) (R-L) := by
  have hl := s.left
  have hr := s.right
  have hp := f.lt.le
  have hq := g.lt.le
  have h₁ := (abs_le.mp (s.freeze hx hy e.lt.le le_rfl (e.lt.le.trans hq) hp
    (hp.trans e.lt.le) le_rfl hq)).2
  have h₂ := (abs_le.mp (s.freeze ha hb e'.lt.le le_rfl (e.lt.le.trans hq) hp
    (hp.trans e.lt.le) le_rfl hq)).1
  have hg := trial_opt f' (show 0 < avg l x by linarith [floor hl hp])
  have hh := trial_opt g' (show 0 < avg y r by linarith [floor (hl.trans (hp.trans e.lt.le)) hq])
  rw [three_eq hl hr f' e' g',three_eq hl hr f e g,middle f hl,
    middle g (hl.trans (hp.trans e.lt.le))]
  unfold frozen avg at h₁ h₂ hg hh
  linarith

theorem Region.move {M : ℕ} (s : Region X l r L R J K)
    (hx : L ≤ x) (hy : y ≤ R) (ha : L ≤ a) (hb : b ≤ R)
    (f : Bin X l x) (e : Bin X x y) (g : Bin X y r)
    (f' : Bin X l a) (e' : Bin X a b) (g' : Bin X b r)
    (oa : obs X a) (ob : obs X b) (c : cap X M l r)
    (hi : excess X x y + excess X l x + excess X y r +
      6*fee n K J (r-l) (R-L) + δ ≤ excess X a b) :
    Slack.improvesBy X M p δ (l,x) (x,y) (y,r) := by
  apply Slack.trial f' e' g' oa ob c
  linarith [s.compare hx hy ha hb f e g f' e' g']


theorem absorb {M : ℕ} (s : Region X l r x r J K)
    (f : Bin X l x) (e : Bin X x y) (g : Bin X y r) (c : cap X M l r)
    (hi : excess X l x + excess X x y + excess X y r +
      2*fee n K J (r-l) (r-x) + δ ≤ 2*p) :
    Slack.improvesBy X M p δ (l,x) (x,y) (y,r) := by
  have h := f.lt.le
  have i := e.lt.le
  have j := g.lt.le
  have hu := s.change le_rfl j i h j i le_rfl (i.trans j) h
  have hv := s.change i le_rfl j (h.trans i) le_rfl j le_rfl (i.trans j) h
  have a : Bin X l r := by
    obtain ⟨z,hz⟩ := f.occ
    exact ⟨by linarith [f.width],z,hz.1,hz.2.trans (i.trans j)⟩
  have ht := trial_opt a (show 0 < avg l x by linarith [floor s.left h])
  rw [Trade.add_trial h (i.trans j),Trade.add_trial i j] at ht
  apply Slack.merge a c
  rw [three_eq s.left s.right f e g,middle f s.left,middle g (s.left.trans (h.trans i)),
    gain,ite_eq_left ⟨s.left,s.right⟩]
  unfold avg at hu hv ht
  linarith

def budget (n : ℕ) (d w : ℝ) :=
  2*d*(2*√(scanLevel n)*√(3*n*w+6*scanLevel n)+6*scanLevel n+4+n*w*d)

theorem bound (s : Window X 0 1 (scanLevel n)) (hl : 0 ≤ L) (hr : R ≤ 1)
    (hw : 1/(n:ℝ) ≤ R-L) (hd : 0 ≤ r-l) (hd' : r-l ≤ d) (hw' : R-L ≤ u) :
    fee n (binCount X L R) (scanLevel n) (r-l) (R-L) ≤ budget n d u := by
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hj := s.level
  have hp := (show 0 ≤ 1/(n:ℝ) by positivity).trans hw
  have hc : (binCount X L R:ℝ) ≤ 3*n*u+6*scanLevel n :=
    (s.upper hl hr hw).trans (by gcongr)
  have hd₀ := hd.trans hd'
  have hu := hp.trans hw'
  unfold fee error budget
  gcongr

open Growth

theorem rate {D : ℕ → ℝ} (hc : Bound D (-(1/3)) (1/3)) (U : ℝ) :
    Bound (fun n => budget n (D n) (U*longWidth n)) 0 (-3) := by
  have hw : Bound (fun n => U*longWidth n) (-(1/3)) (1/3-8) := by
    apply Bound.rewrite ((((Growth.cell 1).mul (invLogPower 8)).scale (U/2)).fit (by norm_num))
    filter_upwards with n
    unfold longWidth
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have hw' := Growth.sample.mul hw
  have hk := (hw'.scale 3).add ((Growth.level.scale 6).fit (by norm_num))
  have he := (Growth.level.sqrt.scale 2).mul hk.sqrt
  have hm := (he.add ((Growth.level.scale 6).fit (by norm_num))).add
    ((Growth.const 4).fit (by norm_num))
  have ht := (hc.scale 2).mul (hm.add ((hw'.mul hc).fit (by norm_num)))
  apply Bound.rewrite (ht.fit (by norm_num))
  filter_upwards with n
  unfold budget
  simp only [mul_assoc]


def radius (n : ℕ) (W : ℝ) := span n (pathCap n W) (scanLevel n)

def Small (n : ℕ) (W U : ℝ) :=
  budget n (radius n W) (U*longWidth n) ≤ 1/6

theorem small {W : ℝ} (hW : 1 ≤ W) (U : ℝ) : ∀ᶠ n : ℕ in atTop, Small n W U := by
  have h : Bound (fun n => radius n W) (-(1/3)) (1/3) :=
    (span_rate (Growth.path hW) (by norm_num)).fit (by norm_num)
  exact ((rate h U).vanish (by norm_num)).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/6))

theorem Small.fee_le {W U : ℝ} (h : Small n W U)
    (s : Region X l r L R (scanLevel n) (binCount X L R))
    (hw : 1/(n:ℝ) ≤ R-L) (hu : R-L ≤ U*longWidth n)
    (hc : cap X (pathCap n W) l r) :
    fee n (binCount X L R) (scanLevel n) (r-l) (R-L) ≤ 1/6 := by
  have hlr : l ≤ r := by linarith [s.lo,s.hi,show 0 ≤ 1/(n:ℝ) by positivity]
  exact (bound s.scan (s.left.trans s.lo) (s.hi.trans s.right) hw (sub_nonneg.mpr hlr)
    (s.scan.length s.left s.right hlr hc) hu).trans h


theorem Small.move {W U : ℝ} (h : Small n W U) (w : Window X 0 1 (scanLevel n))
    (hl : 0 ≤ l) (hr : r ≤ 1) (c : cap X (pathCap n W) l r)
    (f : Bin X l x) (e : Bin X x y) (g : Bin X y r)
    (f' : Bin X l a) (e' : Bin X a b) (g' : Bin X b r)
    (oa : obs X a) (ob : obs X b)
    (hu : max y b - min x a ≤ U*longWidth n)
    (hi : excess X x y + excess X l x + excess X y r + 1 + δ ≤ excess X a b) :
    Slack.improvesBy X (pathCap n W) p δ (l,x) (x,y) (y,r) := by
  have s : Region X l r (min x a) (max y b) (scanLevel n)
      (binCount X (min x a) (max y b)) :=
    ⟨w,hl,hr,le_min f.lt.le f'.lt.le,max_le g.lt.le g'.lt.le,le_rfl⟩
  have ht := h.fee_le s (by linarith [e.width,min_le_left x a,le_max_left y b]) hu c
  apply s.move (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
    f e g f' e' g' oa ob c
  linarith

theorem Small.absorb {W U : ℝ} (h : Small n W U) (w : Window X 0 1 (scanLevel n))
    (hl : 0 ≤ l) (hr : r ≤ 1) (c : cap X (pathCap n W) l r)
    (f : Bin X l x) (e : Bin X x y) (g : Bin X y r)
    (hu : r-x ≤ U*longWidth n)
    (hi : excess X l x + excess X x y + excess X y r + 1 + δ ≤ 2*p) :
    Slack.improvesBy X (pathCap n W) p δ (l,x) (x,y) (y,r) := by
  have s : Region X l r x r (scanLevel n) (binCount X x r) :=
    ⟨w,hl,hr,f.lt.le,le_rfl,le_rfl⟩
  apply Strip.absorb s f e g c
  linarith [h.fee_le s (by linarith [e.width,g.lt]) hu c]

end Strip
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
