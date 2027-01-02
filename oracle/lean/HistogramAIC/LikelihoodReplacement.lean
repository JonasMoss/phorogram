module
public import HistogramAIC.LikelihoodTieStrip
import Mathlib.Tactic

/-! Local replacement for the short motion.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short



open Rate PoissonGrid Broad
namespace Replace

variable {n : ℕ} {X : Sample n} {l r L R x y a b g h ε : ℝ}

theorem trial_opt (e : Bin X x y) (hg : 0 < g) :
    Trade.trial X x y g ≤ Trade.val X x y := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have hc : 0 < (binCount X x y:ℝ) := by exact_mod_cast (show 0 < binCount X x y from e.count)
  have hw := sub_pos.mpr e.lt
  have hp : 0 < Trade.ht X x y := by unfold Trade.ht; positivity
  have he := log_le_sub_one_of_pos (div_pos hg hp)
  rw [log_div hg.ne' hp.ne'] at he
  have hu := mul_le_mul_of_nonneg_left he hc.le
  have hi : (binCount X x y:ℝ)*(g/Trade.ht X x y-1) = n*(y-x)*g-binCount X x y := by
    unfold Trade.ht
    field_simp
  have hm : n*(y-x)*Trade.ht X x y = binCount X x y := by unfold Trade.ht; field_simp
  rw [hi] at hu
  unfold Trade.val Trade.trial
  rw [hm]
  linarith

theorem middle (e : Bin X x y) (hl : 0 ≤ x) :
    Trade.val X x y = excess X x y + Trade.trial X x y (density ((x+y)/2)) := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have hc : 0 < (binCount X x y:ℝ) := by exact_mod_cast (show 0 < binCount X x y from e.count)
  have hw := sub_pos.mpr e.lt
  let d := density ((x+y)/2)
  have hd : 0 < d := by unfold d density; linarith
  have hm : Rate.mass n x y = (n:ℝ)*(y-x)*d := by unfold Rate.mass cdf d density; ring
  have hp : 0 < Rate.mass n x y := by rw [hm]; positivity
  have hh : Trade.ht X x y = (binCount X x y : ℝ) / Rate.mass n x y * d := by
    rw [hm,Trade.ht]
    field_simp
  have he : (n:ℝ)*(y-x)*Trade.ht X x y = binCount X x y := by unfold Trade.ht; field_simp
  change _ = _ + Trade.trial X x y d
  unfold Trade.val Trade.trial excess dev
  rw [he,hh,log_mul (div_pos hc hp).ne' hd.ne',hm]
  ring

private theorem log_le (hg : 1/4 ≤ g) (hh : 1/4 ≤ h) (hd : g-h ≤ ε) (he : 0 ≤ ε) :
    log g-log h ≤ 4*ε := by
  have hp : 0 < h := by linarith
  have hq : 0 < g := by linarith
  rw [← log_div hq.ne' hp.ne']
  apply (log_le_sub_one_of_pos (div_pos hq hp)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  nlinarith

def charge (X : Sample n) (x y : ℝ) := 4*(binCount X x y:ℝ)+n*(y-x)

theorem trial_diff (hxy : x ≤ y) (hg : 1/4 ≤ g) (hh : 1/4 ≤ h)
    (hd : |g-h| ≤ ε) :
    |Trade.trial X x y g - Trade.trial X x y h| ≤ charge X x y * ε := by
  have he := (abs_nonneg _).trans hd
  obtain ⟨ha,hb⟩ := abs_le.mp hd
  have hu := log_le hg hh hb he
  have hv := log_le hh hg (by linarith) he
  have hc : 0 ≤ (binCount X x y:ℝ) := by positivity
  have hw : 0 ≤ (n:ℝ)*(y-x) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hxy)
  unfold Trade.trial charge
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left hv hc,mul_le_mul_of_nonneg_left hb hw],
    by linarith [mul_le_mul_of_nonneg_left hu hc,mul_le_mul_of_nonneg_left ha hw]⟩



def frozen (X : Sample n) (l r x y g h : ℝ) :=
  Trade.trial X l x g + Trade.trial X x y (density ((x+y)/2)) + Trade.trial X y r h

def base (X : Sample n) (l r L R g h : ℝ) :=
  Trade.trial X l L g + Trade.trial X L R (density L) + Trade.trial X R r h

structure Close (L R g h ε : ℝ) : Prop where
  left : 0 ≤ L
  size : R-L ≤ ε
  small : ε ≤ 1/4
  first : |g-density L| ≤ ε
  last : |h-density L| ≤ ε

theorem Close.floor (c : Close L R g h ε) : 1/4 ≤ g ∧ 1/4 ≤ h := by
  have ha := (abs_le.mp c.first).1
  have hb := (abs_le.mp c.last).1
  unfold density at ha hb
  constructor <;> linarith [c.small,c.left]

theorem frozen_diff (c : Close L R g h ε) (hl : l ≤ L) (hr : R ≤ r)
    (hx : L ≤ x) (hy : y ≤ R) (hxy : x ≤ y) :
    |frozen X l r x y g h - base X l r L R g h| ≤ charge X L R * ε := by
  have hd : 1/4 ≤ density L := by unfold density; linarith [c.left]
  have hm : 1/4 ≤ density ((x+y)/2) := by unfold density; linarith [c.left]
  have he : |density ((x+y)/2)-density L| ≤ ε := by
    unfold density
    exact abs_le.mpr ⟨by linarith [c.size],by linarith [c.size]⟩
  have h₁ := abs_le.mp (trial_diff (X:=X) hx c.floor.1 hd c.first)
  have h₂ := abs_le.mp (trial_diff (X:=X) hxy hm hd he)
  have h₃ := abs_le.mp (trial_diff (X:=X) hy c.floor.2 hd c.last)
  have ht : charge X L R = charge X L x + charge X x y + charge X y R := by
    unfold charge
    rw [count_add X hx (hxy.trans hy),count_add X hxy hy]
    push_cast
    ring
  unfold frozen base
  rw [Trade.add_trial hl hx,Trade.add_trial hy hr,
    Trade.add_trial hx (hxy.trans hy),Trade.add_trial hxy hy,ht]
  apply abs_le.mpr
  constructor <;> linarith

def three (X : Sample n) (l r x y : ℝ) :=
  gain X l x + (gain X x y + gain X y r)

theorem three_eq (hl : 0 ≤ l) (hr : r ≤ 1)
    (a : Bin X l x) (e : Bin X x y) (b : Bin X y r) :
    three X l r x y = Trade.val X l x + Trade.val X y r +
      Trade.trial X x y (density ((x+y)/2)) + excess X x y + offset X r-offset X l := by
  have hu := hl.trans a.lt.le
  have hv := b.lt.le.trans hr
  unfold three gain
  rw [ite_eq_left (And.intro hl (e.lt.le.trans hv)),ite_eq_left (And.intro hu hv),
    ite_eq_left (And.intro (hu.trans e.lt.le) hr),middle e hu]
  ring

theorem compare (hl : 0 ≤ l) (hr : r ≤ 1) (hlL : l ≤ L) (hRr : R ≤ r)
    (c : Close L R (Trade.ht X l x) (Trade.ht X y r) ε)
    (hx : L ≤ x) (hy : y ≤ R) (ha : L ≤ a) (hb : b ≤ R)
    (p : Bin X l x) (e : Bin X x y) (q : Bin X y r)
    (p' : Bin X l a) (e' : Bin X a b) (q' : Bin X b r) :
    excess X a b-excess X x y ≤ three X l r a b-three X l r x y + 2*charge X L R*ε := by
  have hu := (abs_le.mp (frozen_diff (X:=X) c hlL hRr hx hy e.lt.le)).2
  have hv := (abs_le.mp (frozen_diff (X:=X) c hlL hRr ha hb e'.lt.le)).1
  have hg := trial_opt p' (show 0 < Trade.ht X l x by linarith [c.floor.1])
  have hh := trial_opt q' (show 0 < Trade.ht X y r by linarith [c.floor.2])
  rw [three_eq hl hr p' e' q',three_eq hl hr p e q]
  unfold frozen at hu hv
  unfold Trade.val
  unfold Trade.val at hg hh
  linarith



variable {K m : ℕ} {s A B : ℝ} {pre post : List (ℝ × ℝ)}

def Best (X : Sample n) (K : ℕ) (A B : ℝ) (m : ℕ) (s : ℝ) :=
  ∀ t, Seg X (cap X K) (gain X) A B m t → t ≤ s

structure Local (X : Sample n) (K : ℕ) (l r x y : ℝ) : Prop where
  first : Bin X l x
  mid : Bin X x y
  last : Bin X y r
  best : Best X K l r 3 (three X l r x y)

theorem extract (p : Chain X K A B m s (pre ++ (l,x)::(x,y)::(y,r)::post))
    (hp : Best X K A B m s) : A ≤ l ∧ r ≤ B ∧ Local X K l r x y := by
  induction pre generalizing A m s with
  | nil =>
    simp only [List.nil_append] at p
    cases p with
    | cons e₁ _ _ t =>
      cases t with
      | cons e₂ _ _ t =>
        cases t with
        | single e₃ _ => exact ⟨le_rfl,le_rfl,e₁,e₂,e₃,hp⟩
        | @cons _ _ _ k v _ e₃ _ cut tail =>
          refine ⟨le_rfl,tail.lt.le,e₁,e₂,e₃,?_⟩
          intro z hz
          have q := hz.append cut tail.seg
          rw [Nat.add_comm] at q
          have := hp _ q
          unfold three
          linarith
  | cons d ds ih =>
    cases ds <;> cases p with
    | cons e c cut tail =>
      obtain ⟨ha,hb,h⟩ := ih tail (fun t ht => le_of_add_le_add_left
        (hp _ (.cons e c cut ht)))
      exact ⟨e.lt.le.trans ha,hb,h⟩



theorem best_menu {d : ℕ} {F G : Fin d → ℝ} {i : Fin d} {q : ℝ}
    (hs : (menu X K F G).best q i = ((m:ℝ),s)) : Best X K (F i) (G i) m s := by
  intro t p
  have h : ((m:ℝ),t) ∈ choices X K (gain X) (F i) (G i) := mem_choices.mpr ⟨m,rfl,p⟩
  have hn : (choices X K (gain X) (F i) (G i)).Nonempty := ⟨_,h⟩
  have hu := ((menu X K F G).wins q i).2 ((m:ℝ),t)
    (by simpa only [menu,ite_eq_left hn] using h)
  rw [hs] at hu
  change t-q*m ≤ s-q*m at hu
  linarith

theorem Local.margin (p : Local X K l r x y) (hl : 0 ≤ l) (hr : r ≤ 1)
    (c : Close L R (Trade.ht X l x) (Trade.ht X y r) ε)
    (hx : L ≤ x) (hy : y ≤ R)
    (left : Bin X l L) (right : Bin X R r) (hc : cap X K l r)
    {z : Fin n × Fin n} {rule : Rule} (hz : rule.eligible X L R z) :
    Rule.score X z - excess X x y ≤ 2*charge X L R*ε := by
  obtain ⟨ha,hb,hab,hw,_⟩ := hz
  have hu := left.lt.trans ha
  have hv := hb.trans right.lt
  obtain ⟨i,hi⟩ := left.occ
  obtain ⟨j,hj⟩ := right.occ
  have f : Bin X l (X z.1) := ⟨by linarith [left.width],i,hi.1,hi.2.trans ha.le⟩
  have e : Bin X (X z.1) (X z.2) := ⟨hw,z.2,hab,le_rfl⟩
  have g : Bin X (X z.2) r := ⟨by linarith [right.width],j,hb.trans hj.1,hj.2⟩
  unfold cap at hc
  rw [count_add X hu.le (hab.trans hv).le,count_add X hab.le hv.le] at hc
  have hnew : Seg X (cap X K) (gain X) l r 3 (three X l r (X z.1) (X z.2)) :=
    .cons f (by unfold cap; omega) ⟨_,rfl⟩ (.cons e (by unfold cap; omega)
      ⟨_,rfl⟩ (.single g (by unfold cap; omega)))
  unfold Rule.score
  linarith [p.best _ hnew,compare hl hr left.lt.le right.lt.le c hx hy ha.le hb.le
    p.first p.mid p.last f e g]

end Replace


variable {n E D C P K : ℕ} {X : Sample n} {l r ε : ℝ}
    {i j : Fin n} {a : Fin (Pair.joins n+1)} {b : Fin (pieces n E)}

theorem Scale.activate [NeZero n] (h : Scale n E) (hD : 1 ≤ D)
    (hx : Regular X) (w : Window X (start a) (stop a) (scanLevel n))
    (p : Replace.Local X K l r (X i) (X j)) (hl : 0 ≤ l) (hr : r ≤ 1)
    (tiny : Rate.mass n (X i) (X j) ≤ size n D)
    (high : price n C ≤ excess X (X i) (X j))
    (left : 7*size n (D+4) ≤ n*(X i-lower E a b))
    (right : 7*size n (D+4) ≤ n*(upper E a b-X j))
    (level : 1 + 4/size n P ≤ price n C)
    (edge : ∀ k, X ∉ edgeEvent n E D C P (k,i,j))
    (width : X ∉ widthEvent n E D C P (i,j))
    (tie : X ∉ Tie.scheduled n E D C P (i,j))
    (first : Bin X l (lower E a b)) (last : Bin X (upper E a b) r)
    (hc : cap X K l r)
    (close : Replace.Close (lower E a b) (upper E a b) (Trade.ht X l (X i)) (Trade.ht X (X j) r) ε)
    (small : 2*Replace.charge X (lower E a b) (upper E a b)*ε < 4/size n P) :
    (rule h D P (price n C)).Initial X (lower E a b) (upper E a b) (i,j) := by
  have hn := h.base.pos
  have hu : 0 < size n (D+4) := pow_pos (by linarith [h.base.logLarge] : 0 < log n) _
  have hi : lower E a b < X i := by apply lt_of_mul_lt_mul_left _ hn.le; linarith
  have hj : X j < upper E a b := by apply lt_of_mul_lt_mul_left _ hn.le; linarith
  obtain ⟨ha,hb⟩ := (layout a).inside b
  obtain ⟨hk,hw⟩ := h.small_pair hD w (ha.trans hi.le) (hj.le.trans hb) p.mid tiny
  have ht : (n:ℝ)*(rule h D P (price n C)).δ = 1/size n P := mul_div_cancel₀ _ hn.ne'
  refine ⟨h.count_le w b,⟨hi,hj,p.mid.lt,p.mid.width,hk⟩,?_,
    h.edge_test hD hx w p.mid tiny high left right edge,?_,left,right,hw,
    h.width_test hD hx w p.mid tiny high hi.le hj.le width⟩
  · intro z hz he
    have htie := h.tie_test hD hx w p.mid tiny high hi.le hj.le level tie z hz he
    have hwin : Rule.score X z - Rule.score X (i,j) < 4/size n P :=
      (p.margin hl hr close hi.le hj.le first last hc he).trans_lt small
    rw [ht,← mul_div_assoc,mul_one]
    rcases le_abs.mp htie with h₁|h₂ <;> linarith
  rw [ht]
  change price n C - 1/size n P + 1/size n P ≤ excess X (X i) (X j)
  linarith

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
