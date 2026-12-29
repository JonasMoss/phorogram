module
public import HistogramAIC.LikelihoodTentBound
import Mathlib.Tactic
/-! Uniform control of short selectors and guards using only the occupied cell.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Rule.Change

open Rate
open scoped Classical

variable {n : ℕ} {X Y : Sample n} {g : Rule} {L R l r d : ℝ} {z : Index n}

def labels (X : Sample n) (L R : ℝ) := Finset.univ.filter fun j => X j ∈ Ioc L R

theorem labels_card : (labels X L R).card = binCount X L R := by
  simp [labels,binCount,Finset.sum_boole]

theorem pair_mem (he : g.eligible X L R z) :
    z ∈ labels X L R ×ˢ labels X L R := by
  obtain ⟨a,b,c,_⟩ := he
  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,(c.trans b).le⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.trans c,b.le⟩⟩

theorem pair_card {p : Index n → Prop} [DecidablePred p]
    (hc : binCount X L R ≤ g.limit) (hp : ∀ z, p z → g.eligible X L R z) :
    (Finset.univ.filter p).card ≤ g.limit ^ 2 := by
  refine (Finset.card_le_card (fun z hz => pair_mem (hp z (Finset.mem_filter.mp hz).2))).trans ?_
  rw [Finset.card_product,labels_card,sq]
  exact Nat.mul_le_mul hc hc

theorem Gate.filtered {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    {u v : ι → ℝ} {k : ℕ} (hc : (s.filter p).card ≤ k) (hd : 0 ≤ d)
    (h : ∀ i ∈ s, p i → Gate d (u i) (v i)) :
    Gate (k*d) (∏ i ∈ s, if p i then u i else 1)
      (∏ i ∈ s, if p i then v i else 1) := by
  rw [← Finset.prod_filter,← Finset.prod_filter]
  refine (Gate.prod _ (d:=d) ?_).mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hd)
  intro i hi
  exact h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2

def invWidth (n : ℕ) (g : Rule) := ((n:ℝ)*g.δ)⁻¹

theorem Close.competition [NeZero n] (h : Close X Y d) (hc : binCount X L R ≤ g.limit)
    (he : g.eligible X L R z) :
    let f := fun Z : Sample n => ∏ u, if u ≠ z ∧ g.eligible X L R u then
      smoothTransition ((value X z Z-value X u Z-n*g.δ)/(n*g.δ)) else 1
    Gate (((g.limit:ℝ)^2*slope*(2*(12*g.cap+6))*invWidth n g)*(n*d)) (f X) (f Y) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hd := h.nonneg
  have hp := g.pos
  have ht := zero_le_one.trans g.large
  have hs := slope_nonneg
  dsimp only
  let B := (12*g.cap+6)*(n*d)
  refine (Gate.filtered _ _ (d:=slope*((2*B)/(n*g.δ)))
    (pair_card hc (fun _ h => h.2)) (by unfold B; positivity) ?_).mono ?_
  rotate_left
  · unfold B invWidth
    rw [Nat.cast_pow]
    exact le_of_eq (by ring)
  intro u _ hu
  apply Gate.switch
  rw [← sub_div,abs_div,abs_of_pos (mul_pos hn hp)]
  apply div_le_div_of_nonneg_right _ (mul_pos hn hp).le
  unfold B
  have hz := abs_le.mp (h.value_diff he)
  have hx := abs_le.mp (h.value_diff hu.2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩


theorem Close.edge [NeZero n] (h : Close X Y d) (hc : binCount X L R ≤ g.limit)
    (hd : d ≤ g.δ) :
    let f := fun Z : Sample n => ∏ j, if X j ∈ Icc L R then
      smoothTransition ((min (Z j-L) (R-Z j)-g.δ)/g.δ) else 1
    Gate ((g.limit*slope*invWidth n g)*(n*d)) (f X) (f Y) := by
  intro f
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp := g.pos
  have ht := h.nonneg
  have hs := slope_nonneg
  by_cases hz : ∃ j, X j ∈ Icc L R ∧ X j = L
  · obtain ⟨j,hj,he⟩ := hz
    have zero (Z : Sample n) (hu : Z j-L ≤ g.δ) : f Z = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [ite_eq_left hj]
      exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((min_le_left _ _).trans hu)) hp.le)
    rw [zero X (by linarith),zero Y (by linarith [(abs_le.mp (h.move j)).1])]
    constructor <;> simp [invWidth]
    positivity
  have hcard : (Finset.univ.filter fun j => X j ∈ Icc L R).card ≤ g.limit := by
    rw [← labels_card] at hc
    refine (Finset.card_le_card ?_).trans hc
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_ne hj'.1 (fun e => hz ⟨j,hj',e.symm⟩),hj'.2⟩
  unfold f
  refine (Gate.filtered _ _ (d:=slope*(d/g.δ)) hcard (by positivity) ?_).mono ?_
  · intro j _ _
    apply Gate.switch
    rw [← sub_div,abs_div,abs_of_pos hp,sub_sub_sub_cancel_right]
    apply div_le_div_of_nonneg_right _ hp.le
    apply (abs_min_sub_min_le_max ..).trans
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_left,abs_sub_comm (Y j)]
    exact max_le (h.move j) (h.move j)
  unfold invWidth
  exact le_of_eq (by field_simp)

theorem Close.place_diff (h : Close X Y d) (x : ℝ) :
    |place X X x-place X Y x| ≤ d := by
  unfold place
  split
  · exact h.move _
  simpa using h.nonneg

def inside (X : Sample n) (l r L R : ℝ) :=
  (cuts X l r).filter fun x => L < x ∧ x < R

theorem inside_card (hl : l ≤ L) (hr : R ≤ r) :
    (inside X l r L R).card ≤ binCount X L R := by
  rw [← labels_card]
  refine (Finset.card_le_card (t:=(labels X L R).image X) ?_).trans Finset.card_image_le
  intro x hx
  obtain ⟨hx,a,b⟩ := Finset.mem_filter.mp hx
  simp only [cuts,Finset.mem_insert,Finset.mem_filter,Finset.mem_image] at hx
  rcases hx with he|he|⟨⟨j,_,rfl⟩,_⟩
  · linarith
  · linarith
  exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b.le⟩,rfl⟩


theorem Close.guard [NeZero n] (h : Close X Y d) (hc : binCount X L R ≤ g.limit)
    (hl : l ≤ L) (hr : R ≤ r) :
    Gate (((g.limit:ℝ)^2*slope*2*invWidth n g)*(n*d))
      (g.guardAt X L R l r X) (g.guardAt X L R l r Y) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp := g.pos
  have ht := h.nonneg
  have hs := slope_nonneg
  let S := cuts X l r
  let U := inside X l r L R
  have hcard : ((S ×ˢ S).filter fun p => L < p.1 ∧ p.1 < p.2 ∧ p.2 < R).card ≤
      g.limit ^ 2 := by
    have hu : U.card ≤ g.limit := (inside_card hl hr).trans hc
    refine (Finset.card_le_card (t:=U ×ˢ U) ?_).trans ?_
    · intro p hp'
      obtain ⟨ha,hb,hc',hd⟩ := Finset.mem_filter.mp hp'
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp ha
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx,hb,hc'.trans hd⟩,
        Finset.mem_filter.mpr ⟨hy,hb.trans hc',hd⟩⟩
    rw [Finset.card_product,sq]
    exact Nat.mul_le_mul hu hu
  rw [guardAt,guardAt,← Finset.prod_product',← Finset.prod_product']
  refine (Gate.filtered _ _ (d:=slope*(2*d/g.δ)) hcard (by positivity) ?_).mono ?_
  · intro p _ _
    unfold pairSwitch
    apply Gate.switch
    rw [← sub_div,abs_div,abs_of_pos hp,sub_sub_sub_cancel_right]
    apply div_le_div_of_nonneg_right _ hp.le
    apply (abs_abs_sub_abs_le ..).trans
    have ha := abs_le.mp (h.place_diff p.1)
    have hb := abs_le.mp (h.place_diff p.2)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold invWidth
  rw [Nat.cast_pow]
  exact le_of_eq (by field_simp)

theorem ratio {a b t k : ℝ} (ht : 0 < t) (h : |a-b| ≤ k*t) :
    Gate (slope*k) (smoothTransition (a/t)) (smoothTransition (b/t)) := by
  apply Gate.switch
  rw [← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  exact h

def selectCost (g : Rule) (n : ℕ) :=
  (g.limit:ℝ)^2*slope*(2*(12*g.cap+6))*invWidth n g +
  g.limit*slope*invWidth n g + slope*(12*g.cap+6) + slope + slope + slope*4

theorem Close.strength_diff [NeZero n] (h : Close X Y d) (hc : binCount X L R ≤ g.limit)
    (he : g.eligible X L R z) (hd : d ≤ g.δ) :
    Gate (selectCost g n*(n*d)) (g.strength X L R z X) (g.strength X L R z Y) := by
  have hp := g.large
  have ht : 0 < 3*g.cap := by linarith
  have hu : 0 < g.cap/2 := by linarith
  have ha := abs_le.mp (h.move z.1)
  have hb := abs_le.mp (h.move z.2)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hv := mul_nonneg hn h.nonneg
  have hk := mul_le_mul_of_nonneg_left hp hv
  have h1 := mul_le_mul_of_nonneg_left ha.1 hn
  have h2 := mul_le_mul_of_nonneg_left ha.2 hn
  have h3 := mul_le_mul_of_nonneg_left hb.1 hn
  have h4 := mul_le_mul_of_nonneg_left hb.2 hn
  unfold strength
  refine ((((((h.competition hc he).mul (h.edge hc hd)).mul
    (Gate.switch (d:=(12*g.cap+6)*(n*d)) ?_)).mul (ratio (k:=n*d) ht ?_)).mul
    (ratio (k:=n*d) ht ?_)).mul (ratio (k:=4*(n*d)) hu ?_)).mono ?_
  · rw [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    exact h.value_diff he
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold selectCost
  exact le_of_eq (by ring)


def multiplier (g : Rule) (X : Sample n) (L R l r : ℝ) (z : Index n) (Z : Sample n) :=
  let t := 1/(n:ℝ)+g.δ
  g.guardAt X L R l r Z * (g.strength X L R z Z *
    smoothTransition ((Z z.1-L-t)/t) * smoothTransition ((R-(2*Z z.2-Z z.1)-t)/t))

def gateCost (g : Rule) (n : ℕ) :=
  (g.limit:ℝ)^2*slope*2*invWidth n g + (selectCost g n + slope + slope*3)

theorem Close.multiplier_diff [NeZero n] (h : Close X Y d) (hc : binCount X L R ≤ g.limit)
    (he : g.eligible X L R z) (hd : d ≤ g.δ) (hl : l ≤ L) (hr : R ≤ r) :
    Gate (gateCost g n*(n*d)) (multiplier g X L R l r z X) (multiplier g X L R l r z Y) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ht : 0 < 1/(n:ℝ)+g.δ := add_pos (by positivity) g.pos
  have hu : d ≤ n*d*(1/(n:ℝ)+g.δ) := by
    rw [mul_add,show n*d*(1/(n:ℝ)) = d by field_simp]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hn.le h.nonneg) g.pos.le)
  have ha := abs_le.mp (h.move z.1)
  have hb := abs_le.mp (h.move z.2)
  unfold multiplier
  refine ((h.guard hc hl hr).mul (((h.strength_diff hc he hd).mul (ratio (k:=n*d) ht ?_)).mul
    (ratio (k:=3*(n*d)) ht ?_))).mono ?_
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold gateCost
  exact le_of_eq (by ring)

def cellCost (g : Rule) (n : ℕ) (w : ℝ) := (g.limit:ℝ)^2 * pulseCost g n w (gateCost g n)

def contribution (g : Rule) (X : Sample n) (L R l r : ℝ) (Z : Sample n) (x : ℝ) :=
  g.guardAt X L R l r Z *
    ∑ z : Index n, if binCount X L R ≤ g.limit ∧ g.eligible X L R z
      then g.pulse X L R z (Z,x) else 0

theorem expand (g : Rule) (X : Sample n) (L R l r : ℝ) (Z : Sample n) (x : ℝ) :
    contribution g X L R l r Z x =
      ∑ z ∈ Finset.univ.filter (fun z => binCount X L R ≤ g.limit ∧ g.eligible X L R z),
        multiplier g X L R l r z Z * body X z Z x := by
  rw [contribution,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  split
  · simp only [multiplier,pulse,body,mul_assoc]
  rw [mul_zero]

theorem cost_nonneg [NeZero n] (g : Rule) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ pulseCost g n w (gateCost g n) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hs := slope_nonneg
  have hp := g.pos
  have hg := zero_le_one.trans g.large
  have ht := log_nonneg (by linarith : 1 ≤ 3*(n:ℝ))
  unfold pulseCost gateCost selectCost invWidth logBound
  positivity

theorem Close.cell [NeZero n] (h : Close X Y d) (hd : d ≤ g.δ) (hl : l ≤ L)
    (hr : R ≤ r) (hw : L ≤ R) {x y : ℝ} (hx : |x-y| ≤ d) :
    |contribution g X L R l r X x-contribution g X L R l r Y y| ≤
      cellCost g n (n*(R-L))*d := by
  rw [expand,expand,← Finset.sum_sub_distrib]
  let p := fun z => binCount X L R ≤ g.limit ∧ g.eligible X L R z
  let S := Finset.univ.filter p
  have hc : S.card ≤ g.limit^2 := by
    by_cases hc : binCount X L R ≤ g.limit
    · exact pair_card hc (fun _ hz => hz.2)
    simp [S,p,hc]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  let B := pulseCost g n (n*(R-L)) (gateCost g n)
  refine le_trans (b:=∑ _z ∈ S, B*d) (Finset.sum_le_sum ?_) ?_
  · intro z hz
    obtain ⟨hc',he⟩ := (Finset.mem_filter.mp hz).2
    exact h.gated he hx (h.multiplier_diff hc' he hd hl hr)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  have hh : 0 ≤ B := cost_nonneg g (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hw))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hc : (S.card:ℝ) ≤ (g.limit:ℝ)^2) hh) h.nonneg


theorem outside (X Y : Sample n) {x y : ℝ} (hx : x ∉ Ioo L R) (hy : |x-y| ≤ g.δ) :
    contribution g X L R l r Y y = 0 := by
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro z _
  split
  · by_contra hn
    obtain ⟨ha,hb⟩ := g.pulse_inside X _ _ hn
    dsimp only at ha hb
    have ht : 0 ≤ 1/(n:ℝ) := by positivity
    exact hx ⟨by linarith [(abs_le.mp hy).1],by linarith [(abs_le.mp hy).2]⟩
  rfl

theorem Close.velocity [NeZero n] {m : ℕ} {A B : Fin m → ℝ} {w x y : ℝ}
    (h : Close X Y d) (hd : d ≤ g.δ) (hl : Layout A B l r)
    (hw : 0 ≤ w) (he : ∀ j, n*(B j-A j) = w) (hx : |x-y| ≤ d) :
    |(g.transport X A B l r).velocity (X,x)-(g.transport X A B l r).velocity (Y,y)| ≤
      cellCost g n w*d := by
  have hu : 0 ≤ cellCost g n w*d :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (cost_nonneg g hw)) h.nonneg
  have hz : |x-x| ≤ g.δ := by simpa using g.pos.le
  have ht : |g.total X A B l r (X,x)-g.total X A B l r (Y,y)| ≤ cellCost g n w*d := by
    change |(∑ j, contribution g X (A j) (B j) l r X x) -
      ∑ j, contribution g X (A j) (B j) l r Y y| ≤ _
    rw [← Finset.sum_sub_distrib]
    have off (j) (hj : x ∉ Ioo (A j) (B j)) :
        contribution g X (A j) (B j) l r X x - contribution g X (A j) (B j) l r Y y = 0 := by
      rw [outside X X hj hz,outside X Y hj (hx.trans hd),sub_zero]
    by_cases ha : ∃ j, x ∈ Ioo (A j) (B j)
    · obtain ⟨j,hj⟩ := ha
      rw [Finset.sum_eq_single j]
      · rw [← he j]
        exact h.cell hd (hl.inside j).1 (hl.inside j).2 (hl.length j) hx
      · intro k _ hkj
        apply off k
        intro hk
        rcases hl.ordered k j hkj with ho|ho
        · exact hj.1.not_ge (hk.2.le.trans ho)
        exact hk.1.not_ge (hj.2.le.trans ho)
      simp
    rw [Finset.sum_eq_zero (fun j _ => off j (fun hh => ha ⟨j,hh⟩)),abs_zero]
    exact hu
  apply (abs_max_sub_max_le_max ..).trans
  apply max_le (by rw [sub_self,abs_zero]; exact hu)
  exact (abs_min_sub_min_le_max ..).trans (max_le (by rw [sub_self,abs_zero]; exact hu) ht)

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Rule.Change
