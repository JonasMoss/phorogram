import RandomCuts.Grow
import PricedTree.Main

/-! # Pruning at a price below t₂

The seen gains are stochastically larger than those in pure noise, where the mean best score is
unbounded. The noise that the best tree keeps is at least half its score, up to a constant. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)
open PricedTree (Field noise child meanGain)
variable {l t : ℝ} {d : ℕ}

open Classical in
/-- The nodes at which a rule cuts, given the seen gains at all nodes. -/
def cutSet (R : Rule) : ℕ → (List Bool → ℝ) → Finset (List Bool)
  | 0, _ => ∅
  | d+1, g => if R d g then insert [] ((cutSet R d fun v => g (false :: v)).image (List.cons false) ∪
      (cutSet R d fun v => g (true :: v)).image (List.cons true)) else ∅

theorem score_succ {g : List Bool → ℝ} (h : 0 ≤ g []) (t : ℝ) (d : ℕ) : score t (d+1) g =
    max 0 (g [] - t + score t d (fun v => g (false :: v)) + score t d (fun v => g (true :: v))) := by
  change max 0 (√(g []) ^ 2 - t + _ + _) = _
  rw [Real.sq_sqrt h]; rfl

theorem score_nonneg (t : ℝ) (d : ℕ) (g : List Bool → ℝ) : 0 ≤ score t d g := PricedTree.gain_nonneg _ _ _

theorem cut_sum (R : Rule) (f g : List Bool → ℝ) (d : ℕ) : ∑ v ∈ cutSet R (d+1) g, f v =
    open Classical in if R d g then f [] + ((∑ v ∈ cutSet R d (fun v => g (false :: v)), f (false :: v)) +
      ∑ v ∈ cutSet R d (fun v => g (true :: v)), f (true :: v)) else 0 := by
  classical
  rw [cutSet]
  split_ifs with h
  · rw [Finset.sum_insert (by simp), Finset.sum_union, Finset.sum_image (by simp), Finset.sum_image (by simp)]
    exact Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨y, _, h⟩ := Finset.mem_image.mp h2
      simp at h
  · simp

/-- The cuts form a tree. -/
theorem cut_tree (R : Rule) (d : ℕ) : ∀ g, PricedTree.Pruned (cutSet R d g) ∧ ∀ v ∈ cutSet R d g, v.length < d := by
  classical
  induction d with
  | zero => intro g; simp [cutSet, PricedTree.Pruned]
  | succ d ih =>
    intro g
    rw [cutSet]
    split_ifs with h
    swap
    · simp [PricedTree.Pruned]
    have mem (b : Bool) (v : List Bool) : b :: v ∈ insert [] ((cutSet R d fun v => g (false :: v)).image (List.cons false) ∪
        (cutSet R d fun v => g (true :: v)).image (List.cons true)) ↔ v ∈ cutSet R d fun v => g (b :: v) := by
      cases b <;> simp
    constructor
    · rintro v hv u hu
      rcases u with _ | ⟨c, u⟩
      · exact Finset.mem_insert_self _ _
      rcases v with _ | ⟨b, v⟩
      · simp at hu
      obtain ⟨rfl, hu'⟩ := List.cons_prefix_cons.mp hu
      exact (mem c u).mpr ((ih _).1 v ((mem c v).mp hv) u hu')
    · rintro v hv
      rcases v with _ | ⟨b, v⟩
      · simp
      · have := (ih _).2 v ((mem b v).mp hv)
        rw [List.length_cons]; omega

/-- Pruning by price keeps a tree with the largest score. -/
theorem price_best {t : ℝ} (d : ℕ) : ∀ {g : List Bool → ℝ}, (∀ v, 0 ≤ g v) →
    ∑ v ∈ cutSet (price t) d g, (g v - t) = score t d g := by
  induction d with
  | zero => intro g _; simp [cutSet, score, PricedTree.gain]
  | succ d ih =>
    intro g hg
    rw [cut_sum, ih fun v => hg _, ih fun v => hg _]
    have e := score_succ (hg []) t d
    split_ifs with h
    · rw [price, e] at h
      rw [e, max_eq_right (by by_contra hc; rw [max_eq_left (by linarith)] at h; exact lt_irrefl _ h)]; ring
    · exact le_antisymm (score_nonneg _ _ _) (not_lt.mp h)

/-- The cost is that of one bin, plus the noise and minus the bias of every cut. -/
theorem excess_sum (R : Rule) (d : ℕ) : ∀ {V : Tree ℝ} {l : ℝ} (Z : Field), In V → 0 ≤ l →
    excess R d V l Z = l^3/12 + ∑ v ∈ cutSet R d (view V l Z), (Z v^2 - bent v V l^2) := by
  induction d with
  | zero => intro V l Z _ _; simp [excess, cutSet]
  | succ d ih =>
    intro V l Z hV hl
    have h1 := (hV []).1
    have h2 := sub_pos.mpr (hV []).2
    rw [excess, cut_sum]
    split_ifs
    · rw [ih (child false Z) (hV.below false) (by positivity), ih (child true Z) (hV.below true) (by positivity)]
      have e : bent [] V l ^2 = l^3*(V []*(1-V []))/4 := by
        change (√_/2)^2 = _
        rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
      rw [e]
      have c (b : Bool) (f : List Bool → ℝ) (v) : child b f v = f (b :: v) := rfl
      simp only [c]
      change _ = l^3/12 + (Z []^2 - _ + (∑ v ∈ cutSet R d (view (below false V) (l*V []) (child false Z)),
        (Z (false :: v)^2 - bent v (below false V) (l*V [])^2) +
        ∑ v ∈ cutSet R d (view (below true V) (l*(1-V [])) (child true Z)),
          (Z (true :: v)^2 - bent v (below true V) (l*(1-V []))^2)))
      ring
    · simp

/-- The kept noise is at least half the score. -/
theorem score_le_excess (ht : 0 ≤ t) (d : ℕ) : ∀ {V : Tree ℝ} {l : ℝ} (Z : Field), In V → 0 ≤ l →
    score t d (view V l Z)/2 - l^3/12 ≤ excess (price t) d V l Z := by
  induction d with
  | zero => intro V l Z _ hl; have : 0 ≤ l^3 := by positivity
            rw [excess]; change 0/2 - _ ≤ _; linarith
  | succ d ih =>
    intro V l Z hV hl
    have h1 := (hV []).1
    have h2 := sub_pos.mpr (hV []).2
    have a := ih (child false Z) (hV.below false) (l := l*V []) (by positivity)
    have b := ih (child true Z) (hV.below true) (l := l*(1-V [])) (by positivity)
    have l3 : 0 ≤ l^3 := by positivity
    have e := score_succ (g := view V l Z) (sq_nonneg _) t d
    rw [excess]
    split_ifs with h
    · rw [price, e] at h
      rw [e, max_eq_right (by by_contra hc; rw [max_eq_left (by linarith)] at h; exact lt_irrefl _ h)]
      have e1 : view V l Z [] = (Z [] - half l (V []))^2 := rfl
      have e2 : half l (V [])^2 = l^3*(V []*(1-V []))/4 := by
        rw [half, div_pow, Real.sq_sqrt (by positivity)]; norm_num
      have e3 (b : Bool) : (fun v => view V l Z (b :: v)) =
          view (below b V) (if b then l*(1-V []) else l*V []) (child b Z) := by cases b <;> rfl
      rw [e1, e3 false, e3 true]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      have : (l*V [])^3/12 + (l*(1-V []))^3/12 = l^3/12 - l^3*(V []*(1-V []))/4 := by ring
      nlinarith [sq_nonneg (Z [] + half l (V []))]
    · have : score t (d+1) (view V l Z) ≤ 0 := not_lt.mp h
      linarith

/-- Seen gains give larger scores than pure noise. -/
theorem score_mono (t : ℝ) (d : ℕ) : ∀ (V : Tree ℝ) (l : ℝ) {h : ℝ → ℝ}, Monotone h → (∀ x, 0 ≤ h x) →
    ∫⁻ Z, ENNReal.ofReal (h (PricedTree.gain t d Z)) ∂noise ≤
      ∫⁻ Z, ENNReal.ofReal (h (score t d (view V l Z))) ∂noise := by
  induction d with
  | zero => intro V l h _ _; exact le_rfl
  | succ d ih =>
    intro V l h hh h0
    have hm := hh.measurable
    let S (b : Bool) (Z : Field) := score t d (view (below b V) (if b then l*(1-V []) else l*V []) Z)
    have sm (b) : Measurable (S b) := (score_meas t d).comp (view_meas measurable_const measurable_const measurable_id)
    have gm := PricedTree.gain_meas t d
    have mon {f : ℝ → ℝ} (hf : Monotone f) : Monotone fun x => h (max 0 (f x)) := fun x y hxy =>
      hh (max_le_max le_rfl (hf hxy))
    have e1 := PricedTree.split.lintegral_comp (f := fun Z => ENNReal.ofReal (h (PricedTree.gain t (d+1) Z)))
      (by have := PricedTree.gain_meas t (d+1); fun_prop)
    have e2 := PricedTree.split.lintegral_comp (f := fun Z => ENNReal.ofReal (h (score t (d+1) (view V l Z))))
      (by have : Measurable fun Z => score t (d+1) (view V l Z) :=
            (score_meas t (d+1)).comp (view_meas measurable_const measurable_const measurable_id)
          fun_prop)
    rw [← e1, ← e2]
    have s0 := sm false; have s1 := sm true
    calc ∫⁻ p : ℝ × Field × Field, ENNReal.ofReal (h (PricedTree.gain t (d+1) (PricedTree.join p)))
          ∂nor.prod (noise.prod noise)
        = ∫⁻ p : ℝ × Field × Field, ENNReal.ofReal (h (max 0 (p.1^2 - t + PricedTree.gain t d p.2.1 +
          PricedTree.gain t d p.2.2))) ∂nor.prod (noise.prod noise) := rfl
      _ ≤ ∫⁻ p : ℝ × Field × Field, ENNReal.ofReal (h (max 0 (p.1^2 - t + PricedTree.gain t d p.2.1 +
          S true p.2.2))) ∂nor.prod (noise.prod noise) := by
          rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
          refine lintegral_mono fun z => ?_
          rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
          exact lintegral_mono fun Z => ih (below true V) (l*(1-V []))
            (h := fun x => h (max 0 (z^2 - t + PricedTree.gain t d Z + x))) (mon fun x y hxy => by gcongr) fun _ => h0 _
      _ ≤ ∫⁻ p : ℝ × Field × Field, ENNReal.ofReal (h (max 0 (p.1^2 - t + S false p.2.1 +
          S true p.2.2))) ∂nor.prod (noise.prod noise) := by
          rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
          refine lintegral_mono fun z => ?_
          rw [lintegral_prod_symm _ (by fun_prop), lintegral_prod_symm _ (by fun_prop)]
          exact lintegral_mono fun Z => ih (below false V) (l*V [])
            (h := fun x => h (max 0 (z^2 - t + x + S true Z))) (mon fun x y hxy => by gcongr) fun _ => h0 _
      _ ≤ ∫⁻ p : ℝ × Field × Field, ENNReal.ofReal (h (max 0 ((p.1-half l (V []))^2 - t + S false p.2.1 +
          S true p.2.2))) ∂nor.prod (noise.prod noise) := by
          have sw (φ : ℝ → ℝ) (hφ : Measurable φ) := lintegral_prod_symm (μ := nor) (ν := noise.prod noise)
            (fun p : ℝ × Field × Field => ENNReal.ofReal (h (max 0 (φ p.1 - t + S false p.2.1 + S true p.2.2))))
            (by fun_prop)
          refine (sw (fun z => z^2) (by fun_prop)).trans_le (le_trans ?_
            (sw (fun z => (z-half l (V []))^2) (by fun_prop)).ge)
          refine lintegral_mono fun q => ?_
          have hq : Monotone fun x : ℝ => h (max 0 (x - t + S false q.1 + S true q.2)) :=
            mon (f := fun x => x - t + S false q.1 + S true q.2) fun x y hxy => by
              dsimp only; linarith
          exact nor_mono hq (fun _ => h0 _) (half_nonneg _ _)
      _ = ∫⁻ p : ℝ × Field × Field, ENNReal.ofReal (h (score t (d+1) (view V l (PricedTree.join p))))
          ∂nor.prod (noise.prod noise) := lintegral_congr fun p => by
          rw [score_succ (g := view V l (PricedTree.join p)) (sq_nonneg _)]; rfl

theorem gain_deeper (t : ℝ) (d : ℕ) : ∀ Z, PricedTree.gain t d Z ≤ PricedTree.gain t (d+1) Z := by
  induction d with
  | zero => intro Z; exact PricedTree.gain_nonneg _ _ _
  | succ d ih =>
    intro Z
    exact max_le_max le_rfl (add_le_add (add_le_add le_rfl (ih _)) (ih _))

theorem price_low (ht : 0 ≤ t) (hl : 0 ≤ l) (d : ℕ) : meanGain t d/2 - l^3/12 ≤ mean (price t) d l := by
  have i := excess_int (price_meas t) d hl
  have m : Measurable fun q : Tree ℝ × Field => score t d (view q.1 l q.2) :=
    (score_meas t d).comp (view_meas measurable_fst measurable_const measurable_snd)
  have low : ∀ᵐ q ∂base, score t d (view q.1 l q.2) ≤ 2*excess (price t) d q.1 l q.2 + l^3/6 := by
    filter_upwards [base_in] with q hq
    linarith [score_le_excess ht d q.2 hq hl]
  have ib : Integrable (fun q : Tree ℝ × Field => 2*excess (price t) d q.1 l q.2 + l^3/6) base :=
    (i.const_mul 2).add (integrable_const _)
  have is : Integrable (fun q : Tree ℝ × Field => score t d (view q.1 l q.2)) base :=
    ib.mono' m.aestronglyMeasurable (low.mono fun q hq => by rwa [Real.norm_of_nonneg (score_nonneg _ _ _)])
  have h1 : meanGain t d ≤ ∫ q, score t d (view q.1 l q.2) ∂base := by
    rw [meanGain, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun Z => PricedTree.gain_nonneg _ _ _)
      (PricedTree.gain_meas t d).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => score_nonneg _ _ _) m.aestronglyMeasurable]
    refine ENNReal.toReal_mono ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => score_nonneg _ _ _)).mp is.2).ne ?_
    rw [base, lintegral_prod _ m.ennreal_ofReal.aemeasurable]
    refine le_trans ?_ (lintegral_mono (f := fun _ => ∫⁻ Z, ENNReal.ofReal (PricedTree.gain t d Z) ∂noise) fun V => ?_)
    · rw [lintegral_const, measure_univ, mul_one]
    · have := score_mono t d V l (h := fun x => max 0 x) (fun _ _ h => max_le_max le_rfl h) fun _ => le_max_left _ _
      simp only [max_eq_right (PricedTree.gain_nonneg _ _ _), max_eq_right (score_nonneg _ _ _)] at this
      exact this
  have h2 := integral_mono_ae is ib low
  have h3 : ∫ q : Tree ℝ × Field, (2*excess (price t) d q.1 l q.2 + l^3/6) ∂base = 2*mean (price t) d l + l^3/6 := by
    refine (integral_add (i.const_mul 2) (integrable_const _)).trans ?_
    rw [integral_const_mul, integral_const, probReal_univ, one_smul]; rfl
  linarith

/-- **Pruning at too low a price.** -/
theorem price_grows (h0 : 0 ≤ t) (h : ¬PricedTree.Bounded t) (hl : 0 ≤ l) :
    Tendsto (fun d => mean (price t) d l) atTop atTop := by
  have mono : Monotone (meanGain t) := monotone_nat_of_le_succ fun d =>
    integral_mono (PricedTree.gain_int t d) (PricedTree.gain_int t (d+1)) (gain_deeper t d)
  have top : Tendsto (meanGain t) atTop atTop := tendsto_atTop_atTop_of_monotone mono fun b => by
    by_contra! hc
    exact h ⟨b, by rintro _ ⟨d, rfl⟩; exact (hc d).le⟩
  exact tendsto_atTop_mono (price_low h0 hl)
    (tendsto_atTop_add_const_right _ _ (top.atTop_div_const (by norm_num)))

/-- 3.69 is below the price t₂. -/
theorem unbounded_at (ht : t ≤ 3.69) : ¬PricedTree.Bounded t := by
  refine fun hb => PricedTree.unbounded_below (t := 3.69) (by norm_num) ?_ (hb.mono ht)
  have h1 : Real.log (3.69/4) ≥ -(0.0807) := by
    have h : Real.exp (-(0.0807:ℝ)) ≤ 3.69/4 := by
      have := Real.exp_bound (x := -0.0807) (by norm_num [abs_of_neg]) (n := 4) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at this
      have := (abs_le.mp this).2
      norm_num at this ⊢; linarith
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr h
  rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h1
  have := Real.log_two_gt_d9
  norm_num at h1 this ⊢
  linarith

end OracleCount.RandomCuts
