module
public import HistogramAIC.LikelihoodCellSpeed
import Mathlib.Tactic

/-! Select and switch the winning observation pair in a short-motion cell.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width

/-- Distances use the original coordinate. Length and score switches use
the rescaled coordinate, so a distance tolerance δ gives score tolerance nδ. -/
structure Rule where
  ranks : ℕ
  cap : ℝ
  limit : ℕ
  threshold : ℝ
  δ : ℝ
  pos : 0 < δ
  large : 1 ≤ cap
  bounds : (ranks:ℝ) ≤ cap

namespace Rule
variable {n : ℕ} (g : Rule) {X : Sample n} {L R : ℝ} {z : Fin n × Fin n}

def eligible (X : Sample n) (L R : ℝ) (z : Fin n × Fin n) :=
  L < X z.1 ∧ X z.2 < R ∧ X z.1 < X z.2 ∧ 1/(n:ℝ) ≤ X z.2-X z.1 ∧
    binCount X (X z.1) (X z.2) ≤ g.ranks

def score (X : Sample n) (z : Fin n × Fin n) := Rate.excess X (X z.1) (X z.2)

def wins (X : Sample n) (L R : ℝ) (z : Fin n × Fin n) :=
  binCount X L R ≤ g.limit ∧ g.eligible X L R z ∧
    ∀ u, u ≠ z → g.eligible X L R u → score X u < score X z

open scoped Classical in
def separation (X : Sample n) (L R : ℝ) (z u : Fin n × Fin n) :=
  if u ≠ z ∧ g.eligible X L R u then
    smoothTransition ((score X z-score X u-n*g.δ)/(n*g.δ)) else 1

def edge (L R x : ℝ) :=
  if x ∈ Icc L R then smoothTransition ((min (x-L) (R-x)-g.δ)/g.δ) else 1

def amplitude (X : Sample n) (L R : ℝ) (z : Fin n × Fin n) :=
  (∏ u, g.separation X L R z u) * (∏ i, g.edge L R (X i)) *
  smoothTransition (score X z-g.threshold+1) *
  smoothTransition ((n*(X z.1-L)-3*g.cap)/(3*g.cap)) *
  smoothTransition ((n*(R-X z.2)-3*g.cap)/(3*g.cap)) *
  smoothTransition ((g.cap-n*(X z.2-X z.1))/(g.cap/2))

open scoped Classical in
def pick (X : Sample n) (L R : ℝ) : Candidate :=
  if h : ∃ z, g.wins X L R z then
    ⟨X h.choose.1,X h.choose.2,g.amplitude X L R h.choose⟩
  else ⟨0,0,0⟩

variable {g}

theorem wins.unique {u : Fin n × Fin n} (h : g.wins X L R z) (k : g.wins X L R u) :
    z = u := by
  by_contra hn
  exact (h.2.2 u (Ne.symm hn) k.2.1).not_ge (k.2.2 z hn h.2.1).le

theorem wins.pick_eq (h : g.wins X L R z) :
    g.pick X L R = ⟨X z.1,X z.2,g.amplitude X L R z⟩ := by
  have he : ∃ u, g.wins X L R u := ⟨z,h⟩
  rw [pick,dite_eq_left he,he.choose_spec.unique h]

theorem tie_off {u : Fin n × Fin n} (hz : g.eligible X L R z)
    (hu : g.eligible X L R u) (hne : z ≠ u) (ht : score X u = score X z)
    (top : ∀ b, g.eligible X L R b → score X b ≤ score X z) :
    (g.pick X L R).amp = 0 := by
  have none : ¬∃ b, g.wins X L R b := by
    rintro ⟨b,hb⟩
    by_cases h : z = b
    · subst b; exact (hb.2.2 u hne.symm hu).ne ht
    exact (hb.2.2 z h hz).not_ge (top b hb.2.1)
  rw [pick,dite_eq_right none]

private theorem mul_unit {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

private theorem unit (x : ℝ) : |smoothTransition x| ≤ 1 := by
  rw [abs_of_nonneg (smoothTransition.nonneg x)]
  exact smoothTransition.le_one x

theorem amplitude_le (g : Rule) (X : Sample n) (L R : ℝ) (z : Fin n × Fin n) :
    |g.amplitude X L R z| ≤ 1 := by
  unfold amplitude
  refine mul_unit (mul_unit (mul_unit (mul_unit (mul_unit ?_ ?_) (unit _)) (unit _))
    (unit _)) (unit _)
  · rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro u _
    unfold separation
    split
    · exact unit _
    simp
  rw [Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  unfold edge
  split
  · exact unit _
  simp

theorem valid (g : Rule) (X : Sample n) (hl : 0 ≤ L) (hr : R ≤ 1) :
    ValidCandidate X g.cap (g.pick X L R) := by
  unfold pick
  split
  · rename_i h
    let z := h.choose
    obtain ⟨a,b,c,d,e⟩ := h.choose_spec.2.1
    intro ha
    refine ⟨g.amplitude_le X L R z,hl.trans a.le,b.le.trans hr,
      ⟨d,z.2,c,le_rfl⟩,(Nat.cast_le.mpr e).trans g.bounds,?_⟩
    change (n:ℝ)*(X z.2-X z.1) ≤ g.cap
    by_contra! hh
    have hp : 0 < g.cap := by linarith [g.large]
    have hf := smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hh.le) (half_pos hp).le)
    change g.amplitude X L R z ≠ 0 at ha
    simp [amplitude,hf] at ha
  exact fun h => (h rfl).elim

/-- Only the winner has to be separated from its competitors. -/
structure Clear (g : Rule) (X : Sample n) (L R : ℝ) (z : Fin n × Fin n) : Prop where
  count : binCount X L R ≤ g.limit
  pair : g.eligible X L R z
  gap : ∀ u, u ≠ z → g.eligible X L R u → 2*(n*g.δ) ≤ score X z-score X u
  edges : ∀ i, X i ∈ Icc L R → 2*g.δ ≤ min (X i-L) (R-X i)
  high : g.threshold ≤ score X z
  left : 6*g.cap ≤ n*(X z.1-L)
  right : 6*g.cap ≤ n*(R-X z.2)
  short : n*(X z.2-X z.1) ≤ g.cap/2

theorem Clear.on (h : g.Clear X L R z) : g.pick X L R = ⟨X z.1,X z.2,1⟩ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast z.1.pos
  have hp := mul_pos hn g.pos
  have hc : 0 < g.cap := by linarith [g.large]
  have hw : g.wins X L R z := ⟨h.count,h.pair,fun u hu he => by linarith [h.gap u hu he]⟩
  have hs : (∏ u, g.separation X L R z u) = 1 := by
    apply Finset.prod_eq_one
    intro u _
    unfold separation
    split
    · rename_i hu
      exact smoothTransition.one_of_one_le ((le_div_iff₀ hp).mpr (by linarith [h.gap u hu.1 hu.2]))
    rfl
  have he : (∏ i, g.edge L R (X i)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    unfold edge
    split
    · rename_i hi
      exact smoothTransition.one_of_one_le ((le_div_iff₀ g.pos).mpr (by linarith [h.edges i hi]))
    rfl
  have hd : 0 < 3*g.cap := by positivity
  have ha : g.amplitude X L R z = 1 := by
    rw [amplitude,hs,he]
    have one {a b : ℝ} (x : a = 1) (y : b = 1) : a*b = 1 := by rw [x,y,one_mul]
    refine one (one (one (one (one rfl rfl) ?_) ?_) ?_) ?_
    all_goals apply smoothTransition.one_of_one_le
    all_goals first | linarith [h.high] | rw [le_div_iff₀ hd] | rw [le_div_iff₀ (half_pos hc)]
    all_goals linarith [h.left,h.right,h.short]
  rw [hw.pick_eq,ha]

variable {m : ℕ} {A B : Fin m → ℝ} {φ : Map} {l r t τ J : ℝ} {i : Fin m}

def candidates (g : Rule) (X : Sample n) (A B : Fin m → ℝ) (φ : Map) (i : Fin m) (t : ℝ) :=
  g.pick (φ t ∘ X) (A i) (B i)

def field (g : Rule) (X : Sample n) (l r : ℝ) (A B : Fin m → ℝ) (φ : Map) :=
  cells X l r g.δ A B (g.candidates X A B φ) φ

theorem Clear.active (h : g.Clear (φ t ∘ X) (A i) (B i) z)
    (hd : n*g.δ ≤ 1)
    (clear : ∀ a ∈ cuts X l r, ∀ b ∈ cuts X l r,
      A i < φ t a → φ t a < φ t b → φ t b < B i → 2*g.δ ≤ |φ t b-φ t a-1/(n:ℝ)|) :
    Active X l r g.δ A B (g.candidates X A B φ) φ i (X z.1) (X z.2) t := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast z.1.pos
  have h1 := h.left
  have h2 := h.right
  have h3 := h.short
  simp only [Function.comp_apply] at h1 h2 h3
  refine ⟨h.on,?_,?_,clear⟩ <;> apply le_of_mul_le_mul_left _ hn <;>
    linarith [g.large,mul_div_cancel₀ (1:ℝ) hn.ne']

theorem speed (g : Rule) (K : ℕ) (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r)
    (hj : 0 ≤ J) (ht : 0 < τ) (hu : τ ≤ 1)
    (inside : ∀ i, l ≤ A i ∧ B i ≤ r)
    (sep : ∀ i j, i ≠ j → Disjoint (Ioo (A i) (B i)) (Ioo (A j) (B j)))
    (count : ∀ x y, l ≤ x → y ≤ r → Bin X x y → (binCount X x y:ℝ) ≤ 3*n*(y-x)+6*J)
    (hz : ∀ z, φ 0 z = z)
    (hm : ∀ u ∈ Icc (-τ) τ, StrictMono (φ u))
    (der : ∀ u ∈ Icc (-τ) τ, ∀ z ∈ Icc l r,
      HasDerivAt (fun s => φ s z) (g.field X l r A B φ u z) u) :
    Speed X K l r τ (charge J (radius g.cap)) 0 φ (g.field X l r A B φ) ∧
    ∀ u ∈ Icc (-τ) τ, Stable X l r (φ u) :=
  cells_speed (c:=g.candidates X A B φ) K hl hr hlr g.pos g.large hj ht hu inside sep count
    (fun _ _ i => g.valid _ (hl.trans (inside i).1) ((inside i).2.trans hr)) hz hm der

open PoissonGrid MeasureTheory

theorem score_meas (z : Fin n × Fin n) : Measurable (fun X : Sample n => score X z) := by
  have h := count_meas (measurable_pi_apply z.1) (measurable_pi_apply z.2)
  unfold score Rate.excess Rate.dev Rate.mass cdf
  fun_prop

theorem eligible_meas (g : Rule) (z : Fin n × Fin n) :
    MeasurableSet {X : Sample n | g.eligible X L R z} := by
  have a : Measurable (fun X : Sample n => X z.1) := measurable_pi_apply _
  have b : Measurable (fun X : Sample n => X z.2) := measurable_pi_apply _
  exact (measurableSet_lt measurable_const a).inter ((measurableSet_lt b measurable_const).inter
    ((measurableSet_lt a b).inter ((measurableSet_le measurable_const (b.sub a)).inter
      (measurableSet_le (count_meas a b) measurable_const))))

theorem wins_meas (g : Rule) (z : Fin n × Fin n) :
    MeasurableSet {X : Sample n | g.wins X L R z} := by
  unfold wins
  rw [ofPred_and,ofPred_and,ofPred_forall]
  refine (measurableSet_le (count_meas measurable_const measurable_const) measurable_const).inter
    ((g.eligible_meas z).inter (MeasurableSet.iInter fun u => ?_))
  simp only [imp_iff_not_or,ofPred_or]
  exact (MeasurableSet.const _).union ((g.eligible_meas u).compl.union
    (measurableSet_lt (score_meas u) (score_meas z)))

private theorem smooth_meas {f : Sample n → ℝ} (h : Measurable f) :
    Measurable (fun X => smoothTransition (f X)) :=
  smoothTransition.continuous.measurable.comp h

theorem amplitude_meas (g : Rule) (z : Fin n × Fin n) :
    Measurable (fun X : Sample n => g.amplitude X L R z) := by
  unfold amplitude
  refine Measurable.mul (Measurable.mul (Measurable.mul (Measurable.mul
    (Measurable.mul ?_ ?_) ?_) ?_) ?_) ?_
  · apply Finset.measurable_prod
    intro u _
    unfold separation
    apply Measurable.ite ((MeasurableSet.const _).inter (g.eligible_meas u)) _ measurable_const
    exact smooth_meas ((((score_meas z).sub (score_meas u)).sub measurable_const).div_const _)
  · apply Finset.measurable_prod
    intro i _
    unfold edge
    apply Measurable.ite ((measurable_pi_apply i) measurableSet_Icc) _ measurable_const
    apply smooth_meas
    fun_prop
  · exact smooth_meas (((score_meas z).sub measurable_const).add measurable_const)
  all_goals apply smooth_meas; fun_prop

theorem pick_meas (g : Rule) (f : Candidate → ℝ) (zero : f ⟨0,0,0⟩ = 0)
    (h : ∀ z : Fin n × Fin n,
      Measurable (fun X : Sample n => f ⟨X z.1,X z.2,g.amplitude X L R z⟩)) :
    Measurable (fun X : Sample n => f (g.pick X L R)) := by
  classical
  have he (X : Sample n) : f (g.pick X L R) =
      ∑ z : Fin n × Fin n, if g.wins X L R z then f ⟨X z.1,X z.2,g.amplitude X L R z⟩ else 0 := by
    by_cases hw : ∃ z, g.wins X L R z
    · obtain ⟨z,hz⟩ := hw
      rw [Finset.sum_eq_single z,hz.pick_eq,ite_eq_left hz]
      · exact fun u _ hu => ite_eq_right (fun h => hu (h.unique hz))
      simp
    rw [pick,dite_eq_right hw,zero]
    exact (Finset.sum_eq_zero fun z _ => ite_eq_right (fun h => hw ⟨z,h⟩)).symm
  simp_rw [he]
  exact Finset.measurable_sum _ fun z _ => Measurable.ite (g.wins_meas z) (h z) measurable_const

theorem coordinates (g : Rule) (L R : ℝ) (n : ℕ) :
    Measurable (fun X : Sample n => (g.pick X L R).left) ∧
    Measurable (fun X : Sample n => (g.pick X L R).right) ∧
    Measurable (fun X : Sample n => (g.pick X L R).amp) :=
  ⟨g.pick_meas Candidate.left rfl (fun z => measurable_pi_apply z.1),
   g.pick_meas Candidate.right rfl (fun z => measurable_pi_apply z.2),
   g.pick_meas Candidate.amp rfl (fun z => g.amplitude_meas z)⟩

/-- The score and geometry tests at the current configuration. -/
structure Isolated (g : Rule) (X : Sample n) (L R : ℝ) (z : Fin n × Fin n) : Prop extends
    Clear g X L R z where
  widths : ∀ a b, L < X a → X a < X b → X b < R →
    2*g.δ ≤ |X b-X a-1/(n:ℝ)|

theorem error (g : Rule) (hd : n*g.δ ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r)
    (inside : ∀ j, l ≤ A j ∧ B j ≤ r)
    (sep : ∀ j, j ≠ i → Disjoint (Ioo (A i) (B i)) (Ioo (A j) (B j)))
    (ht : t ∈ Icc (-τ) τ) (hz : ∀ x, φ 0 x = x)
    (hm : ∀ u ∈ Icc (-τ) τ, StrictMono (φ u))
    (der : ∀ u ∈ Icc (-τ) τ, ∀ x ∈ Icc l r,
      HasDerivAt (fun s => φ s x) (g.field X l r A B φ u x) u)
    (isolated : ∀ u ∈ Icc (-τ) τ, g.Isolated (φ u ∘ X) (A i) (B i) z) :
    |slope X φ (g.field X l r A B φ) (X z.1) (X z.2) t - binGap X (X z.1) (X z.2)| ≤
      3*g.cap^2*(1+log (2*g.cap))/n + 6*g.cap^2/n + 16*g.cap^2*log (2*g.cap)*τ := by
  have left (u) (h : u ∈ Icc (-τ) τ) := fixed (c:=g.candidates X A B φ) g.pos h
    (fun j => Or.inl (inside j).1) (hz l) (fun s hs => der s hs l ⟨le_rfl,hlr⟩)
  have right (u) (h : u ∈ Icc (-τ) τ) := fixed (c:=g.candidates X A B φ) g.pos h
    (fun j => Or.inr (inside j).2) (hz r) (fun s hs => der s hs r ⟨hlr,le_rfl⟩)
  have h0 : (0:ℝ) ∈ Icc (-τ) τ := by constructor <;> linarith [ht.1,ht.2]
  have orig : g.eligible X (A i) (B i) z := by
    have eq : φ 0 ∘ X = X := funext fun a => hz (X a)
    simpa only [eq] using (isolated 0 h0).pair
  obtain ⟨ha,hb,hxy,hw,hk⟩ := orig
  have e : Bin X (X z.1) (X z.2) := ⟨hw,z.2,hxy,le_rfl⟩
  refine cells_error (c:=g.candidates X A B φ) (i:=i) e g.pos ht hz hm
    (fun u h => by rw [left u h]; exact hl) (fun u h => by rw [right u h]; exact hr)
    der sep ?_ ((inside i).1.trans ha.le) (hb.le.trans (inside i).2)
    (.inr (.inr ⟨_,rfl⟩)) (.inr (.inr ⟨_,rfl⟩)) ((Nat.cast_le.mpr hk).trans g.bounds)
    (fun u h => (isolated u h).short.trans (half_le_self (by linarith [g.large])))
  intro u hu
  apply (isolated u hu).toClear.active hd
  intro a ha' b hb' hlo hlt hhi
  have obs (x : ℝ) (hx : x ∈ cuts X l r) (hx' : φ u x ∈ Ioo (A i) (B i)) :
      ∃ j, X j = x := by
    simp only [cuts,Finset.mem_insert,Finset.mem_filter,Finset.mem_image] at hx
    rcases hx with rfl|rfl|⟨⟨j,_,hj⟩,_⟩
    · linarith [left u hu,(inside i).1,hx'.1]
    · linarith [right u hu,(inside i).2,hx'.2]
    exact ⟨j,hj⟩
  obtain ⟨a',rfl⟩ := obs a ha' ⟨hlo,hlt.trans hhi⟩
  obtain ⟨b',rfl⟩ := obs b hb' ⟨hlo.trans hlt,hhi⟩
  exact (isolated u hu).widths a' b' hlo hlt hhi

end Rule
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width
