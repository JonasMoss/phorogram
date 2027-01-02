module
public import Patterns.WindowCost
import Mathlib.Tactic

/-! # A deterministic lower bound for visible partitions

See oracle/notes/split-patterns.md, section 7.1. A simultaneous bound for
the old menu on macroscopic blocks transfers to every sufficiently fine
new partition on the same path. The accuracy of the approximating tree
may depend on both the path and the target.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns

open Real Set Filter
open scoped Topology
variable {ι κ : Type*} {S : ι → Pattern} {T : κ → Pattern}

namespace Window
variable {u : PTree T} {t : PTree S} {δ m l r η γ ε : ℝ}
    {P : ℝ → ℝ} {d : ℝ → ℝ → ℝ}

def Stable (u : PTree T) (d : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (ε δ : ℝ) : Prop :=
  ∀ e ∈ u.bins 0 1, ∀ a b, |a-e.1| < δ → |b-e.2| < δ →
    d a b ≤ d e.1 e.2 + ε*(b-a) ∧ P 0 - ε ≤ P (log (b-a))

theorem stable (h : Sees S T) (u : PTree T) (hε : 0 < ε)
    (hd : ∀ a b, a < b → ContinuousAt (Function.uncurry d) (a,b))
    (hp : Continuous P)
    (hper : ∀ z ∈ AddSubgroup.closure (logSteps S), Function.Periodic P z) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Stable u d P ε δ := by
  unfold Stable
  apply (eventually_all_finset _).mpr
  intro e he
  have hw := (u.inside zero_lt_one he).2.1
  have hz : log (e.2-e.1) ∈ delays T := by
    have he' := reach_log u zero_lt_one he
    rw [sub_zero, log_one, sub_zero] at he'
    exact (AddSubgroup.closure (logSteps T)).le_topologicalClosure he'
  have h0 : P (log (e.2-e.1)) = P 0 := by simpa using h.periods hp hper hz 0
  have ha : ContinuousAt (fun z : ℝ × ℝ => d z.1 z.2 - ε*(z.2-z.1)) e :=
    (hd _ _ hw).sub (continuousAt_const.mul (continuousAt_snd.sub continuousAt_fst))
  have hb : ContinuousAt (fun z : ℝ × ℝ => P (log (z.2-z.1))) e :=
    hp.continuousAt.comp ((continuousAt_snd.sub continuousAt_fst).log (sub_pos.mpr hw).ne')
  have h₁ := ha.eventually (gt_mem_nhds (show d e.1 e.2 - ε*(e.2-e.1) < d e.1 e.2 from
    sub_lt_self _ (mul_pos hε (sub_pos.mpr hw))))
  have h₂ := hb.eventually (lt_mem_nhds (show P 0 - ε < P (log (e.2-e.1)) by linarith))
  obtain ⟨s,hs,hclose⟩ := Metric.eventually_nhds_iff.mp (h₁.and h₂)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hs)] with δ hδ
  intro a b h1 h2
  have hz := hclose (y := (a,b)) (by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact (max_lt h1 h2).trans hδ)
  exact ⟨sub_le_iff_le_add.mp hz.1.le,hz.2.le⟩

/-- A lower bound on all old intervals, expressed as cost per unit length. -/
def Blocks (S : ι → Pattern) (d : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (η γ : ℝ) : Prop :=
  ∀ l r, 0 ≤ l → r ≤ 1 → η*γ ≤ r-l → r-l ≤ γ →
    ∀ t : PTree S, P (log (r-l)) * (r-l) ≤ t.fold d l r

structure Control (S : ι → Pattern) (u : PTree T) (d : ℝ → ℝ → ℝ)
    (P : ℝ → ℝ) (η γ ε δ m : ℝ) : Prop where
  positive : 0 < η
  pieces : ∀ i j, η ≤ (S i).p j
  nonneg : ∀ a b, a < b → 0 ≤ d a b
  period : ∀ z ∈ AddSubgroup.closure (logSteps S), Function.Periodic P z
  blocks : Blocks S d P η γ
  small : ∀ e ∈ u.bins 0 1, e.2-e.1 ≤ γ/2
  large : ∀ e ∈ u.bins 0 1, m ≤ e.2-e.1
  pos : 0 < δ
  target : 4*δ < m
  split : 2*δ < η*(m-2*δ)
  root : 2*δ < η*γ
  mesh : 8*δ < γ
  stable : Stable u d P ε δ

theorem Control.interior (c : Control S u d P η γ ε δ m) (h : Trace u δ t l r)
    (hl : 0 ≤ l) (hr : r ≤ 1) (lo : η*γ ≤ r-l) (hi : r-l ≤ γ) :
    (P 0 - 2*ε)*(r-l) ≤ account u d r - account u d l := by
  have hw := c.root.trans_le lo
  have lr : l < r := by linarith [c.pos]
  have wide := h.leaves c.large c.pos c.positive c.pieces c.split hl hr hw
  have local_est (b : ℝ × ℝ) (hb : b ∈ t.bins l r) :
      d b.1 b.2 ≤ (account u d b.2 + ε*b.2) - (account u d b.1 + ε*b.1) ∧
      P 0 - ε ≤ P (log (b.2-b.1)) := by
    obtain ⟨e,he,h₁,h₂,h₃,h₄⟩ := h.pair c.large c.pos c.target hl hr lr hb (wide b hb)
    have hs := c.stable e he b.1 b.2 h₁ h₂
    exact ⟨by linarith [hs.1,account_jump c.nonneg he h₃ h₄],hs.2⟩
  have pay := t.charge_le (l := l) (r := r) (fun x => account u d x + ε*x) d
    (fun b hb => (local_est b hb).1)
  obtain ⟨b,hb,_⟩ := t.cover (show l ∈ Ico l r from ⟨le_rfl,lr⟩)
  have hp := (local_est b hb).2
  have hper := (c.period _ (reach_log t lr hb)) (log (r-l))
  rw [show log (r-l) + (log (b.2-b.1) - log (r-l)) = log (b.2-b.1) by ring] at hper
  rw [hper] at hp
  have := mul_le_mul_of_nonneg_right hp (sub_pos.mpr lr).le
  linarith only [this,pay,c.blocks l r hl hr lo hi t]

/-- A terminal old cell longer than γ cannot reach the central part.
Use a target mark strictly away from both artificial window ends. -/
theorem Control.no_long (c : Control S u d P η γ ε δ m)
    (h : Trace u δ (PTree.leaf (S := S)) l r) (hl : l < 1-2*γ) (hr : 2*γ < r)
    (hg : γ < 1/4) (hw : γ < r-l) : False := by
  have hd := c.pos
  have hg' := c.mesh
  let x := max l 0 + 2*δ
  have x₁ : l + δ < x := by unfold x; linarith [le_max_left l (0:ℝ)]
  have x₂ : δ < x := by unfold x; linarith [le_max_right l (0:ℝ)]
  have x₃ : x + γ/2 < 1 - δ := by unfold x; rcases max_choice l 0 with a|a <;> rw [a] <;> linarith
  have x₄ : x + γ/2 < r - δ := by unfold x; rcases max_choice l 0 with a|a <;> rw [a] <;> linarith
  obtain ⟨e,he,ex,xe⟩ := u.cover (show x ∈ Ico 0 1 from ⟨by linarith,by linarith⟩)
  have w := c.small e he
  have a : e.2 ∈ u.marks 0 1 := Or.inr (Or.inr ⟨e,he,Or.inr rfl⟩)
  have b := h.gap (l,r) (by simp [PTree.bins]) _ a (by linarith) (by linarith)
  change e.2 ≤ l + δ ∨ r - δ ≤ e.2 at b
  rcases b with b|b <;> linarith

def trim (γ x : ℝ) := min (1-2*γ) (max (2*γ) x)

theorem trim_le (lr : l ≤ r) : trim γ r - trim γ l ≤ r-l := by
  unfold trim
  rcases max_choice (2*γ) r with a|a <;> rcases max_choice (2*γ) l with b|b <;>
    rw [a,b] <;> simp only [min_def] <;> split_ifs <;>
    linarith [le_max_left (2*γ) l,le_max_left (2*γ) r,le_max_right (2*γ) l,le_max_right (2*γ) r]

/-- Stop at first nodes of length at most γ. Only the part from 2γ to
1-2γ is charged. A stopped block that meets it is inside the window. -/
theorem Control.pay (c : Control S u d P η γ ε δ m) (h : Trace u δ t l r)
    (hg : γ < 1/4) (hz : 0 ≤ P 0 - 2*ε) (lo : η*γ ≤ r-l) :
    (P 0 - 2*ε)*(trim γ r - trim γ l) ≤ account u d r - account u d l := by
  induction t generalizing l r with
  | _ =>
    have hδ := c.pos
    have hw := c.root.trans_le lo
    have lr : l < r := by linarith
    have pos := sub_nonneg.mpr (account_mono u c.nonneg lr.le)
    by_cases hzero : trim γ r ≤ trim γ l
    · exact (mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr hzero)).trans pos
    have hl : l < 1-2*γ := by
      by_contra! a
      apply hzero
      unfold trim
      rw [min_eq_left (a.trans (le_max_right _ _))]
      exact min_le_left _ _
    have hr : 2*γ < r := by
      by_contra! a
      apply hzero
      unfold trim
      rw [max_eq_left a]
      exact min_le_min le_rfl (le_max_left _ _)
    by_cases hi : r-l ≤ γ
    · exact (mul_le_mul_of_nonneg_left (trim_le lr.le) hz).trans
        (c.interior h (by linarith) (by linarith) lo hi)
    push Not at hi
    first
    | exact (c.no_long h hl hr hg hi).elim
    | rename_i i ch ih
      let F := fun x => account u d x - (P 0 - 2*ε)*trim γ x
      have hs : 0 ≤ ∑ j : Fin (S i).k, (F ((S i).knot l r (j+1)) - F ((S i).knot l r j)) := by
        apply Finset.sum_nonneg
        intro j _
        have hj : η*γ ≤ (S i).knot l r (j+1) - (S i).knot l r j := by
          rw [Pattern.knot_diff]
          exact (mul_le_mul_of_nonneg_left hi.le c.positive.le).trans
            (mul_le_mul_of_nonneg_right (c.pieces i j) (sub_pos.mpr lr).le)
        dsimp [F]
        linarith only [ih j (h.child j) hj]
      rw [Pattern.telescope] at hs
      dsimp [F] at hs
      linarith only [hs]

/-- The only input about the old infimum is a bound on fixed-size blocks.
The bound may have a uniform additive error in P. No attainment required. -/
theorem transfer (h : Sees S T) (hη : 0 < η) (hη' : η ≤ 1)
    (hf : ∀ i j, η ≤ (S i).p j) (hγ : 0 < γ) (hg : γ < 1/4)
    (hd : ∀ a b, a < b → ContinuousAt (Function.uncurry d) (a,b))
    (hn : ∀ a b, a < b → 0 ≤ d a b)
    (hp : Continuous P)
    (hper : ∀ z ∈ AddSubgroup.closure (logSteps S), Function.Periodic P z)
    (hb : Blocks S d P η γ)
    (u : PTree T) (hu : ∀ e ∈ u.bins 0 1, e.2-e.1 ≤ γ/2) :
    (1-4*γ)*P 0 ≤ u.fold d 0 1 := by
  have ha : 0 ≤ u.fold d 0 1 :=
    (account_left u d le_rfl).trans ((account_mono u hn zero_le_one).trans
      (account_right u d le_rfl))
  by_contra! fail
  obtain ⟨ε,hε,ep⟩ : ∃ ε > (0:ℝ), u.fold d 0 1 < (1-4*γ)*(P 0 - 2*ε) := by
    have h₀ : 0 < 1-4*γ := by linarith
    have hgap := (div_lt_iff₀' h₀).mpr fail
    obtain ⟨w,h₁,h₂⟩ := exists_between hgap
    exact ⟨(P 0 - w)/2, by linarith, by
      rw [show P 0 - 2*((P 0-w)/2) = w by ring]
      exact (div_lt_iff₀' h₀).mp h₁⟩
  have hz : 0 ≤ P 0 - 2*ε := by
    by_contra! h'
    exact (not_lt_of_ge ha) (ep.trans_le (mul_nonpos_of_nonneg_of_nonpos (by linarith) h'.le))
  obtain ⟨m,hm,hmin⟩ := u.min_width
  have hδ : ∀ᶠ δ in 𝓝[>] (0:ℝ), Control S u d P η γ ε δ m := by
    have a : ∀ᶠ δ in 𝓝 (0:ℝ), 4*δ < m := by
      filter_upwards [gt_mem_nhds (show 0 < m/4 by positivity)] with δ h
      linarith
    have b : ∀ᶠ δ in 𝓝 (0:ℝ), 2*δ < η*(m-2*δ) := by
      filter_upwards [gt_mem_nhds (show 0 < η*m/4 by positivity)] with δ h
      rcases le_or_gt δ 0 with h₁|h₁
      · exact (by linarith : 2*δ ≤ 0).trans_lt (mul_pos hη (by linarith))
      · nlinarith
    have g : ∀ᶠ δ in 𝓝 (0:ℝ), 2*δ < η*γ ∧ 8*δ < γ := by
      filter_upwards [gt_mem_nhds (half_pos (mul_pos hη hγ)),
        gt_mem_nhds (div_pos hγ (show (0:ℝ)<8 by norm_num))] with δ ha hb
      exact ⟨by linarith,by linarith⟩
    filter_upwards [self_mem_nhdsWithin, (a.and (b.and g)).filter_mono nhdsWithin_le_nhds,
      stable h u hε hd hp hper] with δ hdδ H hstable
    exact ⟨hη,hf,hn,hper,hb,hu,hmin,hdδ,H.1,H.2.1,H.2.2.1,H.2.2.2,hstable⟩
  obtain ⟨δ,c⟩ := hδ.exists
  obtain ⟨l,r,t,hl,hr,hm⟩ := h u δ c.pos
  have lo : η*γ ≤ r-l := by nlinarith
  have pay := c.pay (trace_of_match hl hr hm) hg hz lo
  have left : trim γ l = 2*γ := by
    unfold trim
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  have right : trim γ r = 1-2*γ := min_eq_left
    (le_trans (by linarith : 1-2*γ ≤ r) (le_max_right _ _))
  rw [left,right] at pay
  linarith only [ep,pay,account_left u d hl,account_right u d hr]

#print axioms transfer

end Window

end OracleCount.Patterns
