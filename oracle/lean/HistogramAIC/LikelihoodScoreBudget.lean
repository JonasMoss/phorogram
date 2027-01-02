module
public import HistogramAIC.LikelihoodScorePair
import Mathlib.Tactic

/-! Simultaneous clipping bounds for both scheduled likelihood motions.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace ScorePair
open LocalData MeasureTheory

variable {n E : ℕ} {V W M γ : ℝ}

def floorPrice (n : ℕ) (M γ : ℝ) := Pair.bottom n (1/(2*M*scale n)) γ
def unitCost (n : ℕ) (W : ℝ) := Pair.cost n (pathCap n W)
def upperPrice (n : ℕ) (W M γ : ℝ) :=
  Pair.topPrice n (Pair.trialCap n (Pair.cell n W)) (floorPrice n M γ)
def countBudget (n : ℕ) (W M γ : ℝ) :=
  Pair.winnerCap n (Pair.trialCap n (Pair.cell n W)) (Pair.blockCap n (Pair.joins n))
    (Pair.joins n) (Pair.cell n W) (floorPrice n M γ)
def height (n : ℕ) (W M γ : ℝ) :=
  |countBudget n W M γ| * |unitCost n W + upperPrice n W M γ|

def config (h : Scale n E) (D C P : ℕ) (ne : (MergePrice.mesh n V W M γ).Nonempty) :
    Config n where
  E := E
  h := h
  D := D
  C := C
  P := P
  mesh := MergePrice.mesh n V W M γ
  nonempty := ne
  duration := Broad.duration n
  pos := h.base.time
  cap := height n W M γ
  nonneg := by unfold height; positivity

theorem costs (hs : Sizes n) (W : ℝ) (hγ : 0 < γ) (M : ℝ) (hm : 0 < M) :
    0 ≤ unitCost n W ∧ 0 ≤ floorPrice n M γ ∧ floorPrice n M γ ≤ upperPrice n W M γ := by
  have hn := hs.pos
  have hj : 0 ≤ scanLevel n := by linarith [hs.level.1]
  have hc : 0 ≤ unitCost n W := by
    unfold unitCost Pair.cost rewardBound spanBound Rate.err
    positivity
  have hp : 0 ≤ floorPrice n M γ := by
    have := log_pos hs.sample
    have hsc : 0 < scale n := by unfold scale root factor; positivity
    unfold floorPrice Pair.bottom Pair.price Pair.slope
    positivity
  exact ⟨hc,hp,show floorPrice n M γ ≤ 3*unitCost n W + 2*floorPrice n M γ by linarith⟩

theorem nonempty (hV : 1 ≤ V) (hv : 1 ≤ V*M) (hm : 0 < M) (hγ : 0 < γ) (hu : γ ≤ 1)
    (W : ℝ) : ∀ᶠ n : ℕ in atTop, (MergePrice.mesh n V W M γ).Nonempty := by
  filter_upwards [sizes,Pair.price_small zero_lt_one] with n hs hp
  have hP := (costs hs W hγ M hm).2.2
  refine ⟨floorPrice n M γ,Finset.mem_filter.mpr ⟨?_,MergePrice.low hV hv hu hs hp⟩⟩
  exact Finset.mem_image.mpr ⟨0,by simp,by simp only [Nat.cast_zero,zero_mul,add_zero]; exact min_eq_right hP⟩

theorem broad_margin (b : ℝ) (hm : 0 < M) (hg : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, duration n * (b*log n) ≤ floorPrice n M γ - Pair.price n := by
  have lim := (Growth.time.mul ((Growth.logPower 1).scale b)).vanish (by norm_num)
  filter_upwards [lim.eventually (ge_mem_nhds zero_lt_one), Growth.pos,
    eventually_gt_atTop 1,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (1152*M^3/γ)] with n h hn hn' hl
  apply le_trans (b:=(1:ℝ)) (by simpa using h)
  have hsc : 0 < scale n := by unfold scale root factor; have := hn.2; positivity
  change 1152*M^3/γ ≤ log n at hl
  rw [floorPrice,Pair.bottom,add_sub_cancel_left,Pair.slope_eq hn' hm,Pair.center]
  rw [div_le_iff₀ hg] at hl
  field_simp
  linarith


variable [NeZero n]

structure Safe (A : Config n) (W M γ : ℝ) (X : Sample n) : Prop where
  base : ∀ {u δ : ℝ}, (menu X (pathCap n W) (start (m:=Pair.joins n)) stop).Bracket
      A.mesh u (countBudget n W M γ) δ → ∀ q ∈ A.mesh,
      ((scores A).blocks (pathCap n W)).base X q =
        (menu X (pathCap n W) (start (m:=Pair.joins n)) stop).W q
  moved : ∀ {k : ℕ} {s : ℝ} {edges : List Slack.Edge} (i : Activation.Block n),
    Chain X (pathCap n W) (start i) (stop i) k s edges →
    ∀ q ∈ A.mesh, ∀ t ∈ Icc (-A.duration) A.duration, ∀ d,
      sumOn edges (reward X ((scores A).localMap X d i)) t - q*k ≤ A.cap

theorem Safe.motion {A : Config n} {X : Sample n} {u : ℕ} {e : ℝ}
    {counts : Activation.Block n → ℕ} {values : Activation.Block n → ℝ}
    {cuts : Activation.Block n → List Slack.Edge}
    (ok : Safe A W M γ X)
    (paths : ∀ i, Chain X (pathCap n W) (start i) (stop i) (counts i) (values i) (cuts i))
    (he : ∀ t ∈ Icc (-A.duration) A.duration,
      |Combined A.h A.D A.C A.P X cuts t t - gap u X| ≤ e) :
    Motion ((scores A).blocks (pathCap n W)) X u e (∑ a, values a) (↑(∑ a, counts a : ℕ)) :=
  test A X paths (fun t ht d i => ok.moved i (paths i) _
    (((scores A).blocks (pathCap n W)).mem u) t ht d) he

omit [NeZero n] in
theorem event (hV : 1 ≤ V) (hv : 1 ≤ V*M) (hw : 1 ≤ W) (hm : 0 < M)
    (hg : 0 < γ) (hu : γ ≤ 1) (D C P : ℕ) (hE : 2 ≤ E) :
    ∀ᶠ n : ℕ in atTop, ∃ h : Scale n E, ∃ ne : (MergePrice.mesh n V W M γ).Nonempty,
    ∀ [NeZero n], ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 2/(n:ℝ)^4 ∧
      ∀ X ∉ F, Pair.Ready X W → Safe (config h D C P ne) W M γ X := by
  obtain ⟨b,_,bs⟩ := Broad.speed_event hw
  filter_upwards [scales hE,nonempty hV hv hm hg hu W,bs,broad_margin b hm hg,
    budgets D P E,margin (show 1 ≤ D+4 by omega) hm hg (show (0:ℝ) < 3/50 by norm_num)]
    with n h ne speed mb bud ms
  refine ⟨h,ne,?_⟩
  intro inst
  obtain ⟨_,speed⟩ := speed
  obtain ⟨F,hF,pF,sp⟩ := speed
  refine ⟨F,hF,pF,?_⟩
  intro X hx ready
  obtain ⟨_,scan,_,wide⟩ := sp X hx
  have fast := h.controlled scan (bud h (price n C)) le_rfl
  have hn := h.base.pos
  have hl := log_pos h.base.sample
  have hsc : 0 < scale n := by unfold scale root factor; positivity
  have tests := ready.1.tests ready.2 le_rfl (show 0 < 1/(2*M*scale n) by positivity) hg hu
  obtain ⟨hc,hp,hP⟩ := costs h.base W hg M hm
  have bounds (q) (hq : q ∈ MergePrice.mesh n V W M γ) :
      floorPrice n M γ ≤ q ∧ q ≤ upperPrice n W M γ :=
    prices_bounds hP (show 0 < Pair.spacing n by unfold Pair.spacing; positivity)
      (Finset.mem_filter.mp hq).1
  have cap : (floorPrice n M γ-Pair.price n)*countBudget n W M γ ≤ height n W M γ := by
    have h0 : 0 ≤ Pair.price n := by unfold Pair.price; positivity
    have h1 : Pair.price n < floorPrice n M γ := tests.cheap
    unfold height
    rw [mul_comm]
    exact mul_le_mul (le_abs_self _) ((show floorPrice n M γ-Pair.price n ≤
      unitCost n W + upperPrice n W M γ by linarith).trans (le_abs_self _))
      (sub_nonneg.mpr h1.le) (abs_nonneg _)
  constructor
  · intro u δ br q hq
    apply Moves.base
    intro i
    obtain ⟨lo,hi⟩ := bounds q hq
    have bd := bracket_bound hc tests.bd br hq i
    rw [abs_of_nonneg (hp.trans lo)] at bd
    exact bd.trans (mul_le_mul (le_abs_self _) ((add_le_add_right hi _).trans (le_abs_self _))
      (add_nonneg hc (hp.trans lo)) (abs_nonneg _))
  · intro k s edges i path q hq t ht d
    have lo := (bounds q hq).1
    fin_cases d
    · exact clip _ X 0 i (block_test tests i) (wide i).2 path ht mb lo cap
    · exact clip _ X 1 i (block_test tests i) ((fast i).1 _) path ht ms lo cap


open Growth

theorem slack (ε : ℝ) :
    ∀ᶠ n : ℕ in atTop, duration n * (ε*root n) ≤ scale n / log n := by
  have hr : Bound root (1/3) 0 := by unfold root; simpa [mon] using monoBound (1/3) 0
  have hl : Bound (fun n => log n) 0 1 := by simpa [mon] using monoBound 0 1
  have lim := (((Growth.time.mul (hr.scale ε)).mul hl).mul invScale).vanish (by norm_num)
  filter_upwards [lim.eventually (ge_mem_nhds zero_lt_one), Growth.pos] with n h hn
  obtain ⟨hn₁,hn₂⟩ := hn
  have hs : 0 < scale n := by unfold scale root factor; positivity
  rw [le_div_iff₀ hn₂]
  simpa only [← div_eq_mul_inv,div_le_iff₀ hs,one_mul] using h

def overhead (n : ℕ) (W M γ : ℝ) :=
  let j := Pair.joins n
  let B := countBudget n W M γ
  let c := Blocks.cost n W
  3*(j:ℝ)*c + 3*c*(B+j) + 9*j*c + upperPrice n W M γ*j +
    Pair.spacing n*((↑(j+1:ℕ))*B)

omit [NeZero n] in
theorem local_event {a c ε : ℝ} {D C P : ℕ}
    (hc : 0 < c) (hcM : c ≤ M) (hV : 1 ≤ V) (hv : 4 ≤ V*c) (hW : 20000*V ≤ W)
    (ha : 0 < a) (hu : a ≤ 1/2) (haM : 1200*a ≤ 1/(6144*M^2))
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hγa : 4*γ*(2/a^2) ≤ M)
    (hC : 221200 ≤ C) (hD : C + 29 ≤ D) (hE : C + 5*D + 21 ≤ E)
    (hP : C + 2*E + 8*D + 25 ≤ P) (he : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n : ℕ in atTop, ∃ h : Scale n E,
      ∃ ne : (MergePrice.mesh n V W M γ).Nonempty, ∀ [NeZero n],
      ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ R/(log n)^4 ∧
      ∀ X ∉ F, ∀ k : ℕ, c*scale n ≤ (↑(k+1:ℕ):ℝ) → (↑(k+1:ℕ):ℝ) ≤ M*scale n →
        overhead n W M γ ≤ duration n * (ε*root n) →
        upperPrice n W M γ * Pair.joins n ≤ duration n * (ε*root n) →
        ((scores (config h D C P ne)).blocks (pathCap n W)).Local X k (ε*root n) := by
  have hm := hc.trans_le hcM
  have hv' : 1 ≤ V*M := by linarith [mul_le_mul_of_nonneg_left hcM (show 0 ≤ V by linarith)]
  obtain ⟨R,hR,blocks⟩ := Blocks.event hc hcM hV hv hW ha hu haM hγ hγ' hγa
  refine ⟨R+693770+2,by positivity,?_⟩
  filter_upwards [blocks,event hV hv' (by linarith : 1 ≤ W) hm hγ hγ' D C P
    (show 2 ≤ E by omega),LocalData.fitted hV hW hm hγ hC hD hE hP he,slack ε]
    with n bl ev fit small
  obtain ⟨F,hF,pF,b⟩ := bl
  obtain ⟨h,ne,ev⟩ := ev
  obtain ⟨_,fit⟩ := fit
  refine ⟨h,ne,?_⟩
  intro inst
  obtain ⟨G,hG,pG,f⟩ := fit
  obtain ⟨I,hI,pI,g⟩ := ev
  refine ⟨F ∪ G ∪ I,(hF.union hG).union hI,?_,?_⟩
  · have hn := h.base.pos
    have hl := log_pos h.base.sample
    have hu' : 2/(n:ℝ)^4 ≤ 2/(log n)^4 := by
      gcongr
      linarith [log_le_sub_one_of_pos hn]
    apply (measureReal_union_le _ _).trans
    exact (add_le_add ((measureReal_union_le _ _).trans (add_le_add pF pG))
      (pI.trans hu')).trans_eq (by ring)
  intro X hx k lo hi budget price
  obtain ⟨ready,_,good⟩ := b X (fun e => hx (.inl (.inl e)))
  obtain ⟨ok,br⟩ := good k lo hi
  have safe := g X (fun e => hx (.inr e)) ready
  let Z := (scores (config h D C P ne)).blocks (pathCap n W)
  have base : ∀ q ∈ Z.mesh, Z.base X q =
      (menu X (pathCap n W) (start (m:=Pair.joins n)) stop).W q ∧
      0 ≤ q ∧ q ≤ upperPrice n W M γ := by
    intro q hq
    have hn := h.base.pos
    obtain ⟨_,hp,hP'⟩ := costs h.base W hγ M hm
    have mem : q ∈ MergePrice.mesh n V W M γ := hq
    have hq' := prices_bounds hP' (show 0 < Pair.spacing n by unfold Pair.spacing; positivity)
      (Finset.mem_filter.mp mem).1
    exact ⟨safe.base br q hq,hp.trans hq'.1,hq'.2⟩
  obtain ⟨q,t,path,count,damage,_,gap,near,conclude⟩ :=
    Retain.priced_damage (D:=Z) (e:=ε*root n) ok ready br base budget price
  apply conclude
  apply safe.motion path
  intro u ht
  exact f X (fun e => hx (.inl (.inr e))) ready k q t _ ok.valid hi path count damage gap
    near small u ht u ht

end ScorePair
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
