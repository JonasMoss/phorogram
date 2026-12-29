module
public import HistogramAIC.LikelihoodScoreSecants
import Mathlib.Tactic

/-! Local block tests without the aggregate bias scan.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace ScorePair

open Growth MeasureTheory

variable {V W M γ ε : ℝ}

variable {n : ℕ} [NeZero n] {X : Sample n}

def coarseBudget (n : ℕ) (W : ℝ) := Pair.coarseCount (Pair.joins n) (Pair.cell n W)

def Test (X : Sample n) (W M γ : ℝ) (i : Activation.Block n) :=
  BlockTest X (Pair.trialCap n (Pair.cell n W)) (start i) (stop i) (unitCost n W)
    (coarseBudget n W) (floorPrice n M γ) (countBudget n W M γ) (Pair.price n)

omit [NeZero n] in
theorem Test.decoded {i : Activation.Block n} (g : Test X W M γ i) :
    Test (LocalData.sample i X) W M γ i := by
  have h := decode_match i X
  obtain ⟨k,s,p,lo,hi⟩ := g.trial
  refine ⟨g.lo,g.hi,g.charge,g.cheap,⟨k,s,h.symm.path le_rfl le_rfl p,lo,hi⟩,?_,g.low,g.nonneg⟩
  intro k s a path
  exact g.reserve (transfer _ h le_rfl le_rfl path (fun _ _ => 0) (fun _ _ => 0) 0).1

theorem coarse_cap {d : ℝ} (g : Pair.Geometry n (Pair.joins n) d)
    (w : Window X 0 1 (scanLevel n)) {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1)
    (hxy : y-x ≤ 2*d) : cap X (2*Pair.trialCap n d) x y := by
  let u := max 0 (y-2*d)
  have hu0 : 0 ≤ u := le_max_left _ _
  have hux : u ≤ x := max_le hx (by linarith)
  have huy : y ≤ u+2*d := by linarith [show y-2*d ≤ u from le_max_right _ _]
  have hu1 : u+2*d ≤ 1 := by
    unfold u
    rcases max_choice (0:ℝ) (y-2*d) with he|he <;> rw [he] <;> linarith [g.small]
  have hle : binCount X x y ≤ binCount X u (u+2*d) := by
    unfold binCount
    apply Finset.sum_le_sum
    intro i _
    simp only [mem_Ioc]
    split_ifs <;> first | decide | grind
  apply hle.trans
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have he := w.upper hu0 hu1 ((div_le_iff₀ hn).mpr (by linarith [g.many]))
  exact_mod_cast (show (binCount X u (u+2*d):ℝ) ≤ 2*(Pair.trialCap n d:ℝ) by
    linarith [g.cap_bounds.1,g.dense,g.many])

theorem tested (hs : Sizes n) (h : BasicScan X W) (hm : 0 < M) (hg : 0 < γ)
    (i : Activation.Block n)
    (pack : ∀ t, Pack X (pathCap n W) (allowed X (start i) (stop i)) (Pair.price n) 0
      (start i) (stop i) t → t ≤ Pair.localCost n (pathCap n W)
        (Pair.blockCap n (Pair.joins n)) (stop i-start i)) : Test X W M γ i := by
  have hn := hs.pos
  have g := h.geometry
  have w := Blocks.basic_window hs h
  have hl := (equal_blocks _).1.lo i
  have hr := (equal_blocks _).1.hi i
  have bd : ∀ {x y}, Bin X x y → cap X (pathCap n W) x y → |gain X x y| ≤ unitCost n W :=
    fun e c => Scan.reward (h.scan _) h.regular w.level e c
  obtain ⟨hc,hp,_⟩ := costs hs W hg M hm
  have cheap : Pair.price n < floorPrice n M γ := by
    have := log_pos hs.sample
    have hsc : 0 < scale n := by unfold scale root factor; positivity
    unfold floorPrice Pair.bottom Pair.slope
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨u,z,f,hu⟩ := coarse g.pos ((div_le_iff₀ hn).mpr (by linarith [g.many]))
    (fun x hx hy => (Bisect.filled w hs.level.1 hx hy (by linarith [g.dense])).occ)
    (fun hx hy => coarse_cap g w (hl.trans hx) (hy.trans hr)) hl hr
    (by rw [Pair.block_width]; linarith [g.wide,g.pos])
  rw [Pair.block_width] at hu
  refine ⟨hl,hr,mul_nonneg (add_nonneg hc hp) ((Nat.cast_nonneg _).trans hu),cheap,
    ⟨u,z,f,hu,(abs_le.mp (f.upper bd)).1⟩,?_,hp,hc⟩
  intro k s a path
  obtain ⟨v,p,hv⟩ := path.seg.paired (a:=Pair.price n) (b:=0)
    (ok:=allowed X (start i) (stop i)) (.inl rfl) (.inr (.inl rfl))
    (fun c => .inr (.inr c)) (add_nonneg hc (abs_nonneg _))
    (fun _ _ e c => by linarith [(abs_le.mp (bd e c)).2,neg_le_abs (Pair.price n)])
  have hv' := pack v p
  rw [Pair.block_width] at hv'
  unfold countBudget Pair.winnerCap
  rw [mul_div_cancel₀ _ (sub_pos.mpr cheap).ne']
  unfold coarseBudget unitCost pathCap at *
  linarith


omit [NeZero n] in
theorem test_event (hw : 1 ≤ W) (hm : 0 < M) (hg : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 2/(n:ℝ)^4 ∧
      ∀ X ∉ F, ∀ i : Activation.Block n, Test (LocalData.sample i X) W M γ i ∧
        Window (LocalData.sample i X) (start i) (stop i) (scanLevel n) := by
  filter_upwards [sizes,Pair.geometry hw] with n hs geom
  intro inst
  let N := Pair.blockCap n (Pair.joins n)
  have hn := NeZero.pos n
  obtain ⟨A,hA,pA,gA⟩ := reward_event n hn
  obtain ⟨B,hB,pB,gB⟩ := Rate.local_event (Pair.step_pos n) (Pair.step_le n)
    (Pair.mesh_size hn) (Pair.level n) (Pair.allowance n N) N
  refine ⟨A ∪ B,hA.union hB,?_,?_⟩
  · exact (measureReal_union_le _ _).trans
      ((add_le_add pA (pB.trans (Pair.pair_tail hn N))).trans_eq (by ring))
  intro X hx i
  obtain ⟨reg,good⟩ := gA X (fun e => hx (.inl e))
  have h : BasicScan X W := ⟨geom,reg,fun k => (good k).1⟩
  have hj := scanLevel_pos hn
  have wide : 1/(n:ℝ) ≤ stop i-start i := by rw [Pair.block_width]; exact hs.wide
  refine ⟨Test.decoded (tested hs h hm hg i ?_),decode_window (h.scan n) hj.le wide⟩
  intro t path
  have hl := (equal_blocks _).1.lo i
  have hr := (equal_blocks _).1.hi i
  have num : binCount X (start i) (stop i) ≤ N := by
    have he := (Blocks.basic_window hs h).upper hl hr wide
    rw [Pair.block_width] at he
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_trans _ (Nat.le_ceil (4*n*Pair.width (Pair.joins n)))
    linarith [geom.dense,mul_le_mul_of_nonneg_left geom.wide hs.pos.le]
  obtain ⟨_,bd,pref⟩ := good (pathCap n W)
  have hc := (costs hs W hg M hm).1
  have hd : 0 ≤ Rate.err (pathCap n W) (scanLevel n) := by unfold Rate.err; positivity
  refine gB X (fun e => hx (.inr e)) hl hr num hc hd le_rfl ?_ ?_ path
  · exact fun _ _ e c => (abs_le.mp (bd e c)).2
  exact fun hu hv e c => pref (hl.trans hu) (hv.trans hr) e c

theorem coarse_rate (W : ℝ) :
    Bound (fun n => coarseBudget n W) (2/25) 0 := by
  have hi : Bound (fun n => (Pair.cell n W)⁻¹) (1/3) (-(1/3)) := by
    apply (scale_bound.scale W⁻¹).rewrite
    filter_upwards with n
    simp [Pair.cell,div_eq_mul_inv,mul_comm]
  exact ((block_upper.div hi).fit (by norm_num)).add ((Growth.const 1).fit (by norm_num))

theorem step_rate {u : ℕ → ℝ} {q : ℝ} (hu : Bound u 0 q)
    (hw : 1 ≤ W) (hm : 0 < M) (γ : ℝ) :
    ∀ᶠ n : ℕ in atTop, duration n*(u n * max (countBudget n W M γ) (coarseBudget n W)) ≤
      incrementLimit n := by
  have hi : Bound (fun n => (incrementLimit n)⁻¹) (-(3/100)) 0 := by
    apply (monoBound (-(3/100)) 0).rewrite
    filter_upwards [Growth.pos] with n hn
    simp [mon,incrementLimit,rpow_neg hn.1.le]
  have hb := count_rate hw hm γ
  have hc := coarse_rate W
  have hmax : Bound (fun n => max (countBudget n W M γ) (coarseBudget n W)) (2/25) 0 := by
    have ha : Bound (fun n => |countBudget n W M γ|) (2/25) 0 := Asymptotics.IsBigO.abs_left hb
    have hd : Bound (fun n => |coarseBudget n W|) (2/25) 0 := Asymptotics.IsBigO.abs_left hc
    apply (ha.add hd).smaller
    filter_upwards [Pair.geometry hw] with n g
    have hp := g.pos
    refine ⟨le_max_of_le_right ?_,max_le ?_ ?_⟩
    · unfold coarseBudget Pair.coarseCount Pair.width
      positivity
    · exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
    exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have lim := ((Growth.time.mul (hu.mul hmax)).div hi).vanish (by norm_num)
  filter_upwards [lim.eventually (ge_mem_nhds zero_lt_one),Growth.pos] with n h hn
  have := hn.1
  have hp : 0 < incrementLimit n := by unfold incrementLimit; positivity
  exact ((div_le_iff₀ hp).mp h).trans_eq (one_mul _)


def shortCharge (D n : ℕ) := charge (scanLevel n) (radius ((log n)^(D+4)))

theorem short_rate (D : ℕ) : Bound (shortCharge D) 0 ((D+4:ℕ)*4:ℕ) := by
  apply ((logPower ((D+4)*4)).scale 360).smaller
  filter_upwards [sizes] with n h
  have hl : 1 ≤ log n := by linarith [h.logLarge]
  have hp := le_self_pow₀ hl (show D+4 ≠ 0 by omega)
  have hq := radius_nonneg (hl.trans hp)
  have hj : 0 ≤ scanLevel n := by linarith [h.level.1]
  rw [pow_mul]
  exact ⟨by unfold shortCharge charge; positivity,
    charge_le (hl.trans hp) (h.level.2.trans (mul_le_mul_of_nonneg_left hp (by norm_num)))⟩

omit [NeZero n] in
theorem iid_jumps (hw : 1 ≤ W) (hm : 0 < M) (hg : 0 < γ) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ F : Set (Sample n),
    MeasurableSet F ∧ (iid n).real F ≤ 4/(n:ℝ)^4 ∧ ∀ X ∉ F,
    ∀ {E : ℕ} (C P : ℕ) (h : Scale n E) (ne : (MergePrice.mesh n V W M γ).Nonempty)
      (d : Fin 2) (i : Activation.Block n), ∀ p ∈ MergePrice.mesh n V W M γ,
      record i (draw n X) ∉ jumps (config h D C P ne) d i (pathCap n W) p := by
  obtain ⟨b,_,bs⟩ := Broad.speed_event hw
  have bl : Bound (fun n => b*log n) 0 1 :=
    (show Bound (fun n => log n) 0 1 by simpa [mon] using monoBound 0 1).scale b
  filter_upwards [test_event hw hm hg,bs,broad_margin b hm hg,step_rate bl hw hm γ,
    margin (show 1 ≤ D+4 by omega) hm hg (show (0:ℝ) < 3/50 by norm_num),
    step_rate (short_rate D) hw hm γ] with n test speedB mb costB ms costS
  intro inst
  obtain ⟨_,speedB⟩ := speedB
  obtain ⟨A,hA,pA,gA⟩ := test
  obtain ⟨B,hB,pB,gB⟩ := speedB
  refine ⟨A ∪ B,hA.union hB,?_,?_⟩
  · exact (measureReal_union_le _ _).trans ((add_le_add pA pB).trans_eq (by ring))
  intro X hx E C P h ne d i p hp jump
  obtain ⟨t,ht,large⟩ := jump
  let Z := scores (config h D C P ne)
  have ht' : t ∈ Icc (-Z.step) Z.step := by
    change t ∈ ({Z.step,-Z.step} : Finset ℝ) at ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> exact ⟨by linarith [Z.pos],by linarith [Z.pos]⟩
  obtain ⟨g,w⟩ := gA X (fun e => hx (.inl e)) i
  have broad := ((gB X (fun e => hx (.inr e))).2.2.2 i).2
  have fast := speed w (layout (E:=E) i) (cell (config h D C P ne)) (pathCap n W) h.base.time
    (by linarith [h.base.short])
  have hn := h.base.pos
  have low := (prices_bounds (costs h.base W hg M hm).2.2
    (show 0 < Pair.spacing n by unfold Pair.spacing; positivity) (Finset.mem_filter.mp hp).1).1
  apply large.not_ge
  fin_cases d
  · have eq := Z.increment (draw n X) 0 g broad ht'
      (selected_stable _ _ h.base.floor_pos i (draw n X) t) mb low
    rw [add_zero] at eq
    exact eq.trans costB
  · have eq := Z.increment (draw n X) 1 g fast ht'
      ((cell (config h D C P ne)).motion_stable _ _ _ _ _ (layout (E:=E) i) t) ms low
    rw [add_zero] at eq
    exact eq.trans costS


/-- Only a one-block probability comparison is needed, with slack in both powers. -/
def RecordTransfer : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ i : Activation.Block n, ∀ G : Set (ℝ → ℕ), MeasurableSet G →
    (iid n).real ((record i ∘ draw n) ⁻¹' G) ≤ 4/(n:ℝ)^4 →
    (law n).real (record i ⁻¹' G) ≤ failureLimit n

namespace Tuning
variable {c : ℝ} (T : Tuning c M)

theorem rare (hm : 0 < M) (ht : RecordTransfer) : T.Rare := by
  have hw : 1 ≤ T.W := by linarith [T.hW,T.hV]
  filter_upwards [ht,iid_jumps (V:=T.V) hw hm T.hγ T.D] with n htr ev
  intro inst h ne d i p hp
  obtain ⟨F,hF,pF,out⟩ := ev
  apply htr i _ (measurable_jumps _ _ _ _ _)
  refine (measureReal_mono ?_).trans pF
  intro X hx
  by_contra hX
  exact out X hX T.C T.P h ne d i p hp hx

theorem of_transfer (hc : 0 < c) (hcM : c ≤ M) (ht : RecordTransfer) (hs : T.Changes) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) :=
  T.consistency hc hcM (T.population (hc.trans_le hcM) hs (T.rare (hc.trans_le hcM) ht))

end Tuning
end ScorePair
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
