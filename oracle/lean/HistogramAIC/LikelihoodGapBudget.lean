module
public import HistogramAIC.LikelihoodGapPath
import Mathlib.Tactic

/-! Choose the rank scale and the spacing threshold together.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate.Pair

variable {a D x : ℝ} {n m : ℕ}

def ranks (n : ℕ) (a : ℝ) := ⌈(a*scale n)^2*center n⌉₊

structure Tune (n m : ℕ) (a D x : ℝ) : Prop where
  pos : 0 < a
  small : a ≤ 1/2
  large : 1000 ≤ a*D
  price : 1000 ≤ x
  size : (n:ℝ) = D^3*x
  level : 0 ≤ scanLevel n ∧ scanLevel n ≤ 100*x
  lower : (a*D)^2*x ≤ m
  upper : (m:ℝ) ≤ 2*(a*D)^2*x
  loss : log x + 3 ≤ a^3*x

theorem Tune.scale_pos (g : Tune n m a D x) : 0 < D :=
  pos_of_mul_pos_right (by linarith [g.large] : 0 < a*D) g.pos.le

theorem Tune.cost (g : Tune n m a D x) : longCost n m ≤ 1100*a*D*x := by
  have ha := g.pos
  have hd := g.scale_pos
  have hx : 0 < x := by linarith [g.price]
  have hn : 0 < (n:ℝ) := by rw [g.size]; positivity
  have hj := g.level.1
  have herr : err (4*m) (scanLevel n) ≤ 61*a*D*x := by
    have hs : √(scanLevel n)*√(↑(4*m:ℕ):ℝ) ≤ 30*a*D*x := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt hj,sq_sqrt (by positivity)]
      push_cast
      calc
        _ ≤ 100*x*(4*(2*(a*D)^2*x)) := by gcongr; exact g.level.2; exact g.upper
        _ ≤ _ := by nlinarith [sq_nonneg (a*D*x)]
    unfold err
    linarith [g.level.2,mul_le_mul_of_nonneg_right g.large hx.le,g.price]
  have hw : 20*(m:ℝ)/n ≤ 40*a^2/D := by
    rw [div_le_div_iff₀ hn hd,g.size]
    linarith [mul_le_mul_of_nonneg_right g.upper hd.le]
  have hp : a^4 ≤ a := pow_le_of_le_one ha.le (by linarith [g.small]) (by decide)
  have hb : (n:ℝ)*(20*(m:ℝ)/n)^2/2 ≤ 800*a*D*x := by
    calc
      _ ≤ (n:ℝ)*(40*a^2/D)^2/2 := by gcongr
      _ = 800*a^4*D*x := by rw [g.size]; field_simp; ring
      _ ≤ _ := by gcongr
  unfold longCost
  linarith [show 0 < a*D*x by positivity]

theorem tuned (ha : 0 < a) (hu : a ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, Tune n (ranks n a) a (scale n) (center n) := by
  have hx : Tendsto center atTop atTop := by
    have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    unfold center
    simpa [div_mul_eq_mul_div,mul_assoc] using
      (hl.const_mul_atTop (by norm_num : (0:ℝ) < 2/3))
  have hp : 0 < a^3/2 := by positivity
  filter_upwards [(scale_top.const_mul_atTop ha).eventually_ge_atTop 1000,
    hx.eventually_ge_atTop 1000,hx.eventually_ge_atTop (3/(a^3/2)),
    hx.eventually (isLittleO_log_id_atTop.bound hp),eventually_gt_atTop 1] with n hd h hl hb hn
  have hD : 0 < scale n := pos_of_mul_pos_right (by linarith : 0 < a*scale n) ha.le
  have h1 : 1 ≤ (a*scale n)^2*center n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  refine ⟨ha,hu,hd,h,?_,⟨(scanLevel_pos (by omega)).le,?_⟩,Nat.le_ceil _,?_,?_⟩
  · have hc := cell_cube hn 1
    rw [cell,one_pow,one_mul,div_pow,one_pow,← mul_div_assoc,mul_one,
      div_eq_iff (by positivity)] at hc
    exact hc.trans (mul_comm _ _)
  · unfold scanLevel
    rw [log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    unfold center at *
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 507)]
  · unfold ranks
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ (a*scale n)^2*center n)]
  · rw [div_le_iff₀ hp] at hl
    rw [id_eq,norm_of_nonneg (by linarith : 0 ≤ center n)] at hb
    linarith [(le_abs_self (log (center n))).trans hb]

theorem Tune.range (g : Tune n m a D x) :
    3 + 6*scanLevel n < m ∧ a^2*n ≤ m*D ∧ (m:ℝ)*D ≤ n ∧ m ≤ n := by
  have hd := g.scale_pos
  have hx : 0 < x := by linarith [g.price]
  have hD : 1 ≤ D := by nlinarith [g.large,g.small]
  have u : (m:ℝ)*D ≤ n := by
    rw [g.size]
    have ha := g.pos
    have h2 : 2*a^2 ≤ 1 := by nlinarith [g.small]
    linarith [mul_le_mul_of_nonneg_right g.upper hd.le,
      mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ D^3*x)]
  refine ⟨?_,?_,u,?_⟩
  · have hh : 1000 ≤ (a*D)^2 := by nlinarith [g.large]
    linarith [g.level.2,g.price,g.lower,mul_le_mul_of_nonneg_right hh hx.le]
  · rw [g.size]
    linarith [mul_le_mul_of_nonneg_right g.lower hd.le]
  · exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) m) hD).trans u

theorem Tune.path {X : Sample n} {W : ℝ} (g : Tune n m a (scale n) (center n))
    (hW : 1 ≤ W) (ready : Ready X W) (hw : Windows X m ((1-a^3)*center n))
    (ht : 2 ≤ (1-a^3)*center n) :
    ∃ (k : ℕ) (v : ℝ), Seg X (cap X (trialCap n (cell n W))) (gain X) 0 1 k v ∧
      (k:ℝ) ≤ (2/a^2)*scale n ∧
      -(1200*a)*(scale n*center n) ≤ v-center n/2*k := by
  have ha := g.pos
  have hd := g.scale_pos
  have hx : 0 < center n := by linarith [g.price]
  have hn : 0 < n := by linarith [ready.1.sample]
  obtain ⟨hm,hlo,hhi,hmn⟩ := g.range
  have hc : 4*m ≤ trialCap n (cell n W) := by
    have hb : (m:ℝ) ≤ n*cell n W := by
      rw [cell,← mul_div_assoc,le_div_iff₀ hd]
      exact hhi.trans (le_mul_of_one_le_right (by positivity) hW)
    exact_mod_cast (show 4*(m:ℝ) ≤ trialCap n (cell n W) by linarith [ready.1.cap_bounds.1])
  obtain ⟨q,v,p,hq,hv⟩ := ready.2.gap_path hn hm hmn hw ht hc
  have hq' : ((q:ℝ)+1)*m ≤ n := by exact_mod_cast hq
  have hb : ((q:ℝ)+1)*a^2 ≤ scale n := by
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by positivity)
    linarith [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (q:ℝ)+1),
      mul_le_mul_of_nonneg_right hq' hd.le]
  refine ⟨_,_,p,?_,?_⟩
  · push_cast
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [sq_nonneg a]
  have hl : log ((1-a^3)*center n) ≤ log (center n) :=
    log_le_log (by linarith) (by nlinarith [show 0 < a^3*center n by positivity])
  have he : center n - 2*a^3*center n ≤ (1-a^3)*center n-log ((1-a^3)*center n)-3 :=
    by linarith [g.loss]
  push_cast
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ a*center n),g.cost,
    mul_le_mul_of_nonneg_right g.large hx.le,show 0 < a^3*center n by positivity]

/-- The common bracket on the actual sample, with no trial hypothesis. -/
theorem bracket_event {c M W γ : ℝ} (hc : 0 < c) (hcM : c ≤ M)
    (hW : 1 ≤ W) (hw : 4 ≤ W*c) (ha : 0 < a) (hu : a ≤ 1/2)
    (haM : 1200*a ≤ 1/(6144*M^2))
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hγa : 4*γ*(2/a^2) ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ C/(log n)^4 ∧
      ∀ X ∉ F, Ready X W ∧
        let j := joins n
        let d := cell n W
        let K := trialCap n d
        let N := blockCap n j
        let ρ := 1/(2*M*scale n)
        let p := bottom n ρ γ
        let P := topPrice n K p
        let B := winnerCap n K N j d p
        ∀ T : ℝ, c*scale n ≤ T → T ≤ M*scale n →
          (menu X (2*K) (Segment.start (m:=j)) stop).Bracket (priceGrid n p P) T B (spacing n) := by
  obtain ⟨C,hC,hs⟩ := scheduled_event hW
  have hδ : a^3 < 1 := (pow_le_of_le_one ha.le (by linarith) (by decide : 3 ≠ 0)).trans_lt
    (by linarith)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hs,tuned ha hu,windows_event (pow_pos ha 2) (pow_pos ha 3) hδ,
    reference_bracket hc hcM hW hw (by positivity) hγ hγ' hγa,eventually_gt_atTop 1]
    with n hs g he hb hn
  obtain ⟨F,hF,hp,hr⟩ := hs
  let S := {X : Sample n | ¬ Windows X (ranks n a) ((1-a^3)*center n)}
  refine ⟨F ∪ toMeasurable (iid n) S,hF.union (measurableSet_toMeasurable _ _),?_,?_⟩
  · have hl := log_pos (by exact_mod_cast hn : (1:ℝ) < n)
    have hu' : 1/(n:ℝ)^4 ≤ 1/(log n)^4 := by
      gcongr
      linarith [log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ))]
    rw [add_div]
    refine (measureReal_union_le _ _).trans (add_le_add hp ?_)
    rw [Measure.real_def,measure_toMeasurable]
    exact (he.2 _ g.range.2.1).trans hu'
  intro X hX
  have ready := hr X (fun hh => hX (.inl hh))
  have win : X ∉ S := fun hh => hX (.inr (subset_toMeasurable _ _ hh))
  obtain ⟨k,v,p,hk,hv⟩ := g.path hW ready (not_not.mp win) he.1
  refine ⟨ready,hb X ready p hk (le_trans ?_ hv)⟩
  have hp' : 0 ≤ scale n*center n := mul_nonneg g.scale_pos.le (by linarith [g.price])
  rw [neg_div,neg_mul,neg_le_neg_iff,div_eq_inv_mul]
  rw [one_div] at haM
  exact mul_le_mul_of_nonneg_right haM hp'

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate.Pair
