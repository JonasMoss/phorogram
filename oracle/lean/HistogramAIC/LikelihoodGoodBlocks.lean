module
public import HistogramAIC.LikelihoodFitWidth
import Mathlib.Tactic

/-! Simultaneous block comparison hypotheses on the scan event.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace Blocks

variable {n j : ℕ} [NeZero n] {X : Sample n} {V W : ℝ}

def reach (n : ℕ) := 16*scanLevel n/n

omit [NeZero n] in
theorem basic_window (hs : Sizes n) (r : BasicScan X W) : Window X 0 1 (scanLevel n) :=
  ⟨le_rfl,le_rfl,by rw [sub_zero]; exact div_le_self zero_le_one hs.sample.le,
    by linarith [hs.level.1],fun a b ha hb hw => r.scan n ha hb hw (Retain.full_cap X a b)⟩

theorem basic_density (hs : Sizes n) (r : BasicScan X W) :
    1/(n:ℝ) ≤ reach n/4 ∧ ∀ a : ℝ, 0 ≤ a → a+reach n/4 ≤ 1 →
      ∃ i, X i ∈ Ioc a (a+reach n/4) := by
  have hn := hs.pos
  have eq : (n:ℝ)*(reach n/4) = 4*scanLevel n := by unfold reach; field_simp; ring
  refine ⟨(div_le_iff₀ hn).mpr (by linarith [hs.level.1]),?_⟩
  intro a ha hb
  exact (Bisect.filled (basic_window hs r) hs.level.1 ha hb (by linarith)).occ

theorem basic_valid (hs : Sizes n) (r : BasicScan X W) (hj : (j:ℝ)*reach n < 1) :
    Valid (mle n j X) X := by
  have hx : ∀ i, X i ∈ Ioc (0:ℝ) 1 := fun i => Ioo_subset_Ioc_self (r.regular.inside i)
  obtain ⟨hw,hd⟩ := basic_density hs r
  have hn := hs.pos
  have hp : 0 < reach n := by linarith [show 0 < 1/(n:ℝ) by positivity]
  have e : Trade.Edge X 0 1 :=
    ⟨le_rfl,le_rfl,.inl rfl,.inl rfl, (basic_window hs r).wide,0,hx 0⟩
  obtain ⟨_,_,p,_⟩ := Trade.grow_to hp hj
    (fun e h => Trade.split_dense hp hw hd e h)
    (Trade.single (fun _ _ => 0) e) (by omega)
  obtain ⟨c,hc,_⟩ := Trade.realise hx p
  exact (exact_mle hc).1

omit [NeZero n] in
theorem global_scan (hs : Sizes n) (r : Pair.Ready X W) : Window X 0 1 (scanLevel n) :=
  basic_window hs (basic_of_ready r)

theorem density (hs : Sizes n) (r : Pair.Ready X W) :
    1/(n:ℝ) ≤ reach n/4 ∧ ∀ a : ℝ, 0 ≤ a → a+reach n/4 ≤ 1 →
      ∃ i, X i ∈ Ioc a (a+reach n/4) :=
  basic_density hs (basic_of_ready r)

theorem valid (hs : Sizes n) (r : Pair.Ready X W) (hj : (j:ℝ)*reach n < 1) :
    Valid (mle n j X) X :=
  basic_valid hs (basic_of_ready r) hj

theorem mass (hs : Sizes n) (r : Pair.Ready X W) (i : Fin (Pair.joins n+1)) :
    6*Pair.trialCap n (Pair.cell n W) < binCount X (start i) (stop i) := by
  have hn := hs.pos
  have g := r.1
  have hl := (equal_blocks _).1.lo i
  have hr := (equal_blocks _).1.hi i
  have hw : 128*Pair.cell n W ≤ stop i - start i := by rw [Pair.block_width]; exact g.wide
  have hd := mul_le_mul_of_nonneg_left hw hn.le
  have he := (abs_le.mp ((global_scan hs r).basic hl hr
    ((div_le_iff₀ hn).mpr (by linarith [g.many])))).1
  have ha : (stop i-start i)/2 ≤ cdf (stop i)-cdf (start i) := by
    unfold cdf
    nlinarith [(equal_blocks _).2 i]
  unfold Rate.mass at he
  apply Nat.cast_lt (α:=ℝ) |>.mp
  push_cast
  linarith [mul_le_mul_of_nonneg_left ha hn.le,g.cap_bounds.2,g.dense,g.many,
    sq_nonneg (√(scanLevel n)-√(binCount X (start i) (stop i):ℝ)),
    sq_sqrt (global_scan hs r).level,sq_sqrt (Nat.cast_nonneg (α:=ℝ) (binCount X (start i) (stop i)))]

def cost (n : ℕ) (W : ℝ) := Pair.cost n (4*Pair.trialCap n (Pair.cell n W))

theorem good {c : ℝ} (hV : 1 ≤ V) (hc : 4 ≤ V*c) (hW : 20000*V ≤ W)
    (hs : Sizes n) (g : Pair.Geometry n (Pair.joins n) (Pair.cell n V))
    (r : Pair.Ready X W) (hlarge : 2 ≤ c*scale n) (hlo : c*scale n ≤ (↑(j+1:ℕ):ℝ))
    (hj : (j:ℝ)*reach n < 1) :
    Good X (start (m:=Pair.joins n)) stop j (Pair.trialCap n (Pair.cell n W))
      (cost n W) (reach n) (Pair.cell n W) := by
  have hv := valid hs r hj
  have hn := hs.pos
  have hw := global_scan hs r
  have hu := hw.level
  have hC : 0 ≤ cost n W := by
    unfold cost Pair.cost rewardBound spanBound Rate.err
    positivity
  refine ⟨(equal_blocks _).1,(equal_blocks _).2,mass hs r,hv,
    Bisect.window_cap hV hc hW hs g r hv hlarge hlo,hC,?_,
    (density hs r).1,(density hs r).2,hj,r.1.pos,?_⟩
  · intro a b e h
    by_cases he : 0 ≤ a ∧ b ≤ 1
    · apply Scan.reward (r.2.scan _) r.2.regular hu e
      rcases h with h|h
      · exact h
      unfold cap
      apply Nat.cast_le (α:=ℝ) |>.mp
      push_cast
      linarith [hw.upper he.1 he.2 e.width,mul_le_mul_of_nonneg_left h hn.le,
        r.1.cap_bounds.1,r.1.dense,r.1.many]
    rw [gain,ite_eq_right he,abs_zero]
    exact hC
  · have hsc : 0 < scale n := by
      have h := g.sample
      unfold scale root factor
      have := log_pos hs.sample
      positivity
    rw [Pair.cell,div_div_eq_mul_div,div_le_iff₀ (by linarith : 0 < W)]
    push_cast at hlo
    have h₁ := mul_le_mul_of_nonneg_right hc hsc.le
    have h₂ := mul_le_mul_of_nonneg_left (show c*scale n ≤ 2*j by linarith) (by linarith : 0 ≤ V)
    linarith [mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg (α:=ℝ) j)]

theorem short (M : ℝ) : ∀ᶠ n : ℕ in atTop, M*scale n*reach n < 1 := by
  have he := ((Growth.scale_bound.scale M).mul
    ((Growth.level.scale 16).div Growth.invSample)).vanish (by norm_num)
  exact he.eventually (gt_mem_nhds zero_lt_one)

open MeasureTheory

theorem event {a c M γ : ℝ} (hc : 0 < c) (hcM : c ≤ M)
    (hV : 1 ≤ V) (hv : 4 ≤ V*c) (hW : 20000*V ≤ W)
    (ha : 0 < a) (hu : a ≤ 1/2) (haM : 1200*a ≤ 1/(6144*M^2))
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hγa : 4*γ*(2/a^2) ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ C/(log n)^4 ∧
      ∀ [NeZero n], ∀ X ∉ F, Pair.Ready X W ∧
        let j := Pair.joins n
        let d := Pair.cell n W
        let K := Pair.trialCap n d
        let N := Pair.blockCap n j
        let p := Pair.bottom n (1/(2*M*scale n)) γ
        let B := Pair.winnerCap n K N j d p
        (∀ q ∈ MergePrice.mesh n V W M γ, 600 ≤ W ∧ 8000000*q ≤ W^3*Pair.center n) ∧
        ∀ k : ℕ, c*scale n ≤ (↑(k+1:ℕ):ℝ) → (↑(k+1:ℕ):ℝ) ≤ M*scale n →
          Good X (start (m:=j)) stop k K (cost n W) (reach n) d ∧
          (menu X (2*K) (start (m:=j)) stop).Bracket (MergePrice.mesh n V W M γ)
            (↑(k+1:ℕ):ℝ) B (Pair.spacing n) := by
  obtain ⟨C,hC,he⟩ := MergePrice.bracket_event hc hcM hV (by linarith) hW ha hu haM hγ hγ' hγa
  refine ⟨C,hC,?_⟩
  filter_upwards [he,sizes,Pair.geometry hV,short M,Pair.scale_top.eventually_ge_atTop (2/c)]
    with n hn hs g ht hl
  obtain ⟨F,hF,hp,hr⟩ := hn
  refine ⟨F,hF,hp,?_⟩
  intro inst X hX
  obtain ⟨r,range,br⟩ := hr X hX
  refine ⟨r,range,?_⟩
  intro j lo hi
  refine ⟨?_,br _ lo hi⟩
  apply good hV hv hW hs g r (by linarith [(div_le_iff₀ hc).mp hl]) lo
  push_cast at hi
  have h := hs.level.1
  have hp' : 0 ≤ scanLevel n := by linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : (j:ℝ) ≤ M*scale n)
    (by unfold reach; positivity)) ht

open Growth

theorem cost_rate (hW : 1 ≤ W) : Bound (fun n => cost n W) 0 1 := by
  let K := fun n => 4*Pair.trialCap n (Pair.cell n W)
  have hk : Bound (fun n => (K n:ℝ)) (2/3) (1/3) := by
    apply Bound.rewrite ((Growth.path hW).scale 2)
    filter_upwards with n
    unfold K pathCap
    push_cast
    ring
  have he : Bound (fun n => Rate.err (K n) (scanLevel n)) (1/3) (2/3) := by
    unfold Rate.err
    exact ((((Growth.level.sqrt.scale 2).mul hk.sqrt).fit (by norm_num)).add
      (Growth.level.fit (by norm_num))).add ((Growth.const 2).fit (by norm_num))
  have hs : Bound (fun n => spanBound n (K n) (scanLevel n)) (-(1/3)) (1/3) :=
    (((hk.add (he.fit (by norm_num))).scale 2).div invSample).fit (by norm_num)
  apply Bound.rewrite ((Growth.level.add (((he.scale 4).mul hs).fit (by norm_num))).add
    (((Growth.sample.mul (hs.sq.mul hs)).scale (1/2)).fit (by norm_num)))
  filter_upwards with n
  unfold cost Pair.cost rewardBound K
  ring

end Blocks
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
