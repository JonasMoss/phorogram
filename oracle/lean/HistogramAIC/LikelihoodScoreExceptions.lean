module
public import HistogramAIC.LikelihoodScoreTail
import Mathlib.Tactic

/-! Exceptional samples in the mean comparison for the scheduled likelihood scores.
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

variable {c : ℝ}

def ceiling (K : ℝ) (n : ℕ) := K*root n*(log n)^2

theorem ordinary (hc : 0 < c) (hm : 0 < M) (hV : 1 ≤ V) (hv : 4 ≤ V*c)
    (hW : 20000*V ≤ W) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ A : Set (Sample n), MeasurableSet A ∧ (iid n).real A ≤ 1/(n:ℝ)^4 ∧
      ∀ X ∉ A, ∀ j, windowAt c M n j → |gap j X| ≤ ceiling K n := by
  have hw : 1 ≤ W := by linarith
  obtain ⟨C,hC,bd⟩ := LocalData.gap_rate hw
  refine ⟨M*C,by positivity,?_⟩
  filter_upwards [bd,sizes,Pair.geometry hw,Pair.geometry hV,Blocks.short M,
    Pair.scale_top.eventually_ge_atTop (2/c),Mean.scales.2.1.eventually_ge_atTop 1]
    with n b hs gw gv short large hf
  intro inst
  obtain ⟨A,hA,pA,g⟩ := Rate.reward_event n (NeZero.pos n)
  refine ⟨A,hA,pA,?_⟩
  rintro X hx j ⟨lo,hi⟩
  have h : BasicScan X W := ⟨gw,(g X hx).1,fun k => ((g X hx).2 k).1⟩
  have hn := hs.pos
  have hl := log_pos hs.sample
  have hj : 0 < scanLevel n := by linarith [hs.level.1]
  have ht : (j:ℝ)*Blocks.reach n < 1 := by
    push_cast at hi
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : (j:ℝ) ≤ M*scale n)
      (by unfold Blocks.reach; positivity)) short
  have valid := Blocks.basic_valid hs h ht
  have caps := Bisect.scan_window_cap hV hv hW hs gv h valid
    (by linarith [(div_le_iff₀ hc).mp large]) lo
  rw [gap_sum valid]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ : Fin (j+1), C*(log n)^2)
  · apply Finset.sum_le_sum
    intro i _
    have e := Trade.edges valid i
    have cap' := caps i
    have est := scan_gap (h.scan (pathCap n W)) h.regular hs.level.1 e.lo e.hi
      ⟨e.width,e.occ⟩ (by unfold cap pathCap; unfold cap at cap'; omega)
    exact (est.trans b).trans (by
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hl]) (by positivity))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hsr : scale n ≤ root n := div_le_self (by unfold root; positivity) hf
  exact (mul_le_mul_of_nonneg_right (hi.trans (mul_le_mul_of_nonneg_left hsr hm.le))
    (by positivity : 0 ≤ C*(log n)^2)).trans_eq (by unfold ceiling; ring)


theorem budget {K R : ℝ} (hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, x ≤ 1/(n:ℝ)^4 → y ≤ R/(log n)^4 →
      x+y < 1 ∧
      let e := ε/2*root n
      let U := ceiling K n
      e + (2*n*H n+U+13*e)*x + (2*U+13*e)*y ≤ ε*root n := by
  have h₁ : Bound (fun n => 1/(n:ℝ)^4) (-4) 0 := by
    apply (monoBound (-4) 0).rewrite
    filter_upwards [Growth.pos] with n hn
    simp [mon,rpow_neg hn.1.le,one_div]
  have h₂ : Bound (fun n => R/(log n)^4) 0 (-4) := by
    simpa only [div_eq_mul_inv,Nat.cast_ofNat] using (invLogPower 4).scale R
  have hr₁ : Bound root (1/3) 0 := by unfold root; simpa [mon] using monoBound (1/3) 0
  have hr₂ : Bound (fun n => (root n)⁻¹) (-(1/3)) 0 := by
    apply (monoBound (-(1/3)) 0).rewrite
    filter_upwards [Growth.pos] with n hn
    simp [mon,root,rpow_neg hn.1.le]
  have hU : Bound (ceiling K) (1/3) 2 :=
    ((hr₁.scale K).mul (logPower 2)).fit (by norm_num)
  have hH : Bound H 0 1 := by
    unfold H
    exact ((Growth.const 2).fit (by norm_num)).add (by simpa [mon] using monoBound 0 1)
  have hz := (hr₁.scale (ε/2)).scale 13
  have hA := ((((Growth.sample.scale 2).mul hH).add
    (hU.fit (by norm_num))).add (hz.fit (by norm_num))).mul h₁
  have hB := ((hU.scale 2).add (hz.fit (by norm_num))).mul h₂
  have small := (((hA.div hr₂).fit (r:=0) (s:=-2) (by norm_num)).add
    ((hB.div hr₂).fit (by norm_num))).vanish (by norm_num)
  have prob := ((h₁.fit (by norm_num)).add h₂).vanish (by norm_num)
  filter_upwards [small.eventually (ge_mem_nhds (half_pos he)),
    prob.eventually (gt_mem_nhds zero_lt_one),Growth.pos] with n hs hp hn
  intro x y hx hy
  refine ⟨(add_le_add hx hy).trans_lt hp,?_⟩
  intro e U
  have := hn.1
  have hl := hn.2
  have hu : 0 ≤ U := by unfold U ceiling root; positivity
  have hh : 0 ≤ H n := by unfold H; positivity
  have ht : 0 < root n := by unfold root; positivity
  have h₀ : 0 ≤ e := by unfold e; positivity
  rw [← add_div,div_le_iff₀ ht] at hs
  have a := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*n*H n+U+13*e by positivity)
  have b := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*U+13*e by positivity)
  unfold e U at *
  linarith


/-- Fixed parameters for one growing window, independent of the accuracy. -/
structure Tuning (c M : ℝ) where
  V : ℝ
  W : ℝ
  a : ℝ
  γ : ℝ
  D : ℕ
  C : ℕ
  E : ℕ
  P : ℕ
  hV : 1 ≤ V
  hv : 4 ≤ V*c
  hW : 20000*V ≤ W
  ha : 0 < a
  hu : a ≤ 1/2
  haM : 1200*a ≤ 1/(6144*M^2)
  hγ : 0 < γ
  hγ' : γ ≤ 1
  hγa : 4*γ*(2/a^2) ≤ M
  hC : 221200 ≤ C
  hD : C + 29 ≤ D
  hE : C + 5*D + 21 ≤ E
  hP : C + 2*E + 8*D + 25 ≤ P

namespace Tuning
variable (T : Tuning c M)


theorem choose (hc : 0 < c) (hm : 0 < M) : Nonempty (Tuning c M) := by
  let V := max 1 (4/c)
  let a := min (1/2) (1/(6144*M^2)/1200)
  have ha : 0 < a := by unfold a; positivity
  let γ := min 1 (M/(4*(2/a^2)))
  refine ⟨⟨V,20000*V,a,γ,221229,221200,1327366,4645789,le_max_left _ _,
    (div_le_iff₀ hc).mp (le_max_right _ _),le_rfl,ha,min_le_left _ _,?_,?_,
    min_le_left _ _,?_,by decide,by decide,by decide,by decide⟩⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 1200)).mp (min_le_right _ _)
  · unfold γ
    positivity
  · rw [mul_comm 4, mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < 4*(2/a^2))).mp (min_le_right _ _)

def Population : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (h : Scale n T.E)
    (ne : (MergePrice.mesh n T.V T.W M T.γ).Nonempty),
    let Z := (scores (config h T.D T.C T.P ne)).blocks (pathCap n T.W)
    ∀ p ∈ Z.mesh, SmoothAt Z.step (ε*root n) (Z.w p) (Z.wp p) (Z.wm p)

theorem prices (hc : 0 < c) (hcM : c ≤ M) (smooth : T.Population) :
    PriceEvents c M := by
  intro ε he
  have he' := half_pos he
  obtain ⟨K,hK,ord⟩ := ordinary hc (hc.trans_le hcM) T.hV T.hv T.hW
  obtain ⟨R,_,both⟩ := joint hc hcM T.hV T.hv T.hW T.ha T.hu T.haM T.hγ T.hγ' T.hγa
    T.hC T.hD T.hE T.hP he'
  have all := ord.and (both.and ((budget (R:=R) hK he).and (smooth _ he')))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually all] with m hh
  obtain ⟨o,⟨h,ne,b⟩,cost,s⟩ := hh
  obtain ⟨A,hA,pA,f⟩ := o
  obtain ⟨B,hB,pB,g⟩ := b
  obtain ⟨prob,small⟩ := cost _ _ pA pB
  refine ⟨_,_,_,A,B,?_,?_,hA,hB,prob,small,s h ne,?_⟩
  · unfold root
    positivity
  · unfold ceiling root
    positivity
  filter_upwards with X
  intro hx
  refine ⟨f X hx,?_⟩
  intro hy
  obtain ⟨⟨base,plus,minus⟩,loc⟩ := g X hy
  exact ⟨base,plus,minus,loc⟩

theorem consistency (hc : 0 < c) (hcM : c ≤ M) (smooth : T.Population) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) :=
  random_of_prices hc (hc.trans_le hcM) (T.prices hc hcM smooth)

end Tuning
end ScorePair
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
