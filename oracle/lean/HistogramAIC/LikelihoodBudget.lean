module
public import HistogramAIC.LikelihoodEnvelope
import HistogramAIC.LikelihoodMove
import Mathlib.Tactic

/-! Count caps and the two price scans.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate

variable {n k K : ℕ} {h l r : ℝ}

private theorem thin_cell (hn : 0 < n) (hh : 0 < h) (hk : (K:ℝ) ≤ n*h/12)
    (hl : 0 ≤ l) (hr : l+h/3 ≤ 1) :
    (iid n).real {X | cap X K l (l+h/3)} ≤ 24/(n*h) := by
  let p := linearLaw.real (Ioc l (l+h/3))
  let μ := (n:ℝ)*p
  have hp : h/6 ≤ p := by
    unfold p
    rw [affine_mass hl (by linarith) hr]
    unfold density
    nlinarith
  have hm : n*h/6 ≤ μ := by
    unfold μ
    linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)]
  have hm0 : 0 < μ := lt_of_lt_of_le (by positivity) hm
  let Y := fun X : Sample n => (binCount X l (l+h/3):ℝ) - μ
  obtain ⟨hy,_,he,_⟩ := count_moments (l:=l) (r:=l+h/3) n
  have hb : (μ/2)^2 * (iid n).real {X | (μ/2)^2 ≤ (Y X)^2} ≤ μ := by
    apply le_trans (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (fun X => sq_nonneg (Y X))) hy.integrable_sq _)
    change (∫ X, Y X ^ 2 ∂iid n) = (n:ℝ)*(p*(1-p)) at he
    rw [he]
    unfold μ
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg p)]
  refine (measureReal_mono (μ:=iid n) (s₂:={X | (μ/2)^2 ≤ (Y X)^2}) ?_).trans ?_
  · intro X hx
    have hx' : (binCount X l (l+h/3):ℝ) ≤ K := by exact_mod_cast (show binCount X l (l+h/3) ≤ K from hx)
    change (μ/2)^2 ≤ ((binCount X l (l+h/3):ℝ)-μ)^2
    rw [← neg_sq (μ/2),← neg_sq ((binCount X l (l+h/3):ℝ)-μ)]
    nlinarith [show μ/2 ≤ μ-(binCount X l (l+h/3):ℝ) by linarith]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hm0
  have ht := mul_le_mul_of_nonneg_right hm (measureReal_nonneg (μ:=iid n)
    (s:={X | (μ/2)^2 ≤ (Y X)^2}))
  linarith [mul_le_mul_of_nonneg_left ht hm0.le]

/-- Every interval of width at least 2h/3 contains a full grid cell. -/
theorem grid_cap (hn : 0 < n) (hh : 0 < h) (hg : (k:ℝ)*h = 1)
    (hk : (K:ℝ) ≤ n*h/12) :
    ∃ E : Set (Sample n), MeasurableSet E ∧ (iid n).real E ≤ 72/(n*h^2) ∧
      ∀ X ∉ E, ∀ {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ 1 → cap X K l r →
        r-l ≤ 2*h/3 ∧ trend l r ≤ h := by
  let d := h/3
  have hd : 0 < d := by unfold d; positivity
  have hs : ((3*k:ℕ):ℝ)*d = 1 := by push_cast; unfold d; linarith
  let A := fun i : Fin (3*k) => {X : Sample n | cap X K (i.val*d) (i.val*d+d)}
  refine ⟨toMeasurable (iid n) (⋃ i, A i),measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    refine (measureReal_iUnion_fintype_le A).trans ?_
    calc
      _ ≤ ∑ _i : Fin (3*k), 24/((n:ℝ)*h) := by
        apply Finset.sum_le_sum
        intro i _
        apply thin_cell hn hh hk (by positivity)
        have hi : (i.val:ℝ)+1 ≤ ((3*k:ℕ):ℝ) := by exact_mod_cast i.isLt
        change _ + d ≤ 1
        linarith [mul_le_mul_of_nonneg_right hi hd.le]
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        field_simp
        linarith
  intro X hx l r hl hlr hr hc
  have hw : r-l ≤ 2*h/3 := by
    by_contra! hw
    have ha := (div_le_iff₀ hd).mp (Nat.le_ceil (l/d))
    have hb := (lt_div_iff₀ hd).mp (show (⌈l/d⌉₊:ℝ)-1 < l/d by
      linarith [Nat.ceil_lt_add_one (div_nonneg hl hd.le)])
    have he : (⌈l/d⌉₊:ℝ)*d+d ≤ r := by unfold d at *; linarith
    have hi : (⌈l/d⌉₊:ℝ) < ((3*k:ℕ):ℝ) := by
      apply lt_of_mul_lt_mul_right _ hd.le
      linarith
    let i : Fin (3*k) := ⟨⌈l/d⌉₊,by exact_mod_cast hi⟩
    apply hx
    apply subset_toMeasurable (iid n) _
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    change binCount X (i.val*d) (i.val*d+d) ≤ K
    unfold cap at hc
    rw [count_add X ha (by linarith : (⌈l/d⌉₊:ℝ)*d ≤ r),
      count_add X (le_add_of_nonneg_right hd.le) he] at hc
    dsimp [i]
    omega
  refine ⟨hw,?_⟩
  unfold trend cdf
  nlinarith

/-- The potential is paid once across all blocks, even for data-dependent endpoints. -/
theorem bias_event (q : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ) [NeZero n] (k K M p m N : ℕ) (h T δ : ℝ),
      0 < h → (k:ℝ)*h = 1 → 2*h ≤ 1/2 → 1 ≤ (n:ℝ)*(2*h) →
      (K:ℝ) ≤ n*h/12 → 0 < T → 0 < δ → δ ≤ 1 → log (2*(n:ℝ)*n) ≤ M*δ →
      ∃ F : Set (Sample n), MeasurableSet F ∧
        (iid n).real F ≤ 72/(n*h^2) + D*√((n:ℝ)*(2*h))^q/T^q +
          ((n:ℝ)+1)*(exp 1 * √(n:ℝ) * (((N:ℝ)*charge p M δ)^(m+1) / (m+1).factorial)) ∧
        ∀ X ∉ F, ∀ {j : ℕ} {L R : Fin (j+1) → ℝ} {a b ρ C E : ℝ},
          Grid.Ok L R → (∀ i, binCount X (L i) (R i) ≤ N) →
          0 ≤ ρ → b ≤ n*ρ^2/96 → b*ρ ≤ a-((p:ℝ)+1)/2 → 0 ≤ a-((p:ℝ)+1)/2 →
          0 ≤ C → C ≤ E → T + ↑(j+1:ℕ)*(2*C*(m+2)) ≤ ↑(j+1:ℕ)*E →
          (∀ {u v}, 0 ≤ u → v ≤ 1 → Bin X u v → cap X K u v →
            gain X u v + b*(v-u) - a ≤ C) →
          BiasScan X L R K a b E := by
  obtain ⟨D,hD,H⟩ := price_residual q
  refine ⟨D,hD,?_⟩
  intro n inst k K M p m N h T δ hh hg hs hn hk hT hd hu size
  obtain ⟨A,ha,hA,capA⟩ := grid_cap (NeZero.pos n) hh hg hk
  obtain ⟨B,hb,hB,res⟩ := H n k h T hh hg hs hn hT
  obtain ⟨G,hg',hG,pack⟩ := iid_block_pack hd hu size p m N
  refine ⟨A ∪ B ∪ G,(ha.union hb).union hg',?_,?_⟩
  · exact (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hA hB)) hG)
  intro X hx j L R a b ρ C E grid counts hρ slope slack pos hc ce tot bd
  obtain ⟨U,mono,ht,hU⟩ := res X (fun e => hx (.inl (.inr e)))
  refine ⟨fun i => U (R i)-U (L i)+2*C*(m+2),?_,?_⟩
  · rw [Finset.sum_add_distrib,grid.tel U,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    exact (add_le_add ht le_rfl).trans tot
  intro i
  constructor
  · intro t path
    refine pack X (fun e => hx (.inr e)) (grid.lo i) (counts i) mono hc ?_ ?_ path
    · exact fun hl hr => bd ((grid.lo i).trans hl) (hr.trans (grid.hi i))
    intro u v hl hr ou ov e c
    exact hU p hρ slope slack pos ou ov e
      (capA X (fun z => hx (.inl (.inl z))) ((grid.lo i).trans hl) e.lt.le (hr.trans (grid.hi i)) c).2
  intro u hl _ e c
  linarith [bd ((grid.lo i).trans hl) (grid.hi i) e c]

/-- At the zero slope the local scan needs no global random budget. -/
theorem local_event [NeZero n] {M : ℕ} {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    (size : log (2*(n:ℝ)*n) ≤ M*δ) (p m N : ℕ) :
    ∃ F : Set (Sample n), MeasurableSet F ∧
      (iid n).real F ≤ ((n:ℝ)+1)*(exp 1 * √(n:ℝ) *
        (((N:ℝ)*charge p M δ)^(m+1) / (m+1).factorial)) ∧
      ∀ X ∉ F, ∀ {K : ℕ} {A C D l r t : ℝ},
        0 ≤ l → r ≤ 1 → binCount X l r ≤ N → 0 ≤ C → 0 ≤ D → ((p:ℝ)+1)/2 ≤ A →
        (∀ {u v}, l ≤ u → v ≤ r → Bin X u v → cap X K u v → gain X u v ≤ C) →
        (∀ {u v}, l ≤ u → v ≤ r → Bin X u v → cap X K u v →
          ∀ z ∈ Ioc u v, |opened X u z - n*trend u z| ≤ D) →
        Pack X K (allowed X l r) A 0 l r t →
          t ≤ 4*D*(r-l)+2*C*(m+2) := by
  obtain ⟨F,hf,hp,H⟩ := iid_block_pack hd hu size p m N
  refine ⟨F,hf,hp,?_⟩
  intro X hx K A C D l r t hl hr hn hc hD ha bd dev path
  have mono : Monotone (fun x : ℝ => 4*D*x) :=
    fun _ _ h => mul_le_mul_of_nonneg_left h (by positivity)
  rw [mul_sub]
  refine H X hx hl hn mono hc ?_ ?_ path
  · intro u v hu hv e c
    linarith [bd hu hv e c,Nat.cast_nonneg (α:=ℝ) p]
  intro u v hu hv _ _ e c
  have he := residual_upper (hl.trans hu) (hv.trans hr) e hD (dev hu hv e c)
  have hw := sub_nonneg.mpr e.lt.le
  linarith [show 0 ≤ (n:ℝ)*(v-u)^3 by positivity]

open Filter Asymptotics

/-- The sixteenth moment gives a fourth-power tail with a vanishing
fraction of the scale n h². The estimate is uniform over admissible h. -/
theorem aggregate_tail :
    ∀ᶠ n : ℕ in atTop, ∀ h D : ℝ, 0 < h → 0 ≤ D → log n ≤ n*h^3 →
      72/((n:ℝ)*h^2) + D*√((n:ℝ)*(2*h))^16 / ((n:ℝ)*h^2/√(√(log n)))^16 ≤
        (72+256*D)/(log n)^4 := by
  have grow := ((isLittleO_log_rpow_rpow_atTop (10:ℝ) (show (0:ℝ) < 1 by norm_num)).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [grow, eventually_gt_atTop 1] with n hn hn1
  have h1 : (1:ℝ) < n := by exact_mod_cast hn1
  have hp : 0 < (n:ℝ) := by linarith
  have hl := log_pos h1
  have h10 : (log n)^10 ≤ (n:ℝ) := by
    simpa only [Function.comp_apply,show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, rpow_natCast,
      rpow_one,one_mul,Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (pow_nonneg hl.le 10)] using hn
  intro h D hh hd hc
  have h4 : (log n)^4 ≤ (n:ℝ)*h^2 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ) ≠ 0) (by positivity)
    calc
      _ = (log n)^10 * (log n)^2 := by ring
      _ ≤ (n:ℝ)*(n*h^3)^2 := by gcongr
      _ = _ := by ring
  rw [add_div]
  apply add_le_add (by gcongr)
  have eq : √(√(log n))^16 = (log n)^4 := by
    rw [show 16 = 2*(2*4) by norm_num,pow_mul,sq_sqrt (sqrt_nonneg _),pow_mul,sq_sqrt hl.le]
  have he : √((n:ℝ)*(2*h))^16 = ((n:ℝ)*(2*h))^8 := by
    rw [show 16 = 2*8 by norm_num,pow_mul,sq_sqrt (by positivity)]
  rw [div_pow,eq,he]
  calc
    _ = 256*D*(log n)^4 / ((n:ℝ)*h^3)^8 := by field_simp; ring
    _ ≤ 256*D*(log n)^4 / (log n)^8 := by gcongr
    _ = _ := by field_simp

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
