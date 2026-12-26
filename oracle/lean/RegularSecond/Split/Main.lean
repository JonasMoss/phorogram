module
public import RegularSecond.Split.Step
public import RegularSecond.Split.Limit
public import RegularSecond.Split.Joint

/-! # One density witnesses both failures of the anchored integer menu

Alternate the two profiles. At either parity the margin left at each stage
absorbs the bias change from all subsequent increments. Sample size is
calibrated to the energy before the stage, which converges to the energy of
the same limiting density on both domains. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split
open LineValues
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {h a w b δ : ℝ} {j : ℤ} {n : ℕ}

variable {A D d ε η κ T : ℝ} {rev : Bool} {B : Family} {N : ℕ} {P L R : Curve}

private def turn (i : ℕ) : Bool := decide (i % 2 = 1)

private theorem often (rev : Bool) (k : ℕ) : ∃ i ≥ k, turn i = rev := by
  cases rev
  · exact ⟨2*k,by omega,by simp [turn]⟩
  · exact ⟨2*k+1,by omega,by simp [turn]⟩

private theorem chain : ∃ (u : ℕ → Box) (N n : ℕ → ℕ),
    ∀ i, Next (turn i) (u i) (u (i+1)) (N i) (n i) := by
  choose w N n hw using step
  obtain ⟨b⟩ := base
  let u := Nat.rec (motive := fun _ => Box) ⟨b,1/8,by norm_num,le_rfl⟩
    (fun i x => w (turn i) x)
  exact ⟨u,fun i => N (turn i) (u i),fun i => n (turn i) (u i),fun i => hw (turn i) (u i)⟩

private theorem tol_zero {u : ℕ → Box} (hr : ∀ i, (u (i+1)).tol ≤ (u i).tol/2) :
    Tendsto (fun i => (u i).tol) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (u 0).tol
  rw [mul_zero] at ht
  refine squeeze_zero (fun i => (u i).small.le) (fun i => ?_) ht
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    linarith [hr i]

theorem alternating : ∃ F V : ℝ → ℝ, (∀ Ω ∈ lineDomains, LineH1 Ω F V) ∧
    HasCompactSupport F ∧ ∀ rev, Swings F V (Test rev) := by
  obtain ⟨u,N,n,H⟩ := chain
  have hr := fun i => (H i).shrink
  have hd := tol_zero hr
  obtain ⟨F,V,hf,hc,ht,K,hK,hb⟩ := compact_limit (fun i => (u i).g) (fun i => (u i).v)
    (fun i => (u i).tol) (fun i => (u i).smooth) (fun i => (u i).supp)
    (fun i => (u i).pos) (fun i => (u i).mass) (fun i => (u i).small) hr
    (fun i => (H i).close) (fun i => (H i).energy)
  let E := ∫ x, V x^2
  have hu : (univ : Set ℝ) ∈ lineDomains := Or.inl rfl
  have hp : 0 < E := LineH1.slope_pos hu (hf _ hu)
  have ht' : Tendsto (fun i => (∫ x, (u i).v x^2) * n i / (6 * N i ^ 3)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (H i).size) hd
  have hv := ((tendsto_const_nhds (x := E)).div ht hp.ne').mul ht'
  change Tendsto (fun i => E / (∫ x, (u i).v x^2) * _) atTop (𝓝 (E/E*1)) at hv
  rw [div_self hp.ne',one_mul] at hv
  have he : Tendsto (fun i => E * n i / (6 * N i ^ 3)) atTop (𝓝 1) := by
    refine hv.congr (fun i => ?_)
    have h := (u i).toBase.energy
    field_simp
  refine ⟨F,V,hf,hc,fun rev ε hε => ?_⟩
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((hd.eventually_le_const hε).and
    ((hd.eventually_le_const (show 0 < 1/K by positivity)).and (Metric.tendsto_nhds.mp he ε hε)))
  obtain ⟨i,hi,hi'⟩ := often rev k
  obtain ⟨h1,h2,h3⟩ := hk i hi
  rw [Real.dist_eq] at h3
  have h0 := (u i).small
  have st := H i
  rw [hi'] at st
  refine ⟨N i,n i, (one_div_le_one_div_of_le h0 h1).trans st.many,st.count,h3.le,
    (u i).tol,h0,h1,st.robust _ fun h a hh hh' => ?_⟩
  have hN : 2 ≤ N i := by
    have h : 2 ≤ (N i:ℝ) := le_trans
      (by rw [le_div_iff₀ h0];linarith [(u i).cap]) st.many
    exact_mod_cast h
  rw [le_div_iff₀ hK] at h2
  have hs := LineValues.scale_pos hN
  refine (hb (i+1) h a hh hh').trans ((mul_le_mul_of_nonneg_left st.tiny hK.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by linarith)

/-- Theorem 4(c), simultaneously on both line domains. Along the first
sequence the menu value tends to one, while either continuous value tends
to zero. Along the second sequence the values reverse for the fixed origin.
The normalized risk and expected hindsight costs tend to infinity in each
comparison. -/
theorem separation : ∃ f v : ℝ → ℝ, (∀ Ω ∈ lineDomains, LineH1 Ω f v) ∧
    HasCompactSupport f ∧ LogMoment f (1/4) ∧
    (∃ u : ℕ → ℕ, StrictMono u ∧ Along false fixedGrids f v u ∧ Along false freeGrids f v u) ∧
    (∃ u : ℕ → ℕ, StrictMono u ∧ Along true fixedGrids f v u) := by
  obtain ⟨f,v,hf,hk,hs⟩ := alternating
  have hΩ : (univ : Set ℝ) ∈ lineDomains := Or.inl rfl
  obtain ⟨a,ha,fa⟩ := joint (rev := false) hf hk (hs false)
  obtain ⟨b,hb,fb⟩ := joint (rev := true) hf hk (hs true)
  have hm := logMoment_of_compact (hf _ hΩ).integrable hk (by norm_num : (0:ℝ) ≤ 1/4)
  have hfix : fixedGrids ∈ lineFamilies univ := Or.inr (Or.inl rfl)
  exact ⟨f,v,hf,hk,hm,⟨a,ha,fa _ ⟨Subset.rfl,by simp⟩ hfix,
    fa _ ⟨fun _ h => h.1,by simp⟩ (Or.inl ⟨rfl,rfl⟩)⟩,
    b,hb,fb _ ⟨Subset.rfl,fun _ => Subset.rfl⟩ hfix⟩

end OracleCount.RegularSecond.Split
