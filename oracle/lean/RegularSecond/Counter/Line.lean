module

public import RegularSecond.Counter.LineStages
public import RegularSecond.Counter.LineDip
public import RegularSecond.Counter.LineLimit
public import RegularSecond.Counter.LineRegular
public import RegularSecond.Counter.LineSharp

/-! # Sobolev sharpness on the line and half-line

The density and the frequencies are common to all grid families. At the
sample sizes targeted by the construction, nearly optimal widths occupy
too few cells to produce a positive normalized hindsight gain. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open LineValues

variable {g v ψ : ℝ → ℝ} {K : ℝ} {N n : ℕ → ℕ} {d : ℕ → ℝ}

private theorem Construction.swings (H : Construction g v ψ K N n d)
    (ht : Tendsto (partialEnergy v ψ N) atTop (𝓝 (∫ x, lineD v ψ N x ^ 2)))
    (hp : 0 < ∫ x, lineD v ψ N x ^ 2)
    (hb : ∀ (i : ℕ) (h a : ℝ), 0 < h → h ≤ 1 →
      |bias (lineF g ψ N) h a - bias (part g ψ N i) h a| ≤ K * env (N i)) :
    Swings (lineF g ψ N) (lineD v ψ N) Low := by
  have hu : Tendsto (fun i => partialEnergy v ψ N i * n i / (6 * N i ^ 3)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) H.size H.lim
  let E := ∫ x, lineD v ψ N x ^ 2
  have hv := ((tendsto_const_nhds (x := E)).div ht hp.ne').mul hu
  change 0 < E at hp
  rw [div_self hp.ne', one_mul] at hv
  have hen : Tendsto (fun i => E * n i / (6 * N i ^ 3)) atTop (𝓝 1) := by
    refine hv.congr' ?_
    filter_upwards [ht.eventually_const_lt hp] with i hi
    simp only [Pi.div_apply]
    field_simp
  have hN : StrictMono N := strictMono_nat_of_lt_succ fun i => by
    have := H.large i
    have := H.bigger i
    omega
  intro ε he
  obtain ⟨i,hi,hj,hk⟩ := (((tendsto_natCast_atTop_atTop.comp hN.tendsto_atTop).eventually_ge_atTop
    (1/ε)).and ((Metric.tendsto_nhds.mp hen ε he).and
    (H.lim.eventually_le_const (half_pos he)))).exists
  rw [Real.dist_eq] at hj
  have hd := H.dpos i
  have hn : 2 ≤ N i := by have := H.large i; omega
  have hn' : 0 < N i := by omega
  refine ⟨N i,n i,hi,H.pos i,hj.le,2*d i,by positivity,by linarith,?_⟩
  -- Subtract half the tolerance from the finite-stage risk to make
  -- the uniform, two-sided tail bound fit the one-sided stability lemma.
  let r := d i * LineValues.scale (N i) / 2
  have hl : Low (fun h a => rough (part g ψ N (i+1)) (n i) h a + -r) (d i) (N i) :=
    (H.low i).congr (K := -r) hn' (fun _ _ _ => rfl)
  refine hl.robust hd (by linarith [H.dle i]) hn' fun h a hw => ?_
  have hh : h ≤ 1 := (hw.le hn').trans (by
    rw [div_le_iff₀ (by positivity)]
    linarith [show (2:ℝ) ≤ N i by exact_mod_cast hn])
  have bd := abs_le.mp ((hb (i+1) h a hw.1 hh).trans (H.tiny i))
  unfold rough r
  constructor <;> linarith

/-- A single compactly supported density in every subcritical Sobolev
class works for both domains and every admissible grid family. -/
theorem sharp_line : ∃ f v : ℝ → ℝ, (∀ Ω ∈ lineDomains, LineH1 Ω f v) ∧
    HasCompactSupport f ∧ (∀ σ : ℝ, 0 < σ → σ < 1/2 → LineFractional v σ) ∧
    (∀ Ω ∈ lineDomains, ¬ HalfSmooth Ω v) ∧
    ∀ Ω ∈ lineDomains, ∀ G ∈ lineFamilies Ω,
      MapClusterPt 0 atTop (fun n => gain G f n / lineScale f v n) := by
  obtain ⟨g,v,A,hg,hA,hbase,hpos,hs,hm⟩ := exists_base
  obtain ⟨ψ,hb⟩ := exists_bump
  obtain ⟨K,-,hK⟩ := hb.bias_close hg hs
  have hw : WaveDip ψ A := fun _ _ h hE ha _ hd => line_dip h hE hA ha hb hb.bdd hd
  obtain ⟨N,n,d,H⟩ := make hb hw hA hg hbase hpos K
  obtain ⟨hf,hc,ht⟩ := hb.limit hg hs hm H.large H.bigger H.nonneg
  have hp := LineH1.slope_pos (show univ ∈ lineDomains from .inl rfl) (hf univ (.inl rfl))
  have hz := of_swings hf hc (H.swings ht hp (hK N H.large H.bigger))
  refine ⟨_,_,hf,hc,fun _ => line_fractional hg hb H.large H.bigger,?_,hz⟩
  intro Ω hΩ hs'
  have hG : integerGrids ∈ lineFamilies Ω := .inr (.inr rfl)
  obtain ⟨u,hu,h⟩ := (hz Ω hΩ _ hG).tendsto_subseq
  have hone := hindsight_line Ω hΩ _ _ (hf Ω hΩ) hs' _ hG (.inr rfl)
  exact zero_ne_one (tendsto_nhds_unique h (hone.comp hu.tendsto_atTop))

end OracleCount.RegularSecond.Counter
