module
public import Penalised.ErrorFit
import Mathlib.Tactic

/-! Realised squared loss for all near-optimal blockwise fits on a
positive-density patch. The same sample event controls every choice of cuts. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {f : ℝ → ℝ} {a b c p u ε η : ℝ} {w : ℕ → ℝ}

theorem scale_patch (L : ℝ) (hc : 0<c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (he : 0 < ε) :
    ∃ t : ℝ, 0<t ∧ ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      |n*w n*y/c - L| ≤ t → |(n:ℝ)^(2/3:ℝ)*y - L| ≤ ε := by
  have h : ContinuousAt (fun z : ℝ × ℝ => c/z.1*z.2) (c,L) := by
    apply ContinuousAt.mul _ continuousAt_snd
    exact continuousAt_const.div continuousAt_fst hc.ne'
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp h ε he
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hw r hr,width_window hc zero_lt_one hw] with n hn hn' y hy
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by linarith [hn'.1])
  have hw' := hn'.2.1
  have h₁ : (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(2/3:ℝ) = n := by
    rw [← Real.rpow_add hpos]; norm_num
  have h₂ : c/((n:ℝ)^(1/3:ℝ)*w n)*(n*w n*y/c) = (n:ℝ)^(2/3:ℝ)*y := by
    field_simp
    linear_combination -y * h₁
  have he' := hr' (x := ((n:ℝ)^(1/3:ℝ)*w n,n*w n*y/c))
    (by rw [Prod.dist_eq]; exact max_lt hn (by rw [Real.dist_eq]; exact hy.trans_lt (half_lt_self hr)))
  dsimp only at he'
  rw [h₂, div_self hc.ne',one_mul,Real.dist_eq] at he'
  exact he'.le

def BlockRiskOK {n k : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (x : Fin k → ℝ)
    (w p : ℝ) (J : ℕ) (d L ε : ℝ) : Prop :=
  ∀ l, BlockNear f X x w p J d l →
    |(n:ℝ)^(2/3:ℝ)*blockISE f X x w l - L| ≤ ε

theorem block_risk_limit (hf : H1Density f) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0<c) (hp : 0≤p) (hu : 0<u)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (he : 0 < ε) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ J : ℕ in atTop,
      ∀ {k : ℕ → ℕ} {x : (n : ℕ) → Fin (k n) → ℝ}, PositiveCover f a b u w J x →
      ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real
        {X | ¬BlockRiskOK f X (x n) (w n) p J d (patchLoss f a b c p/c) ε} ≤ η := by
  obtain ⟨t,ht,hs⟩ := scale_patch (patchLoss f a b c p/c) hc hw he
  have H := empiricalSecant_limit hf ha hb hc hp hu hw (half_pos ht) (half_pos hη)
  have hpos : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q := self_mem_nhdsWithin
  have hneg : ∀ᶠ q : ℝ in 𝓝[<] 0, q < 0 := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := (hpos.and (H.filter_mono (nhdsGT_le_nhdsNE 0))).exists
  obtain ⟨s,hs',hs''⟩ := (hneg.and (H.filter_mono (nhdsLT_le_nhdsNE 0))).exists
  let d := min (t/2*(r*c)) (t/2*(-s*c))
  refine ⟨d,by unfold d; have := neg_pos.mpr hs'; positivity,?_⟩
  filter_upwards [hr',hs''] with J h1 h2 k x hx
  filter_upwards [hs,h1 hx,h2 hx,hx.1.1,width_window hc zero_lt_one hw] with n hscale h₁ h₂ hg hn
  have := hf.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  refine le_trans ?_ ((add_le_add h₁ h₂).trans_eq (add_halves η))
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro X hbad
  by_contra hno
  obtain ⟨h3,h4⟩ := not_or.mp hno
  simp only [mem_ofPred_eq,not_lt] at h3 h4
  exact hbad fun l hl => hscale _ (hl.sandwich hf hn.2.1 (fun i => ha.trans (hg.1 i))
    (fun i => (hg.2.1 i).trans hb) hc hr hs' (min_le_left _ _) (min_le_right _ _) h3 h4)

end OracleCount.Penalised.Local
