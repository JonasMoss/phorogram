module
public import HaarRisk.Signal
public import HaarRisk.Field
public import HaarRisk.Normal
import Mathlib.Tactic

/-! Compactness promotes the single-contrast CLT to a bound uniform over local geometry. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
public section
namespace OracleCount.HaarRisk
open Information SharpRisk
variable {f g : ℝ → ℝ} {x c b a η ε : ℝ}

private theorem cap_bound {u v : ℝ} (hc : |c| ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u+v ≤ b) : c^2*(u+v)*u*v/4 ∈ Icc 0 (b^5) := by
  have hb := (abs_nonneg c).trans hc
  constructor
  · positivity
  · calc
      _ ≤ |c| ^2*(u+v)*u*v := by rw [sq_abs]; exact div_le_self (by positivity) (by norm_num)
      _ ≤ b^2*b*b*b := by gcongr <;> linarith
      _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem local_bound (hD : Dens f g) (hd : HasDerivAt f c x) (hc : |c| ≤ b)
    (hb : 0 < b) (ha : 0 < a) (hη : 0 < η) (he : 0 < ε) :
    ∀ᶠ n in atTop, LocalBound (meanNode f n (widthScale n) a b (b^5))
      (widthScale n) a b η c (f x) ε x := by
  by_contra hh
  obtain ⟨N,hN,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  unfold LocalBound at h
  push Not at h
  choose l t r h0 h1 h2 h3 hl hr hlo hhi hu hv hbad using h
  let m k := widthScale (N k)
  let U k := m k*(t k-l k)
  let V k := m k*(r k-t k)
  have eq (k) : U k + V k = widthScale (N k)*(r k-l k) := by unfold U V m; ring
  have H k : U k + V k ≤ b := (eq k).trans_le (hhi k)
  have hu' (k) : η*a ≤ U k := hu k
  have hv' (k) : η*a ≤ V k := hv k
  have hp := mul_pos hη ha
  have mem (k) : (U k,V k) ∈ Icc (η*a,η*a) (b,b) :=
    ⟨⟨hu k,hv k⟩,⟨show U k ≤ b by linarith [H k,hv' k],show V k ≤ b by linarith [H k,hu' k]⟩⟩
  obtain ⟨⟨u,v⟩,hw,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun k => (U k,V k)) mem
  have hU : Tendsto (U ∘ φ) atTop (𝓝 u) := hlim.fst_nhds
  have hV : Tendsto (V ∘ φ) atTop (𝓝 v) := hlim.snd_nhds
  have pu : 0 < u := hp.trans_le hw.1.1
  have pv : 0 < v := hp.trans_le hw.1.2
  have hB := cap_bound hc pu.le pv.le (le_of_tendsto (hU.add hV) (Eventually.of_forall fun k => H (φ k)))
  have hn := hN.comp hφ
  have hs := signal_limit hD.cont hd hb hn (l := l ∘ φ) (t := t ∘ φ) (r := r ∘ φ)
    (fun k => hl _) (fun k => hr _) (fun k => ⟨h1 _,h2 _⟩) hU hV
  have hcap := hs.min (tendsto_const_nhds (x := b^5))
  rw [min_eq_left hB.2] at hcap
  have near (y : ℕ → ℝ) (hy : ∀ k, |y k-x| ≤ b/m k) : Tendsto (y ∘ φ) atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => by rw [Real.dist_eq]; exact hy (φ k))
      (tendsto_const_nhds.div_atTop (scale_top.comp hn.tendsto_atTop))
  have ht k : |t k-x| ≤ b/m k := abs_le.mpr
    ⟨by unfold m; linarith [h1 k,(abs_le.mp (hl k)).1],
     by unfold m; linarith [h2 k,(abs_le.mp (hr k)).2]⟩
  have hscore := noise_limit hD hn (fun k => ⟨h0 _,h1 _,h2 _,h3 _⟩)
    (near l hl) (near t ht) (near r hr) pu pv hU hV hcap hB.1
  have hgauss := gauss_limit (hD.nonneg x) (((((hU.add hV).const_mul (c^2)).mul hU).mul hV).div_const 4)
    (fun k => cap_bound hc (hp.le.trans (hu' _)) (hp.le.trans (hv' _)) (H (φ k)))
  have hle := le_of_tendsto_of_tendsto (hscore.add_const ε) hgauss (Eventually.of_forall fun k => by
    have hh' := hbad (φ k)
    rw [← eq] at hh'
    have hh'' := hh'.le.trans (G_split c (hD.nonneg x) (hp.le.trans (hu' _)) (hp.le.trans (hv' _)))
    unfold meanNode nodeScore at hh''
    simp only [hlo (φ k), hhi (φ k), and_self, ite_true] at hh''
    simpa only [Function.comp_apply, min_assoc, min_left_comm, min_comm] using hh'')
  exact (not_le_of_gt (lt_add_of_pos_right _ he)) hle
end OracleCount.HaarRisk
