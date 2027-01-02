module
public import GridCounts.StableRegionalTail
import Mathlib.Tactic

/-! # Bins ending in heavily occupied blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Apply the bound to each half of the window. The adaptive set of
blocks consists of those containing many endpoints of wide bins.
-/

open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Dyadic
open scoped NNReal ENNReal Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset OracleCount.Penalised

def regionalBusy (L b : ℝ) (h k : ℕ) (T : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  (Finset.range (2^(1+h))).filter fun l =>
    l/2^h = k ∧ T < ((thickBins L b (1+h) l x j).card:ℝ)

def regionalCost (L b : ℝ) (h k : ℕ) (T : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  ∑ l ∈ regionalBusy L b h k T x j, ((thickBins L b (1+h) l x j).card:ℝ)

variable {x : ℕ → ℝ} {j m h k : ℕ} {b u L R T η : ℝ} {W : ℝ≥0 → ℝ} {w : Batch}

theorem Route.regional_cost (hx : Route (latticeSites 0 u) 0 L x j)
    (hL : 0 < L) (hR : L ≤ R) (hu : 0 < u) (hW : W 0 = 0)
    (hc : pathCost (fee (widthScaled L W) id 0) x 0 j ≤ fee (widthScaled L W) id 0 0 L + 1/4)
    (Y : ℝ → ℝ) (he : ∀ t ∈ Icc (0:ℝ) 1, |Y t - bridgeAt W t| ≤ (u/L)/2)
    (hy : ∀ t, √(w.1:ℝ)*Y t = before w t - (w.1:ℝ)*t)
    (hb : width (1+h+m) ≤ b/L) (hT : 0 < T)
    (ht : regionalTail w h m k (1+(2*(R^3/12+1/4)+2)) T η) :
    let D := 1+(2*(R^3/12+1/4)+2)
    regionalCost L b h k (D*T*√((2:ℝ)^m)) x j ≤ D*√((2:ℝ)^m)*(η*√((2:ℝ)^h)) := by
  intro D
  have hR' := hL.trans_le hR
  have hD : 0 < D := by unfold D; positivity
  let A := regionalBusy L b h k (D*T*√((2:ℝ)^m)) x j
  obtain ⟨U,h₀,h₁⟩ := ht
  have ha (l : ℕ) (hl : l ∈ A) :
      ((thickBins L b (1+h) l x j).card:ℝ) ≤ D*U l*√((2:ℝ)^m) :=
    hx.thickBins_contact hL hR hu hW hc Y he hy hb
      (h₀ l (mem_range.mp (mem_filter.mp hl).1))
  have ht' (l : ℕ) (hl : l ∈ A) : T ≤ U l := by
    have hl' := (mem_filter.mp hl).2.2.trans_le (ha l hl)
    exact (lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right hl' (sqrt_nonneg _)) hD.le).le
  obtain ⟨v,hv,hk,_,_⟩ := visit_polyline (x := fun i => x i/L) (fun i => Y (x i/L))
    (j := j) (fun i hi => (div_lt_div_iff_of_pos_right hL).mpr (hx.inc i hi))
  have ht'' := h₁ A (fun _ hl => (mem_filter.mp hl).2.1) ht' v _
    ((hv 0 1).mono le_rfl le_rfl (hx.stable_contact_energy hL hR hu hW hc Y he)) le_rfl
  have hh : ∑ l ∈ A, U l ≤ η*√((2:ℝ)^h) := by
    apply ht''
    intro l hl
    have hpos := (by positivity : 0 < D*T*√((2:ℝ)^m)).trans (mem_filter.mp hl).2.2
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    obtain ⟨hi,he'⟩ := mem_filter.mp hi
    have hij := mem_range.mp (mem_filter.mp hi).1
    refine ⟨x (i+1)/L,div_pos (((hx.site hij.le).2.1).trans_lt (hx.inc i hij)) hL,he',?_⟩
    simp only [VisitContact,hk _ hij,hy,sub_self,abs_zero,zero_le_one]
  refine (sum_le_sum ha).trans ?_
  rw [← sum_mul,← mul_sum,mul_right_comm]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

open OracleCount.Penalised.Local

theorem stable_regional_cost {q : ℝ} (hR : 0 < R) (hη : 0 < η) (hq : 0 < q) :
    ∃ T > (0:ℝ), ∀ {h m k : ℕ} {u L b : ℝ}, k < 2 → 0 < u → 0 < L → L ≤ R →
      width (1+h+m) ≤ b/L →
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 L (1/4) (linePath p) x j →
          regionalCost L b h k (T*√((2:ℝ)^m)) x j ≤ η*√((2:ℝ)^h*2^m) := by
  let D := 1+(2*(R^3/12+1/4)+2)
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨T,hT,h⟩ := regional_tail hD (div_pos hη hD) (half_pos hq)
  refine ⟨D*T,by positivity,?_⟩
  intro d m k u L b hk hu hL hLR hb
  let S := latticeSites 0 u
  let P := fun x j => η*√((2:ℝ)^d*2^m) < regionalCost L b d k (D*T*√((2:ℝ)^m)) x j
  have hs := sampleSites_finite 0 0 L hu
  refine ⟨{p | linePath p ∈ thickFail S L P},?_,?_⟩
  · obtain ⟨n,hn,hm,Ω,mo,μ,hμ,Z,W,E,hZ,hW,_,hE,hg⟩ := stable_width_coupling (d+m)
      (by positivity : 0 < (u/L)/2) (half_pos hq)
    rw [← Nat.add_assoc] at hm
    obtain ⟨F,hF,hf⟩ := h hn hk hm hZ
    have hw := hW.toIsPreBrownianReal
    rw [thickFail_law hs hL P hw]
    refine le_trans ?_ ((measureReal_union_le E F).trans
      ((add_le_add hE hF).trans_eq (add_halves q)))
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hg,hf,hw.eval_zero_ae_eq_zero] with ω hω hf' hz
    rintro ⟨x,j,hx,hx',hc⟩
    by_contra hbad
    obtain ⟨Y,hY,hY'⟩ := hω (fun he => hbad (Or.inl he))
    have ht := hf' (fun he => hbad (Or.inr he))
    have hh := hx.regional_cost hL hLR hu hz hc Y hY hY' hb hT ht
    change η*√((2:ℝ)^d*2^m) < _ at hx'
    apply hx'.not_ge
    refine hh.trans_eq ?_
    change D*√((2:ℝ)^m)*(η/D*√((2:ℝ)^d)) = _
    rw [sqrt_mul (by positivity)]
    field_simp
  · intro p hp x j hx
    refine le_of_not_gt fun h' => hp ⟨x,j,hx.1,h',?_⟩
    have hj : 0 < j := by
      by_contra! hj
      have he := hx.1.right
      rw [Nat.eq_zero_of_le_zero hj,hx.1.left] at he
      exact hL.ne he
    have hc := hx.chord_cost hs hj le_rfl
    rw [hx.1.left,hx.1.right] at hc
    linarith only [hc]

end OracleCount.GridCone
