module
public import GridCounts.StableTollBandBound
public import GridCounts.StableThick
public import GridCounts.StableTollPeakHeight
import Mathlib.Tactic

/-! # One price recovers almost all savings in the intermediate lengths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Both cutoffs can be chosen after the sample. The allowed short lengths
extend to a constant times inverse price. The long cutoff can start at
any prescribed positive fraction of the knot scale.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v P d e D M B : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N : ℕ} {I J : Finset ℕ}
variable {F : ℕ → ℕ → ℝ} {U : ℕ → ℝ} {L n : ℕ}
variable {R u t h ε q ρ η μ c L : ℝ}

theorem stable_toll_band (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∀ η > (0:ℝ), ∃ n : ℕ, 0 < n ∧
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ a : ℝ, 0 < a → a ≤ 1/8 → ∃ f < n,
      let h := a/2^f
      let S := latticeSites 0 u
      let v := linePrice u (2*h)
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) →
        ∀ K N : ℕ, 0 < K → K ≤ N → (K+1:ℝ)*(2*h) ≤ c → η*t ≤ (N:ℝ) →
          tollGain S 0 x (fee (linePath p) id w) j -
            tollBand j N (tollData S (linePath p) x w) K N ≤ ε*h*u := by
  have hq' : 0 < q/4 := by positivity
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨c,hc,hshort⟩ := stable_toll_short hR (by positivity : 0 < ε/(16*R)) hq'
  obtain ⟨B,hB,hcount⟩ := stable_negative_count hR hq'
  refine ⟨c,hc,?_⟩
  intro η hη
  let μ := min (η/2) (ε*η/(64*B))
  let ρ := ε*η/(8*(η+B))
  have hμ : 0 < μ := by unfold μ; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  let A := 8*B/μ
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨d,hd,hw⟩ := stable_thick hR hμ hq'
  obtain ⟨n,hn,hph⟩ := stable_toll_peak_height hR hA
    (by positivity : 0 < ρ*d/16) hq'
  refine ⟨n,hn,?_⟩
  filter_upwards [hshort,hcount,hw,hph,stable_large_scale.eventually_ge_atTop (1/μ),
    stable_large_scale.eventually_ge_atTop (4/ρ),self_mem_nhdsWithin]
    with u hshort hcount hw hph htμ htρ hu k hk hl hr a ha ha'
  change 0 < u at hu
  obtain ⟨f,hf,hf'⟩ := hph k hk hl hr a ha ha'
  refine ⟨f,hf,?_⟩
  intro h S v t
  have ht : 0 < t := by unfold t; positivity
  let L := (k:ℝ)*u
  have hL : 0 < L := zero_lt_one.trans_le hl
  let m := ⌈μ*t⌉₊
  have hm : μ*t ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 2*μ*t := by
    have h₁ : (m:ℝ) < μ*t+1 := Nat.ceil_lt_add_one (by positivity)
    have h₂ : 1 ≤ μ*t := (div_le_iff₀' hμ).mp htμ
    linarith only [h₁,h₂]
  obtain ⟨E,hE,he⟩ := hf'
  obtain ⟨F,hF,hf₁⟩ := hw k hk hl hr
  obtain ⟨G,hG,hg₁⟩ := hshort k hk hl hr
  obtain ⟨U,hU,hu₁⟩ := hcount k hk hr
  refine ⟨(E ∪ F) ∪ (G ∪ U),(measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hE hF))
    ((measureReal_union_le _ _).trans (add_le_add hG hU))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox w hw K N hK hKN hprice hN
  simp only [Set.mem_union,not_or] at hp
  have hs := sampleSites_finite 0 0 (u*k) hu
  have hz : turnNear S 0 (u*k) 0 (linePath p) x j :=
    ⟨hx,(hx.optimum_cost hs ox).trans_le (le_add_of_nonneg_right le_rfl)⟩
  have hwide (z : ℕ) (hz' : z+m ≤ j) : ∃ i, z ≤ i ∧ i < z+m ∧ d < x (i+1)-x i :=
    hf₁ p hp.1.2 hz hz' (by simpa [t] using hm)
  have hh : 0 < h := by unfold h; positivity
  have hha : h ≤ a := div_le_self ha.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hv : 0 < v := by unfold v linePrice; positivity
  change w = -v ∨ w = v at hw
  obtain ⟨β,hβ,hw',hwv⟩ : ∃ β, |β| = 2*h ∧ linePrice u β = w ∧ |w| = v := by
    rcases hw with rfl|rfl
    · refine ⟨-(2*h),by rw [abs_neg,abs_of_pos (by positivity : 0 < 2*h)],?_,by rw [abs_neg,abs_of_pos hv]⟩
      unfold v linePrice
      ring
    exact ⟨2*h,abs_of_pos (by positivity),rfl,abs_of_pos hv⟩
  have hw₁ : |w| *t = 2*h*u := by
    rw [hwv]
    simpa [v,t] using linePrice_window hu (2*h) 1 1
  have hsmall : tollShort S (linePath p) x j K w (ε/(16*R)*L*t) := by
    rw [← hw']
    exact hg₁ p hp.2.1 hx ox K β (by rwa [hβ])
  have hb := hu₁ p hp.2.2
  have hzero : BestPath S (fee (linePath p) id (linePrice u 0)) x j := by
    simpa only [linePrice,zero_mul] using ox
  have hj := (signed_cost hk hu rfl zero_lt_one (by simp : |(0:ℝ)| ≤ 0) hb hx hzero).1
  have hg := hx.toll_gain_bound ox hu hk rfl (show |β| < 1 by
    rw [hβ]; linarith only [hha,ha']) hb
  rw [hw',hβ] at hg
  have hv₁ : v*t = 2*h*u := hwv ▸ hw₁
  have hg' : tollGain S 0 x (fee (linePath p) id w) j ≤ A*v/8*m := by
    refine hg.trans ?_
    calc
      _ = A*v/8*(μ*t) := by
        rw [show A*v/8*(μ*t) = B*(v*t) by unfold A; field_simp,hv₁]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  have hv' : w ≤ ρ*h*u/2 := by
    have hwv' : w ≤ v := (le_abs_self w).trans_eq hwv
    refine hwv'.trans ?_
    apply le_of_mul_le_mul_right _ ht
    rw [hv₁]
    have h₀ : 4 ≤ ρ*t := (div_le_iff₀' hρ).mp htρ
    linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ h*u by positivity)]
  let H := √(ρ*d/16*h*u)
  have hH : 16*H^2 ≤ ρ*h*u*d := by
    rw [show H^2 = ρ*d/16*h*u from Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  have htrim : tollTrim j N m (tollData S (linePath p) x w)
      (tollGain S 0 x (fee (linePath p) id w)) (ρ*h*u) := by
    refine hx.toll_trim ox hs (by positivity) hv' hH (by positivity) hg' hwide ?_ N
    intro i b hpk y n hy oy z hzz
    exact Real.le_sqrt_of_sq_le (by
      rw [sq_abs]
      exact he p hp.1.1 hx ox hw hpk hy oy z hzz)
  have hmN : m ≤ N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    have hμ' : μ ≤ η/2 := min_le_left ..
    linarith only [hm',hN,mul_le_mul_of_nonneg_right hμ' ht.le]
  refine (hx.toll_band_loss htrim hsmall hmN hK hKN (by positivity) hs).trans ?_
  have htop := toll_band_budget ht hB hη hε hh hu hj hN hm'
    (min_le_right ..) hg (show ρ = _ from rfl)
  have hbot : 4*(ε/(16*R)*L*t*|w|) ≤ ε*h*u/2 := by
    calc
      _ = 4*(ε/(16*R)*L*(|w| *t)) := by ring
      _ ≤ 4*(ε/(16*R)*R*(|w| *t)) := by gcongr
      _ = _ := by rw [hw₁]; field_simp; ring
  exact (add_le_add htop hbot).trans_eq (add_halves _)

end OracleCount.GridCone
