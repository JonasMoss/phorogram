module
public import GridCounts.PriceHit
import Mathlib.Tactic

/-! # The stationary lattice intensity and hypothesis (J)

For oracle/notes/ratio-one-general.md §§1 and 3, (3.2).
The measurable test agrees with membership in the almost surely
unique infinite optimizer. Its law is the same at every site.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {a u price z β : ℝ} {p : Path × Path} {K : Set ℝ}

theorem stableHit_iff (hu : 0 < u) (hz : z ∈ latticeSites a u)
    (hs : manySites (linePath p) a u)
    (hf : uniqueFirst (latticeSites a u) (fee (linePath p) id price))
    (hp : price ∈ Icc (-(u/10^13)) (1/10^26))
    (hk : optimalLine (latticeSites a u) (fee (linePath p) id price) K) :
    priceTrace z p ∈ stableHit u price ↔ z ∈ K := by
  obtain ⟨m,hm⟩ := exists_nat_gt |z|
  obtain ⟨d,hd,⟨r,_,hr,hR⟩,l,_,hl,hL⟩ := hs m
  have hd' := zero_lt_one.trans_le hd
  have hzl : l < z := by linarith [hl.2,(abs_lt.mp hm).1]
  have hzr : z < r := (abs_lt.mp hm).2.trans_le hr.1
  obtain ⟨y,k,hyl,hyr,hy,hey⟩ := hk.2.2 l (hL.mem_line hd' hp.1 hp.2 hk)
    r (hR.mem_line hd' hp.1 hp.2 hk) (hzl.trans hzr)
  have hev : ∀ᶠ i : ℕ in atTop, priceTrace z p ∈ centreHit u price i ↔ z ∈ K := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hu
    filter_upwards [ht.eventually_ge_atTop (m+d+|z|),eventually_gt_atTop 0] with i hi hi'
    have hleft : z-u*i ≤ -(m:ℝ)-d := by linarith [le_abs_self z]
    have hright : m+d ≤ z+u*i := by linarith [neg_le_abs z]
    have hx {x : ℕ → ℝ} {n : ℕ} (h : BestPath (latticeSites a u) (fee (linePath p) id price) x n)
        (h0 : x 0 = z-u*i) (hn : x n = z+u*i) : z ∈ x '' Iic n ↔ z ∈ K := by
      obtain ⟨j,_,hj,he⟩ := hL hp.1 hp.2 (Or.inl h) (by linarith) (by linarith)
      obtain ⟨b,_,hb,he'⟩ := hR hp.1 hp.2 (Or.inl h) (by linarith) (by linarith)
      obtain ⟨v,q,hvl,hvr,hv,hev⟩ := h.restrict_set ⟨j,hj.le,he⟩ ⟨b,hb.le,he'⟩ (hzl.trans hzr)
      have eq := hev.trans ((hf.knots hv hy (hvl.trans hyl.symm) (hvr.trans hyr.symm)).trans hey.symm)
      have hmem : z ∈ Icc l r := ⟨hzl.le,hzr.le⟩
      simpa only [mem_inter_iff,hmem,and_true] using Set.ext_iff.mp eq z
    rw [priceTrace_centreHit,latticeSites_eq_of_mem hz]
    constructor
    · rintro ⟨x,n,h,h0,hn,hm⟩
      exact (hx h h0 hn).mp hm
    · intro hzk
      have l' : z-u*i ∈ latticeSites a u := by
        rw [← latticeSites_eq_of_mem hz]
        exact ⟨-(i:ℤ),by push_cast; ring⟩
      have r' : z+u*i ∈ latticeSites a u := by
        rw [← latticeSites_eq_of_mem hz]
        exact ⟨(i:ℤ),by simp⟩
      obtain ⟨x,n,h0,hn,h⟩ := lattice_best_path (fee (linePath p) id price) hu l' r'
        (by linarith [show 0 < u*i by positivity])
      exact ⟨x,n,h,h0,hn,(hx h h0 hn).mpr hzk⟩
  exact ⟨fun h => (hev.and h).exists.elim fun _ hi => hi.1.mp hi.2,
    fun h => hev.mono fun _ hi => hi.mpr h⟩

def linePrice (u β : ℝ) := β*(u^3)^((2:ℝ)/5)

def priceKnot (u β z : ℝ) : Set (Path × Path) :=
  priceTrace z ⁻¹' stableHit u (linePrice u β)

theorem measurableSet_priceKnot (hu : 0 < u) (β z : ℝ) : MeasurableSet (priceKnot u β z) :=
  (measurableSet_stableHit hu _).preimage (measurable_priceTrace _)

/-- Site probability in the lattice model of §1, with mesh u = θ^(1/3). -/
def latticePsi (θ β : ℝ) := lineLaw.real (priceKnot (θ^((1:ℝ)/3)) β 0)

theorem priceKnot_prob (hu : 0 < u) (β z : ℝ) :
    lineLaw.real (priceKnot u β z) = latticePsi (u^3) β := by
  have hr : (u^3)^((1:ℝ)/3) = u := by
    rw [← rpow_natCast_mul hu.le]
    norm_num
  unfold latticePsi priceKnot
  rw [hr,← map_measureReal_apply (measurable_priceTrace z) (measurableSet_stableHit hu _),
    priceTrace_law z 0,map_measureReal_apply (measurable_priceTrace 0) (measurableSet_stableHit hu _)]

def priceKnots (a u β : ℝ) (p : Path × Path) :=
  {z ∈ latticeSites a u | p ∈ priceKnot u β z}

theorem priceKnots_optimal (b : ℝ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ a β : ℝ, |β| ≤ b →
      ∀ᵐ p ∂lineLaw, optimalLine (latticeSites a u) (fee (linePath p) id (linePrice u β))
        (priceKnots a u β p) := by
  obtain ⟨_,c,u₀,_,hc,hu₀,h⟩ := wiener_line_rate
  obtain ⟨v,hv,hp⟩ := lattice_prices b
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (lt_min hu₀ hv)] with u hu hlow a β hβ
  have hp' := hp hu (hlow.2.le.trans (min_le_right _ _)) hβ
  have hm := manySites_ae (Y := linePath) (a := a) (u := u) hc
    (fun L d => h a u L d hu (hlow.2.le.trans (min_le_left _ _)))
  have hs : (latticeSites a u).Countable := countable_range _
  filter_upwards [hm,uniqueFirst_ae hs (linePrice u β)] with p hsites hfirst
  obtain ⟨K,hK⟩ := hsites.exists_optimal hu hp'.1 hp'.2
  have he : priceKnots a u β p = K := by
    ext z
    constructor
    · exact fun hz => (stableHit_iff hu hz.1 hsites hfirst hp' hK).mp hz.2
    · intro hz
      obtain ⟨r,hr,he⟩ := hK.2.1 (z+1)
      obtain ⟨x,n,h0,_,hx,_⟩ := hK.2.2 z hz r hr (by linarith)
      have hs' : z ∈ latticeSites a u := h0 ▸ hx.mem 0 (Nat.zero_le n)
      exact ⟨hs',(stableHit_iff hu hs' hsites hfirst hp' hK).mpr hz⟩
  rw [he]
  exact hK

/-- Hypothesis (J) written with successive positive tolerances. The
threshold for θ may depend on h. No uniformity in h is assumed. -/
def NoJump : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ θ : ℝ in 𝓝[>] 0,
    θ^(-(4:ℝ)/15) * (latticePsi θ (-h) - latticePsi θ h) ≤ ε

end OracleCount.GridCone
