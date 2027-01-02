module
public import Penalised.FastRawSmooth
public import Penalised.FastRawBracket
import Mathlib.Tactic

/-! Instantiate the joint event and geometry bounds for every phase
of a physical lattice inside one slope. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawSetup
open Real Set Filter Topology MeasureTheory ScanSampleRate GeneralPilot HaarRisk
open EventMeas ScanPooled ScanBlocks EventCoeff RawLattice EventPhase RawSmooth

variable {N : ℕ → ℕ} {V Y W x : ℕ → ℝ} {f F r : ℝ → ℝ}
  {p q α b U s T M β R η τ γ tol : ℝ}

def ceiling (R : ℝ) := kappa R + 6*cStar

theorem uniform (reg : Regime atTop N V Y W)
    (hx : Tendsto x atTop atTop) (hz : Tendsto (fun i => x i / V i) atTop (𝓝 0))
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (hη : η ∈ Ioc (0:ℝ) 1)
    (ht : τ ∈ Ioc (0:ℝ) 1) (htol : 0 < tol) (hγ : tol < γ)
    (piece : Piece f F p q b U s T M β)
    (hr : ∀ y ∈ Icc p q, 10*η ≤ r y ∧ 10*τ ≤ r y ∧ r y ≤ R ∧
      (F y)^2/ext f y*(r y)^3 = 6) :
    ∃ B > (0:ℝ), ∃ D > (0:ℝ), ∃ C > (0:ℝ), ∃ K > (0:ℝ),
    ∀ᶠ i in atTop, ∀ fit : (Fin (N i) → ℝ) → Bins, Observable fit (data f (N i)) →
      (∀ᵐ X ∂data f (N i),
        NearMax (W i) 1 (criterion α (ScanBlocks.threshold (V i) (x i) 0) X) (fit X)) →
      ∀ t, RawTransfer.Input (data f (N i)) fit (ext f) (W i) (Y i) τ (V i) p q B α
        (x i) t (tol*b^α) γ D C b T (K/(N i:ℝ)^2) (K/(Y i*V i^6)) (ceiling R)
        (fun k => RawBracket.a₁ r η (origin (Y i) τ t k))
        (fun k => RawBracket.a₂ r η (origin (Y i) τ t k)) := by
  obtain ⟨B,hB,P,hP,hsites⟩ := RawSite.uniform reg hx hz ha hb hu hs hf hfu hT hM hβ
    hR hη.1 ht.1 ht.1 htol hγ
  have hBp := zero_lt_one.trans_le hB
  have hηp := hη.1
  have hτp := ht.1
  let A := 32*B + (P+η) + 3*R
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨D,hD,C,hC,hsite⟩ := hsites (2*A+τ) (by positivity)
  obtain ⟨K,hK,hpack⟩ := RawSparse.uniform_data reg hf hfu hb hu ha τ (T*τ) ht.1.le 2 5 ℤ
  obtain ⟨_,hprice⟩ := OuterJoint.prices reg hz (hx.eventually (eventually_ge_atTop 0))
  refine ⟨A+1,by positivity,D,hD,C,hC,K,hK,?_⟩
  filter_upwards [reg.pos,reg.level.eventually (eventually_ge_atTop 1),hsite,hpack,hprice,
    ScanMargin.margin_positive reg.level] with i hh hL hsite' hp hz' hm fit obs hfit t
  let y := origin (Y i) τ t
  let J := eligible (Y i) τ t p q (A+1)
  have hy (k) (hk : k ∈ J) : y k ∈ Icc p q :=
    (mem_eligible.mp hk).2.tile hh (by positivity)
      (left_mem_Icc.mpr (le_add_of_nonneg_right (mul_pos hh hτp).le))
  have hc (k) (hk : k ∈ J) :=
    RawBracket.coefficients (hr _ (hy k hk)).2.2.1 (Ioc_subset_Icc_self hη) (hr _ (hy k hk)).1
  have htile := RawClip.tiles hh hτp piece.left piece.right
    (ht.2.trans (one_le_pow₀ hL (n := 3))) hT piece.lip t
  have hV := zero_lt_one.trans_le hL
  have hcap := add_nonneg (RawBracket.kappa_nonneg hR.le)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) star_pos.le)
  have price := show ScanBlocks.threshold (V i) (x i) 0 ∈ Icc (98/100*V i) (2*V i) from
    ⟨by linarith only [hz'.1,hV],hz'.2⟩
  have ht₀ (k) (hk : k ∈ J) :
      (∃ E : Set (Fin (N i) → ℝ), (data f (N i)).real E ≤ C/(V i)^6 ∧
        ∀ᵐ X ∂data f (N i), X ∉ E →
          RawSite.Good X (fit X) (W i) (y k) (Y i) τ (V i) α (ScanBlocks.threshold (V i) (x i) 0)) ∧
      EventTile.Bounds (data f (N i)) fit (W i) (y k) (Y i) τ (V i) (x i) α (tol*b^α) γ
        (RawBracket.a₁ r η (y k)) (RawBracket.a₂ r η (y k)) D (EventGrid.origin τ (V i)) := by
    let l := y k - A * Y i
    let u := y k + Y i*τ + A*Y i
    have hk' := (mem_eligible.mp hk).2
    have hl : p < l := by unfold l y; linarith only [hk'.1,hh]
    have hr' : u < q := by unfold u y; linarith only [hk'.2,hh]
    have ha₁ := mul_le_mul_of_nonneg_right (show 3*R ≤ A by unfold A; linarith) hh.le
    have ha₂ := mul_le_mul_of_nonneg_right (show 32*B ≤ A by unfold A; linarith) hh.le
    have ha₃ := mul_le_mul_of_nonneg_right (show P+η ≤ A by unfold A; linarith) hh.le
    have hl' : l ≤ y k-3*R*Y i := sub_le_sub_left ha₁ _
    have hu' : y k+Y i*τ+3*R*Y i ≤ u := add_le_add_right ha₁ _
    obtain ⟨hst,sm,σ,st⟩ := piece.localize hb hβ hh hτp ht.2 hl hr' hl' hu' hR
    obtain ⟨hrη,hrτ,hrR,heq⟩ := hr _ (hy k hk)
    obtain ⟨hgeo,hbound⟩ := hsite' (piece.left.trans hl.le) (hr'.le.trans piece.right)
      (by unfold u l; linarith only) hst sm st hrη hrR heq hrτ
      (by linarith only [hrτ,hτp]) (by unfold l; linarith only [ha₂])
      (by unfold u; linarith only [ha₂]) (by unfold l; linarith only [ha₃])
      (by unfold u; linarith only [ha₃]) hl' (by linarith only [hu',mul_pos hh hτp])
    obtain ⟨E,_,he,hg⟩ := hgeo.fit hfit
    exact ⟨⟨E,he,hg⟩,hbound fit obs hfit (EventGrid.packing ht.1.le hV)⟩
  exact ⟨hp,htile,price,obs,hfit,hh,hτp,by positivity,hb,hV,hm,by positivity,hD.le,hC.le,hcap,
    fun k hk => (hc k hk).1,fun k hk => (hc k hk).2,fun k hk => (ht₀ k hk).1,
    fun k hk => (ht₀ k hk).2⟩

end OracleCount.Penalised.Extreme.Fast.RawSetup
