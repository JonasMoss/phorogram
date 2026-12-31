module
public import PriceSides.BelowTile
public import Penalised.FastRawSetup
import Mathlib.Tactic

/-! The tile comparisons far below the critical price, on every phase of a lattice inside one slope. -/
noncomputable section
@[expose] public section
namespace OracleCount.PriceSides
open Real Set Filter Topology MeasureTheory Penalised Penalised.Extreme Penalised.Extreme.Fast
open ScanSampleRate GeneralPilot HaarRisk EventMeas ScanPooled ScanBlocks
variable {N : ℕ → ℕ} {V Y W x : ℕ → ℝ} {f F r : ℝ → ℝ} {p q α b U s T M β R η τ d : ℝ}

section Site
open EventApply EventTile RawSite
theorem site_lower (reg : Regime atTop N V Y W)
    (hx : Tendsto x atTop atBot) (hz : Tendsto (fun i => x i / V i) atTop (𝓝 0))
    (hfl : ∀ᶠ i in atTop, -(5/3)*log (V i) ≤ x i)
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (hη : 0 < η)
    (ht : 0 < τ) (hd : 0 < d) :
    ∃ B, 1 ≤ B ∧ ∃ P > (0:ℝ), ∀ K : ℝ, 0 ≤ K → ∃ D > (0:ℝ), ∃ C > (0:ℝ),
    ∀ a : ℝ, 0 ≤ a → a < 1 → ∀ᶠ i in atTop, ∀ {p q y σ ρ : ℝ} {F : ℝ → ℝ}, 0 ≤ p → q ≤ 1 → q-p ≤ K*Y i →
      ShapeSeparation.Steep (ext f) p q s →
      ShapeSpacing.Smooth (ext f) F p q y b T M β →
      ScanActual.Smooth f F y (Y i) τ σ b U M (3*R) β →
      10*η ≤ ρ → ρ ≤ R → (F y)^2/ext f y*ρ^3 = 6 → 10*τ ≤ ρ → d ≤ ρ/2 →
      p ≤ y-32*(B*Y i) → y+Y i*τ+32*(B*Y i) ≤ q →
      p ≤ y-(P+η)*Y i → y+τ*Y i+(P+η)*Y i ≤ q →
      p ≤ y-(3*R)*Y i → y+(3*R)*Y i ≤ q →
      Geometry f (N i) (W i) y (Y i) τ ρ α (ScanBlocks.threshold (V i) (x i) 0)
        (V i) η p q b U C ∧
      ∀ fit : (Fin (N i) → ℝ) → Bins, Observable fit (data f (N i)) →
      (∀ᵐ X ∂data f (N i),
        NearMax (W i) 1 (criterion α (ScanBlocks.threshold (V i) (x i) 0) X) (fit X)) →
      ∀ {ι : Type} [Fintype ι] {o : ι → ℝ}, Packing τ (V i) o →
        Bounds (data f (N i)) fit (W i) y (Y i) τ (V i) (x i) α (1*b^α) (-(x i)) a 1 D o ∧
        Bounds (data f (N i)) fit (W i) y (Y i) τ (V i) (x i) α (1*b^α) (x i) 0 1 D o := by
  obtain ⟨B₁,hB₁,P₁,hP₁,hsharp⟩ :=
    tile_lower reg hx hz hfl ha hb hu hs hf hfu hT hM hβ hR hη ht hd
  obtain ⟨hprice,hwin⟩ := below_prices reg hz hfl
  obtain ⟨B₂,_,P₂,_,hgeo⟩ :=
    OuterUniform.uniform reg hprice ha hb hu hs hf.dens hfu hT hM hβ hR hη
  refine ⟨max B₁ B₂,hB₁.trans (le_max_left ..),max P₁ P₂,hP₁.trans_le (le_max_left ..),fun K hK => ?_⟩
  obtain ⟨D,hD,hbound⟩ := hsharp K hK
  obtain ⟨δ,_,C,hC,Q,hsite⟩ := hgeo K hK
  refine ⟨D,hD,C,hC,fun a ha0 ha1 => ?_⟩
  filter_upwards [hsite,hbound a ha0 ha1,hwin,reg.pos] with i hg he hz' hi p q y σ ρ F
    hp hq hk hst sm st hη' hρ heq ht' hdd hl₁ hr₁ hl₂ hr₂ hl₃ hr₃
  have left {A : ℝ} (h : A ≤ max B₁ B₂) : p ≤ y-32*(A*Y i) :=
    hl₁.trans (by gcongr)
  have right {A : ℝ} (h : A ≤ max B₁ B₂) : y+Y i*τ+32*(A*Y i) ≤ q :=
    le_trans (by gcongr) hr₁
  have before {A : ℝ} (h : A ≤ max P₁ P₂) : p ≤ y-(A+η)*Y i :=
    hl₂.trans (by gcongr)
  have after {A : ℝ} (h : A ≤ max P₁ P₂) : y+τ*Y i+(A+η)*Y i ≤ q :=
    le_trans (by gcongr) hr₂
  refine ⟨?_,he hp hq hk hst sm st hη' hρ heq ht' hdd
    (left (le_max_left ..)) (right (le_max_left ..)) (before (le_max_left ..))
    (after (le_max_left ..)) hl₃ hr₃⟩
  obtain ⟨E,hE,hμ,hgood⟩ := hg p q hp (sm.base.1.trans sm.base.2) hq hk hst sm.lip
  rw [hf.law_ext] at hμ
  exact ⟨δ,B₂,Q,P₂,E,hE,hμ,fun X hX _ hfit =>
    hgood X hX hz' le_rfl hfit sm hη' hρ heq ht.le ht'
      (left (le_max_right ..)) (right (le_max_right ..)) (before (le_max_right ..))
      (after (le_max_right ..))⟩

end Site

section Setup
open EventCoeff RawLattice EventPhase RawSmooth
theorem setup_lower (reg : Regime atTop N V Y W)
    (hx : Tendsto x atTop atBot) (hz : Tendsto (fun i => x i / V i) atTop (𝓝 0))
    (hfl : ∀ᶠ i in atTop, -(5/3)*log (V i) ≤ x i)
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (hη : η ∈ Ioc (0:ℝ) 1)
    (ht : τ ∈ Ioc (0:ℝ) 1)
    (piece : Piece f F p q b U s T M β)
    (hr : ∀ y ∈ Icc p q, 10*η ≤ r y ∧ 10*τ ≤ r y ∧ r y ≤ R ∧
      (F y)^2/ext f y*(r y)^3 = 6) :
    ∃ B > (0:ℝ), ∃ D > (0:ℝ), ∃ C > (0:ℝ), ∃ K > (0:ℝ),
    ∀ a : ℝ, 0 ≤ a → a < 1 → ∀ᶠ i in atTop, ∀ fit : (Fin (N i) → ℝ) → Bins, Observable fit (data f (N i)) →
      (∀ᵐ X ∂data f (N i),
        NearMax (W i) 1 (criterion α (ScanBlocks.threshold (V i) (x i) 0) X) (fit X)) →
      ∀ t, RawTransfer.Input (data f (N i)) fit (ext f) (W i) (Y i) τ (V i) p q B α
          (x i) t (1*b^α) (-(x i)) D C b T (K/(N i:ℝ)^2) (K/(Y i*V i^6)) 1 (fun _ => a) (fun _ => 1) ∧
        RawTransfer.Input (data f (N i)) fit (ext f) (W i) (Y i) τ (V i) p q B α
          (x i) t (1*b^α) (x i) D C b T (K/(N i:ℝ)^2) (K/(Y i*V i^6)) 1 (fun _ => 0) (fun _ => 1) := by
  obtain ⟨B,hB,P,hP,hsites⟩ := site_lower reg hx hz hfl ha hb hu hs hf hfu hT hM hβ
    hR hη.1 ht.1 ht.1
  have hBp := zero_lt_one.trans_le hB
  have hηp := hη.1
  have hτp := ht.1
  let A := 32*B + (P+η) + 3*R
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨D,hD,C,hC,hsite⟩ := hsites (2*A+τ) (by positivity)
  obtain ⟨K,hK,hpack⟩ := RawSparse.uniform_data reg hf hfu hb hu ha τ (T*τ) ht.1.le 2 5 ℤ
  obtain ⟨_,hprice⟩ := below_prices reg hz hfl
  refine ⟨A+1,by positivity,D,hD,C,hC,K,hK,fun a ha0 ha1' => ?_⟩
  filter_upwards [reg.pos,reg.level.eventually (eventually_ge_atTop 1),hsite a ha0 ha1',hpack,hprice,
    ScanMargin.margin_positive reg.level] with i hh hL hsite' hp hz' hm fit obs hfit t
  let y := origin (Y i) τ t
  let J := eligible (Y i) τ t p q (A+1)
  have hy (k) (hk : k ∈ J) : y k ∈ Icc p q :=
    (mem_eligible.mp hk).2.tile hh (by positivity)
      (left_mem_Icc.mpr (le_add_of_nonneg_right (mul_pos hh hτp).le))
  have htile := RawClip.tiles hh hτp piece.left piece.right
    (ht.2.trans (one_le_pow₀ hL (n := 3))) hT piece.lip t
  have hV := zero_lt_one.trans_le hL
  have price := show ScanBlocks.threshold (V i) (x i) 0 ∈ Icc (98/100*V i) (2*V i) from
    ⟨by linarith only [hz'.1,hV],hz'.2⟩
  have ht₀ (k) (hk : k ∈ J) :
      (∃ E : Set (Fin (N i) → ℝ), (data f (N i)).real E ≤ C/(V i)^6 ∧
        ∀ᵐ X ∂data f (N i), X ∉ E →
          RawSite.Good X (fit X) (W i) (y k) (Y i) τ (V i) α (ScanBlocks.threshold (V i) (x i) 0)) ∧
      EventTile.Bounds (data f (N i)) fit (W i) (y k) (Y i) τ (V i) (x i) α (1*b^α) (-(x i)) a 1 D (EventGrid.origin τ (V i)) ∧
      EventTile.Bounds (data f (N i)) fit (W i) (y k) (Y i) τ (V i) (x i) α (1*b^α) (x i) 0 1 D (EventGrid.origin τ (V i)) := by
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
  have hδ : 0 < 1*b^α := by positivity
  exact ⟨⟨hp,htile,price,obs,hfit,hh,hτp,by positivity,hb,hV,hm,hδ,hD.le,hC.le,zero_le_one,
      fun k _ => ⟨ha0,ha1'.le⟩,fun k _ => ⟨zero_le_one,le_rfl⟩,fun k hk => (ht₀ k hk).1,
      fun k hk => (ht₀ k hk).2.1⟩,
    ⟨hp,htile,price,obs,hfit,hh,hτp,by positivity,hb,hV,hm,hδ,hD.le,hC.le,zero_le_one,
      fun k _ => ⟨le_rfl,zero_le_one⟩,fun k _ => ⟨zero_le_one,le_rfl⟩,fun k hk => (ht₀ k hk).1,
      fun k hk => (ht₀ k hk).2.2⟩⟩

end Setup

end OracleCount.PriceSides
