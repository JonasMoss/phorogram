module

public import PilotLower.Few
public import GridH1.StripEvent

/-! # Many good windows, for all pilots at once

The probabilistic part of `strip_spot` of `GridH1`. With high probability there are at least c n^(1/3)
disjoint blocks on which the empirical process behaves as wanted. The statement does not mention a
fit, so the event serves every pilot. A second exceptional set O' of small measure is allowed. It is
fixed before the sample, and the constants do not depend on it. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotLower
open SharpRisk GridH1 PilotFine
variable {f g : ℝ → ℝ}

/-- The constants of the blocks. They are fixed before n, G and the pilot. -/
structure Setup (f g : ℝ → ℝ) (a lo hi A B A₀ L d ρ γ V κ₀ η β δ c₀ : ℝ) (O : Set ℝ) : Prop where
  spot : Spot f lo hi A B
  calm : Calm g a A B O
  meas : MeasurableSet O
  par : Par a lo hi (A₀+130) L d ρ γ V κ₀ (η/2/4)
  hκ₀ : 0 ≤ κ₀
  wide : Wide a hi (A₀+130+2) (L/2)
  two : 2 ≤ L
  hiL : hi ≤ L
  hV : V = 2*(2*a^2*((8*L+2)/lo) + 2)
  hA₀ : 0 ≤ A₀
  hβ : 0 < β
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hc₀ : 0 < c₀
  inside : ∀ (n : ℕ) (X : Fin n → ℝ) (P : Bins), FreePartition P → lossOf f X P < c₀ →
    ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B

/-- The window at p is good for the sample X. -/
structure GoodAt (f g : ℝ → ℝ) (a lo hi A B A₀ L d γ η β δ : ℝ) (O : Set ℝ) (T R : ℝ) {n : ℕ}
    (G : ℕ) (X : Fin n → ℝ) (p : ℝ) : Prop where
  left : T*prim f (A+(B-A)/4) ≤ p-4*L
  right : p+2*d+4*L ≤ T*prim f (B-(B-A)/4)
  keep : Keep f g a A B hi O T L d δ p
  block : LocalBlock n T A₀ L d (γ/4) η β R p (times f X)
  core : CoreOff n T p d η β (badTimes f T A B O p d (T*lo/(d*G))) (times f X)

/-- A sample with at least N disjoint good windows and a cheap partition on the grid. -/
structure GoodSample (f g : ℝ → ℝ) (a lo hi A B A₀ L d γ η β δ c₀ : ℝ) (O : Set ℝ) (T N : ℝ) {n : ℕ}
    (G : ℕ) (X : Fin n → ℝ) : Prop where
  reg : Reg f X
  cheap : ∃ C, PartitionOn (OnGrid G) C ∧ lossOf f X C < c₀/8
  windows : ∃ (R : ℝ) (s : Finset ℝ), (∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      |batchZ n T (times f X) s - batchZ n T (times f X) t| ≤ R) ∧ N ≤ (s.card:ℝ) ∧
    (∀ p ∈ s, GoodAt f g a lo hi A B A₀ L d γ η β δ O T R G X p) ∧
    (s : Set ℝ).PairwiseDisjoint (fun p => Ioc p (p+d))

/-- A cheap partition on the grid exists with high probability. -/
theorem cheap_sample (hD : Dens f g) {c₀ : ℝ} (hc₀ : 0 < c₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 2*(n:ℝ)^(1/3:ℝ) ≤ G → 0 < G → ∃ E : Set (Fin n → ℝ),
      MeasurableSet E ∧ (iidLaw (densLaw f) n).real Eᶜ ≤ δ ∧
      ∀ X ∈ E, ∃ C, PartitionOn (OnGrid G) C ∧ lossOf f X C < c₀ := by
  filter_upwards [cheap_event hD hc₀ hδ] with n h G hG hG0
  obtain ⟨E, h1, h2, h3⟩ := h G hG
  refine ⟨E, h1, h2, fun X hX => ?_⟩
  obtain ⟨C, hC⟩ := gridFit_exists f X hG0
  exact ⟨C, hC.1, h3 X hX C hC⟩

set_option maxHeartbeats 1600000 in
theorem good_windows (hD : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ (a lo hi A B A₀ L d ρ γ V κ₀ η β δ c₀ : ℝ) (O : Set ℝ) (c D ω : ℝ), a ≠ 0 ∧ 0 < A ∧ B < 1 ∧
      Setup f g a lo hi A B A₀ L d ρ γ V κ₀ η β δ c₀ O ∧ 0 < c ∧ 1 ≤ D ∧ 0 < ω ∧
      ∀ δ' > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G →
      ∀ O' : Set ℝ, MeasurableSet O' → volume.real (O' ∩ Icc A B) ≤ ω →
      ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (iidLaw (densLaw f) n).real Eᶜ ≤ δ' ∧ ∀ X ∈ E,
        GoodSample f g a lo hi A B A₀ L d γ η β δ c₀ (O ∪ O') ((n:ℝ)^(1/3:ℝ))
          (c*(n:ℝ)^(1/3:ℝ)) G X := by
  obtain ⟨a, lo, hi, ha, hlo, hhi1, hspot⟩ := inner_spot hD hne
  have hhi : 0 < hi := by linarith
  obtain ⟨A₀, η, β, δ₁, hA₀, hη, hβ, hδ₁, hblock⟩ := block_off
  obtain ⟨L₁, hw₁, hL₁⟩ := exists_wide (H := A₀+130+2) ha hhi1 (by linarith)
  have hL11 := hw₁.one
  let L := 2*L₁
  have hL : 0 < L := by unfold L; linarith
  let V := 2*(2*a^2*((8*L+2)/lo) + 2)
  have hV : 0 ≤ V := by positivity
  have hhiL : hi ≤ L := by unfold L; linarith
  obtain ⟨d, ρ, γ, κ₀, hpar, hκ₀⟩ := exists_par (V := V) (H := A₀+130) (L := L)
    (wide_mono hw₁ (by linarith) (by linarith) (by unfold L; linarith)) hlo
    hhiL (by positivity : 0 < η/2/4) hV
  have hd := hpar.hd
  have hγ := hpar.hγ
  obtain ⟨q₀, N₀, hq₀, hlaw⟩ := hblock L d (γ/4) hL hd hpar.hd1 (by positivity)
  let q := min q₀ 1
  let δ := min δ₁ 1
  have hq : 0 < q := lt_min hq₀ one_pos
  have hδ : 0 < δ := lt_min hδ₁ one_pos
  let W := 2*(8*L+2*(8*L+2*d))
  have hW : 0 < W := by positivity
  obtain ⟨A, B, c₀, O, ⟨hA0, hB1⟩, sp, hO, hcalm, hc₀, hins, hdisc⟩ := hspot (hi/(δ*d)) (q/(256*W))
    (by positivity) (by positivity)
  let σ := prim f (B-(B-A)/4) - prim f (A+(B-A)/4)
  have hAB := sp.lt
  have hσ : 0 < σ := by
    have h1 := hD.prim_lt (show A+(B-A)/4 < B-(B-A)/4 by linarith)
      (.inl (sp.fpos ⟨by linarith, by linarith⟩))
    unfold σ; linarith
  let ω := q/(256*W)*σ/(hi/(δ*d))
  have hω : 0 < ω := by positivity
  obtain ⟨C, hC, hfail⟩ := failure_transfer
  have hC0 : 0 < C := by linarith
  have := hD.prob
  refine ⟨a, lo, hi, A, B, A₀, L, d, ρ, γ, V, κ₀, η, β, δ, c₀, O, q*σ/(128*W), 2, ω, ha, hA0, hB1,
    ⟨sp, hcalm, hO, hpar, hκ₀.le, by unfold L; rwa [mul_div_cancel_left₀ _ two_ne_zero],
      by unfold L; linarith, hhiL, rfl, hA₀, hβ, hδ, min_le_right _ _, hc₀, hins⟩, by positivity,
      by norm_num, hω, fun δ' hδ' => ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [pack_scale_sub hW hq hC0 (half_pos hδ') hσ, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop N₀, cheap_sample hD (show 0 < c₀/8 by positivity) (half_pos hδ'),
    eventually_gt_atTop 0]
    with n hs hT1 hTN hch hn0 G hG O' hO' hOω
  obtain ⟨m, hm, h1, h2, h3, h4⟩ := hs
  obtain ⟨-, hn, -⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ) with hTdef
  have hT : 0 < T := by linarith
  have hG' : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hG
  have hG0 : 0 < G := by exact_mod_cast hG'
  obtain ⟨E₀, hE₀, hp₀, hE₀'⟩ := hch G hG hG0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hU : MeasurableSet (O ∪ O') := hO.union hO'
  let R := W*(m:ℝ)^3/4
  have hR : 0 < R := by positivity
  let u := T*prim f (A+(B-A)/4)
  have hu0 : 0 ≤ u := mul_nonneg hT.le (by
    have := hD.mono (show 0 ≤ A+(B-A)/4 by linarith [sp.left]); rwa [prim_zero] at this)
  have huS : u + σ*T = T*prim f (B-(B-A)/4) := by unfold u σ; ring
  have huT : u + σ*T ≤ T := by
    rw [huS]
    have := hD.mono (show B-(B-A)/4 ≤ 1 by linarith [sp.right])
    rw [hD.prim_one] at this
    nlinarith
  have hAu := mul_le_mul_of_nonneg_left (hD.mono (show A ≤ A+(B-A)/4 by linarith)) hT.le
  have hBu := mul_le_mul_of_nonneg_left (hD.mono (show B-(B-A)/4 ≤ B by linarith)) hT.le
  have hdisc' : hi/(δ*d)*volume.real ((O ∪ O') ∩ Icc A B) + ∫ x in A..B, (g x - a)^2 ≤
      q/(128*W)*σ := by
    have g1 : volume.real ((O ∪ O') ∩ Icc A B) ≤
        volume.real (O ∩ Icc A B) + volume.real (O' ∩ Icc A B) := by
      rw [union_inter_distrib_right]; exact measureReal_union_le _ _
    have g2 : hi/(δ*d)*volume.real (O' ∩ Icc A B) ≤ q/(256*W)*σ := by
      calc _ ≤ hi/(δ*d)*ω := by gcongr
        _ = _ := by unfold ω; field_simp
    have g3 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ hi/(δ*d) by positivity)
    have e : q/(128*W)*σ = q/(256*W)*σ + q/(256*W)*σ := by field_simp; norm_num
    change _ ≤ q/(256*W)*σ at hdisc
    linarith
  obtain ⟨E₁, hE₁, hp₁, hE₁'⟩ := pack_in (n := n) (u := u) (S := σ*T) (T := T)
    (K := Keep f g a A B hi (O ∪ O') T L d δ)
    (P := fun p w => LocalBlock n T A₀ L d (γ/4) η β R p w ∧
      CoreOff n T p d η β (badTimes f T A B (O ∪ O') p d (T*lo/(d*G))) w)
    hL hd rfl hm h1 hT hq (min_le_right _ _)
    (fun p hp hp' hk => by
      rw [huS] at hp'
      have hsm := badTimes_small (h := T*lo/(d*G)) hD sp hT hd hL hU hk (by positivity)
        (by change u ≤ p-4*L-R at hp; change T*prim f (A+(B-A)/4) ≤ _ at hp; linarith)
        (by change p+2*d+4*L+R ≤ _ at hp'; linarith)
      rw [← huS] at hp'
      obtain ⟨E, e1, e2, e3⟩ := hlaw n T R p hT1 hTN hn hR (hu0.trans hp) (hp'.trans huT) _
        ⟨hsm.meas, hsm.weight, hsm.small.trans (min_le_left _ _)⟩
      exact ⟨E, e1, (min_le_left _ _).trans e2, e3⟩)
    (fun I hI hdis => by
      refine (few_discarded (a := a) hD hAB.le hT hhi hd hδ hU I
        (fun p hp => (hI p hp).2.2) hdis).trans ?_
      refine (mul_le_mul_of_nonneg_left hdisc' hT.le).trans ?_
      have : T*(q/(128*W)*σ) = q/(128*W)*(σ*T) := by ring
      rw [this]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
      field_simp; norm_num)
  obtain ⟨E₂, hE₂, hp₂, hE₂'⟩ := zone_max hT hn le_rfl hT le_rfl (by positivity : (0:ℝ) < m)
  have hE₂m : MeasurableSet E₂ := region_le measurableSet_Ioc _ hE₂
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hD.reg n))
  refine ⟨times f ⁻¹' (E₂ ∩ E₁) ∩ Zᶜ ∩ E₀,
    ((hD.measurable_times n (hE₂m.inter hE₁)).inter hZm.compl).inter hE₀, ?_, ?_⟩
  · rw [compl_inter, compl_inter, compl_compl, ← preimage_compl]
    refine (measureReal_union_le _ _).trans ?_
    have hz : (iidLaw (densLaw f) n).real Z = 0 := by rw [measureReal_def, hZ0]; rfl
    have h5 := measureReal_union_le (μ := iidLaw (densLaw f) n) (times f ⁻¹' (E₂ ∩ E₁)ᶜ) Z
    have h6 : (iidLaw (densLaw f) n).real (times f ⁻¹' (E₂ ∩ E₁)ᶜ) ≤ δ'/2 := by
      refine (hfail hD n hn0 _ (hE₂m.inter hE₁).compl).trans (le_trans ?_ h4)
      rw [compl_inter]
      exact mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans (add_le_add hp₂ hp₁))
        (by positivity)
    linarith
  rintro X ⟨⟨⟨hX₂, hX₁⟩, hXZ⟩, hX₀⟩
  have hX : Reg f X := by
    by_contra hno; exact hXZ (hZ hno)
  have hosc := hE₂' _ hX₂
  rw [sub_zero] at hosc
  obtain ⟨s, hcard, hsP, hdis⟩ := hE₁' _ hX₁
  refine ⟨hX, hE₀' X hX₀, R, s, fun s hs t ht' => ?_, ?_, fun p hp => ?_, hdis⟩
  · refine (abs_sub_le _ (batchZ n T (times f X) 0) _).trans ?_
    rw [abs_sub_comm (batchZ n T (times f X) 0)]
    exact (add_le_add (hosc s hs) (hosc t ht')).trans (by rw [← two_mul]; exact h3)
  · refine le_trans ?_ hcard
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ q/(128*W))
    refine (le_of_eq_of_le (by ring) this).trans_eq ?_
    field_simp; norm_num
  · obtain ⟨g1, g2, g3, g4, g5⟩ := hsP p hp
    rw [huS] at g2
    exact ⟨g1, g2, g3, g4, g5⟩

end OracleCount.PilotLower
