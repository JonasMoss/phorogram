import MenuOrder.Choice
import GridH1.StripSample

/-! # A sample has many good blocks

`exists_consts`: the constants of the blocks exist. `many_good`: with probability close to 1 there
are at least c n^(1/3) good blocks. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder

variable {f g : ℝ → ℝ} {a lo hi A B w R H K ζ μ ε η κ L d T : ℝ} {O : Set ℝ}

theorem exists_consts (ha : a ≠ 0) (hlo : 0 < lo) (hhi : 1 ≤ hi) (hK : 0 ≤ K) :
    ∃ w R H ζ μ ε η κ L d, Consts a lo hi w R H K ζ μ ε η κ L d := by
  have ha' := abs_pos.2 ha
  have hA : 0 ≤ |a|/lo^2 := by positivity
  let U := K+3+14*(|a|/lo^2)
  have hU : 0 ≤ U := by positivity
  let w := 2 + (32*hi^2 + 128*hi^2*U)/|a|
  have hw2 : 2 ≤ w := by
    have : 0 ≤ (32*hi^2 + 128*hi^2*U)/|a| := by positivity
    simp only [w]; linarith
  have hw : 32*hi^2 + 128*hi^2*U ≤ |a| *w := by
    have : |a| *w = 2*|a| + (32*hi^2 + 128*hi^2*U) := by simp only [w]; field_simp
    linarith
  let R := 2*w+4
  have hR : 8 ≤ R := by simp only [R]; linarith
  let μ := 1/(10^10*R)
  have hμ : 0 < μ := by positivity
  have hμR : μ*R = 1/10^10 := by simp only [μ]; field_simp
  let ζ := μ/(10^6*R)
  have hζ : 0 < ζ := by positivity
  have hζR : ζ*(10^6*R) = μ := by simp only [ζ]; field_simp
  let ε := min 1 (ζ*|a|/(2*hi^2))
  let L := max 1 (hi/lo*R/4)
  let d := 2*R+2
  have hL : 1 ≤ L := le_max_left _ _
  have hd : 0 < d := by simp only [d]; linarith
  have hμ1 : μ ≤ 1/10^10 := by
    rw [← hμR]; nlinarith
  refine ⟨w, R, 2*R+2, ζ, μ, ε, μ/5, (μ/5*|a|)^2*lo/(hi^2*(8*L+2*d)), L, d, rfl, rfl, rfl, hK, hL,
    ?_, ⟨ha, by linarith, hhi, ?_, ?_, ?_⟩, ⟨by linarith, hμ, hμ1, ?_, hζ, ?_, ?_, by positivity,
      by linarith, by linarith⟩, by positivity, by positivity, min_le_left _ _, ?_, by positivity,
      ?_⟩
  · have := le_max_right 1 (hi/lo*R/4)
    change hi/lo*R/4 ≤ L at this
    linarith
  · have : 0 ≤ |a|/lo^2*(2*R+2) := by positivity
    linarith
  · have : 0 ≤ 128*hi^2*U := by positivity
    linarith
  · have h1 : K+|a|/lo^2*(2*R+2)+3 ≤ U*w := by
      simp only [U, R]
      nlinarith [mul_nonneg hA (by linarith : 0 ≤ w-1), mul_nonneg hK (by linarith : 0 ≤ w-1)]
    calc 32*(K+|a|/lo^2*(2*R+2)+3)*hi^2 ≤ 32*(U*w)*hi^2 := by gcongr
      _ = 128*hi^2*U*w/4 := by ring
      _ ≤ |a| *w*w/4 := by
        have : 128*hi^2*U ≤ |a| *w := by nlinarith [sq_nonneg hi]
        gcongr
      _ = _ := by ring
  · have : 16*R*μ^2 = 16*μ*(μ*R) := by ring
    rw [this, hμR]; norm_num at hμ1 ⊢; linarith
  · have : ζ ≤ μ := by rw [← hζR]; nlinarith
    exact this.trans hμ1
  · have : 1/10^9*μ^2 = ζ^2*(10^3*R^2) := by rw [← hζR]; ring
    rw [this]
    have : 4*R ≤ 10^3*R^2 := by nlinarith
    nlinarith [sq_nonneg ζ]
  · have h1 := min_le_right 1 (ζ*|a|/(2*hi^2))
    calc hi^2/|a| *(2*ε) ≤ hi^2/|a| *(2*(ζ*|a|/(2*hi^2))) := by gcongr
      _ = ζ := by field_simp
  · exact le_of_eq (by field_simp)

set_option maxHeartbeats 800000 in
/-- With probability close to 1 there are at least c n^(1/3) disjoint good blocks. -/
theorem many_good (hD : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ (a lo hi w R H K ζ μ ε η κ L d A B c₀ c₁ : ℝ) (O : Set ℝ),
      Consts a lo hi w R H K ζ μ ε η κ L d ∧ 0 < A ∧ B < 1 ∧ Spot f lo hi A B ∧ Calm g a A B O ∧
      0 < c₀ ∧ 0 < c₁ ∧
      (∀ (n : ℕ) (X : Fin n → ℝ) (P : Bins), FreePartition P → lossOf f X P < c₀ →
        ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B) ∧
      ∀ δ' > 0, ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
        (iidLaw (densLaw f) n).real Eᶜ ≤ δ' ∧ ∀ X ∈ E, Reg f X ∧ ∃ (Q : ℝ) (s : Finset ℝ),
          c₁*(n:ℝ)^(1/3:ℝ) ≤ s.card ∧ (s : Set ℝ).PairwiseDisjoint (fun p => Ioc p (p+d)) ∧
          ∀ p ∈ s, ∃ c z, (n:ℝ)^(1/3:ℝ)*prim f c = p+d/2 ∧
            Good f g X a A B hi O H K μ ε κ L d ((n:ℝ)^(1/3:ℝ)) Q c z := by
  obtain ⟨a, lo, hi, ha, hlo, hhi1, hspot⟩ := GridH1.inner_spot hD hne
  have hhi : 0 < hi := by linarith
  obtain ⟨K, hK, hblock⟩ := bump_law
  obtain ⟨w, R, H, ζ, μ, ε, η, κ, L, d, C⟩ := exists_consts ha hlo hhi1 hK
  have hR := C.R2.2
  have hL1 := C.L1
  have hL : 0 < L := by linarith
  have hd0 := C.d_eq
  have hd : 0 < d := by linarith
  have hκ := C.κ0
  obtain ⟨q₀, N₀, hq₀, hlaw⟩ := hblock (l := d/2+4*L) (r := 3*d/2+4*L) (H := H) (M := |a|/lo^2)
    (μ := μ) (ε := ε) (by linarith) (by linarith) (by linarith [C.H_eq])
    (by have := abs_pos.2 ha; positivity) C.sizes.μ0 C.sizes.μ1 C.ε0 C.ε1
  let q := min q₀ 1
  have hq : 0 < q := lt_min hq₀ one_pos
  let W := 2*(8*L+2*(8*L+2*d))
  have hW : 0 < W := by positivity
  obtain ⟨A, B, c₀, O, ⟨hA0, hB1⟩, sp, hO, hcalm, hc₀, hins, hdisc⟩ := hspot (hi*κ) (κ*(q/(128*W)))
    (by positivity) (by positivity)
  let σ := prim f (B-(B-A)/4) - prim f (A+(B-A)/4)
  have hAB := sp.lt
  have hσ : 0 < σ := by
    have h1 := hD.prim_lt (show A+(B-A)/4 < B-(B-A)/4 by linarith)
      (.inl (sp.fpos ⟨by linarith, by linarith⟩))
    unfold σ; linarith
  obtain ⟨C', hC', hfail⟩ := failure_transfer
  have hC0 : 0 < C' := by linarith
  have := hD.prob
  refine ⟨a, lo, hi, w, R, H, K, ζ, μ, ε, η, κ, L, d, A, B, c₀, q*σ/(128*W), O, C, hA0, hB1, sp,
    hcalm, hc₀, by positivity, hins, fun δ' hδ' => ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [pack_scale_sub hW hq hC0 hδ' hσ, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop N₀, eventually_gt_atTop 0] with n hs hT1 hTN hn0
  obtain ⟨m, hm, h1, h2, h3, h4⟩ := hs
  obtain ⟨-, hn, -⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ) with hTdef
  have hT : 0 < T := by linarith
  let Q := W*(m:ℝ)^3/4
  have hQ : 0 < Q := by positivity
  let u := T*prim f (A+(B-A)/4)
  have hu0 : 0 ≤ u := mul_nonneg hT.le (by
    have := hD.mono (show 0 ≤ A+(B-A)/4 by linarith [sp.left]); rwa [prim_zero] at this)
  have huS : u + σ*T = T*prim f (B-(B-A)/4) := by unfold u σ; ring
  have huT : u + σ*T ≤ T := by
    rw [huS]
    have := hD.mono (show B-(B-A)/4 ≤ 1 by linarith [sp.right])
    rw [hD.prim_one] at this
    nlinarith
  obtain ⟨E₁, hE₁, hp₁, hE₁'⟩ := pack_in (n := n) (u := u) (S := σ*T) (T := T)
    (K := Kept f g a A B hi O T L d κ)
    (P := fun p w => ∀ c ∈ Icc (A+(B-A)/4) (B-(B-A)/4), T*prim f c = p+d/2 →
      Calmed (batchZ n T w) (p+d/2) (d/2+4*L) (3*d/2+4*L) H (|a|/f c^2) ε μ K Q
        (batchZ n T w (p+d/2-(d/2+4*L))))
    hL hd rfl hm h1 hT hq (min_le_right _ _)
    (fun p hp hp' _ => by
      change u ≤ p-4*L-Q at hp
      change p+2*d+4*L+Q ≤ u+σ*T at hp'
      have hp2 := hp'
      rw [huS] at hp2
      obtain ⟨c, hc, hct⟩ := time_onto (T := T) (t := p+d/2) hD.cont
        (show A+(B-A)/4 ≤ B-(B-A)/4 by linarith) ⟨by change u ≤ _; linarith, by linarith⟩
      have hcAB : c ∈ Icc A B := ⟨by linarith [hc.1], by linarith [hc.2]⟩
      have hcl := sp.lower c hcAB
      obtain ⟨E, e1, e2, e3⟩ := hlaw n T (p+d/2) (|a|/f c^2) Q hT1 hTN hn hQ (by linarith)
        (by linarith) (by positivity) (by gcongr)
      rw [show p+d/2-(d/2+4*L)-Q = p-4*L-Q by ring,
        show p+d/2+(3*d/2+4*L)+Q = p+2*d+4*L+Q by ring] at e1
      refine ⟨E, e1, (min_le_left _ _).trans e2, fun w hw c' hc' hct' => ?_⟩
      have : c' = c := by
        have hcAB' : c' ∈ Icc A B := ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
        have e : T*prim f c' = T*prim f c := by rw [hct', hct]
        rcases lt_trichotomy c' c with h | h | h
        · have := mul_lt_mul_of_pos_left (hD.prim_lt h (.inl (sp.fpos hcAB'))) hT; linarith
        · exact h
        · have := mul_lt_mul_of_pos_left (hD.prim_lt h (.inl (sp.fpos hcAB))) hT; linarith
      rw [this]; exact e3 w hw)
    (fun I hI hdis => by
      refine (few_dropped (a := a) hD hAB.le hT hhi hκ hO I
        (fun p hp => (hI p hp).2.2) hdis).trans ?_
      have e1 : hi*volume.real (O ∩ Icc A B) + 1/κ*(∫ x in A..B, (g x - a)^2) =
          1/κ*(hi*κ*volume.real (O ∩ Icc A B) + ∫ x in A..B, (g x - a)^2) := by field_simp
      have e2 : 1/κ*(hi*κ*volume.real (O ∩ Icc A B) + ∫ x in A..B, (g x - a)^2) ≤
          q/(128*W)*σ := by
        refine (mul_le_mul_of_nonneg_left hdisc (by positivity)).trans_eq ?_
        change 1/κ*(κ*(q/(128*W))*σ) = _
        field_simp
      rw [e1]
      refine (mul_le_mul_of_nonneg_left e2 hT.le).trans ?_
      have : T*(q/(128*W)*σ) = q/(128*W)*(σ*T) := by ring
      rw [this]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
      field_simp; norm_num)
  obtain ⟨E₂, hE₂, hp₂, hE₂'⟩ := zone_max hT hn le_rfl hT le_rfl (by positivity : (0:ℝ) < m)
  have hE₂m : MeasurableSet E₂ := region_le measurableSet_Ioc _ hE₂
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hD.reg n))
  refine ⟨times f ⁻¹' (E₂ ∩ E₁) ∩ Zᶜ, (hD.measurable_times n (hE₂m.inter hE₁)).inter hZm.compl,
    ?_, ?_⟩
  · rw [compl_inter, compl_compl, ← preimage_compl]
    refine (measureReal_union_le _ _).trans ?_
    have hz : (iidLaw (densLaw f) n).real Z = 0 := by rw [measureReal_def, hZ0]; rfl
    rw [hz, add_zero]
    refine (hfail hD n hn0 _ (hE₂m.inter hE₁).compl).trans (le_trans ?_ h4)
    rw [compl_inter]
    exact mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans (add_le_add hp₂ hp₁))
      (by positivity)
  rintro X ⟨⟨hX₂, hX₁⟩, hXZ⟩
  refine ⟨by by_contra hno; exact hXZ (hZ hno), ?_⟩
  have hosc := hE₂' _ hX₂
  rw [sub_zero] at hosc
  have hg : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      |batchZ n T (times f X) s - batchZ n T (times f X) t| ≤ Q := by
    intro s hs t ht'
    refine (abs_sub_le _ (batchZ n T (times f X) 0) _).trans ?_
    rw [abs_sub_comm (batchZ n T (times f X) 0)]
    exact (add_le_add (hosc s hs) (hosc t ht')).trans (by rw [← two_mul]; exact h3)
  obtain ⟨s, hcard, hsP, hdis⟩ := hE₁' _ hX₁
  refine ⟨Q, s, ?_, hdis, fun p hp => ?_⟩
  · refine le_trans ?_ hcard
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ q/(128*W))
    refine (le_of_eq_of_le (by ring) this).trans_eq ?_
    field_simp; norm_num
  · obtain ⟨g1, g2, g3, g4⟩ := hsP p hp
    rw [huS] at g2
    obtain ⟨c, hc, hct⟩ := time_onto (T := T) (t := p+d/2) hD.cont
      (show A+(B-A)/4 ≤ B-(B-A)/4 by linarith) ⟨by change u ≤ _; linarith, by linarith⟩
    have g5 := g4 c hc hct
    rw [← hct] at g5
    refine ⟨c, _, hct, hc, ?_, by linarith, ?_, g5, hg⟩
    · change u ≤ _; linarith
    · rw [hct, add_sub_cancel_right]; exact g3

end OracleCount.MenuOrder
