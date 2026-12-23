module

public import SharpCount.LowerSample

/-! # A lower bound for all partitions of small excess

`ups_lower` is Lemma 10 of the note: with probability tending to one every partition with small
excess has at least c n^{2/3} up-crossings. The interval and the blocks are those of
`H1Counts.Main`. The exceptional set of the crossings is empty here. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ}

theorem smallSet_empty {δ : ℝ} (hδ : 0 ≤ δ) : SmallSet ∅ δ where
  meas := MeasurableSet.empty
  weight := ⟨fun t => by simp [ind], by simp [ind, continuousAt_const]⟩
  small := by simpa using hδ

/-- A zone may be enlarged. -/
theorem ZoneSuccess.mono {T a b a' b' q : ℝ} {P : Batch → Prop} (h : ZoneSuccess n T a b q P)
    (hT : 0 < T) (ha : a' ≤ a) (hb : b ≤ b') : ZoneSuccess n T a' b' q P := by
  obtain ⟨E, h1, h2, h3⟩ := h
  exact ⟨E, region_mono measurableSet_Ioc measurableSet_Ioc
    (Ioc_subset_Ioc (div_le_div_of_nonneg_right ha hT.le) (div_le_div_of_nonneg_right hb hT.le))
    _ h1, h2, h3⟩

/-- Everything chosen before n: the interval [A,B], the calm set and the block constants. -/
structure Site (f g : ℝ → ℝ) (a lo hi A B A₀ L d ρ γ V κ η β δ q W σ c₀ : ℝ) (O : Set ℝ) :
    Prop where
  spot : Spot f lo hi A B
  calm : Calm g a A B O
  meas : MeasurableSet O
  par : Par a lo hi (A₀+130) L d ρ γ V κ η
  hV : V = 2*a^2*((8*L+2)/lo) + 2
  hA₀ : 0 ≤ A₀
  hκ : 0 < κ
  hβ : 0 < β
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hq : 0 < q
  hq1 : q ≤ 1
  hW : W = 2*(8*L+2*(8*L+2*(2*d+8*L)))
  hσ : σ = prim f (B-(B-A)/4) - prim f (A+(B-A)/4)
  σ_pos : 0 < σ
  hc₀ : 0 < c₀
  inside : ∀ (n : ℕ) (X : Fin n → ℝ) (P : Bins), FreePartition P → lossOf f X P < c₀ →
    ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B
  discard : hi/(δ*d)*volume.real (O ∩ Icc A B) + (∫ x in A..B, (g x - a)^2) ≤ q*σ/(128*W)

/-- The law of single blocks, from `block_off`. -/
def BlockLaws (A₀ L d γ η β δ q N₀ : ℝ) : Prop :=
  ∀ (n : ℕ) (T R p : ℝ), 1 ≤ T → N₀ ≤ T → (n:ℝ)=T^3 →
    0 < R → 0 ≤ p-4*L-R → p+2*d+4*L+R ≤ T → ∀ D : Set ℝ, SmallSet D δ →
    ZoneSuccess n T (p-4*L-R) (p+2*d+4*L+R) q
      (fun w => LocalBlock n T A₀ L d γ η β R p w ∧ CoreOff n T p d η β D w)

/-- The choices of `Dens.lower`, with more room between the blocks. -/
theorem exists_site (hD : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ a lo hi A B A₀ L d ρ γ V κ η β δ q W σ c₀ O N₀,
      Site f g a lo hi A B A₀ L d ρ γ V κ η β δ q W σ c₀ O ∧ BlockLaws A₀ L d γ η β δ q N₀ := by
  obtain ⟨x₀, hx⟩ := hD.exists_good hne
  set a := g x₀ with ha
  have ha0 : a ≠ 0 := hx.slope
  have ha' := abs_pos.mpr ha0
  have hf0 := hx.pos
  let lo := f x₀/2
  let hi := 1 + 2*f x₀
  have hlo : 0 < lo := by positivity
  have hhi1 : 1 ≤ hi := by unfold hi; linarith
  have hhi : 0 < hi := by linarith
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuous_iff.mp hD.cont x₀ (f x₀/2) (by positivity)
  obtain ⟨A₀, η, β, δ₁, hA₀, hη, hβ, hδ₁, hblock⟩ := block_off
  obtain ⟨L, hwide, hL⟩ := exists_wide (H := A₀+130+1) ha0 hhi1 (by linarith)
  have hL1 := hwide.one
  let V := 2*a^2*((8*L+2)/lo) + 2
  obtain ⟨d, ρ, γ, κ, hpar, hκ⟩ := exists_par (V := V) hwide hlo hL hη (by positivity)
  have hd := hpar.hd
  obtain ⟨q₀, N₀, hq₀, hlaw⟩ := hblock L d γ (by linarith) hd hpar.hd1 hpar.hγ
  let q := min q₀ 1
  let δ := min δ₁ 1
  have hq : 0 < q := lt_min hq₀ one_pos
  have hδ : 0 < δ := lt_min hδ₁ one_pos
  let W := 2*(8*L+2*(8*L+2*(2*d+8*L)))
  have hW : 0 < W := by positivity
  let θ' := q*lo/(256*W)
  have hθ' : 0 < θ' := by positivity
  let K := hi/(δ*d)*(32/|a|) + 1
  have hK : 0 < K := by positivity
  let t := min 1 (min (|a|/8) (θ'/K))
  have ht : 0 < t := by positivity
  obtain ⟨δ₂, hδ₂, hmean⟩ := hx.mean hD (sq_pos_of_pos ht)
  let r := min (min δ₀ δ₂) (min x₀ (1-x₀))/2
  have hx1 := hx.mem
  have hr : 0 < r := by
    have := sub_pos.mpr hx1.2; have := hx1.1; positivity
  have r1 : r < δ₀ := by
    have : min (min δ₀ δ₂) (min x₀ (1-x₀)) ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    unfold r; linarith
  have r2 : r < δ₂ := by
    have : min (min δ₀ δ₂) (min x₀ (1-x₀)) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    unfold r; linarith
  have r3 : r ≤ x₀ := by
    have : min (min δ₀ δ₂) (min x₀ (1-x₀)) ≤ x₀ := (min_le_right _ _).trans (min_le_left _ _)
    unfold r; linarith [hx1.1]
  have r4 : r ≤ 1-x₀ := by
    have : min (min δ₀ δ₂) (min x₀ (1-x₀)) ≤ 1-x₀ :=
      (min_le_right _ _).trans (min_le_right _ _)
    unfold r; linarith [hx1.2]
  let A := x₀-r
  let B := x₀+r
  have hAB : A < B := by unfold A B; linarith
  have hsp : Spot f lo hi A B := by
    have hb (x) (h : x ∈ Icc A B) : |f x - f x₀| < f x₀/2 := by
      have := hcont x (by
        rw [Real.dist_eq, abs_lt]
        have h1 := h.1; have h2 := h.2
        unfold A at h1; unfold B at h2
        constructor <;> linarith)
      rwa [Real.dist_eq] at this
    refine ⟨by unfold A; linarith, hAB, by unfold B; linarith, hlo, fun x h => ?_, fun x h => ?_⟩
    · have := (abs_lt.mp (hb x h)).1; unfold lo; linarith
    · have := (abs_lt.mp (hb x h)).2; unfold hi; linarith
  have hw := sub_pos.mpr hAB
  have hsq : (∫ x in A..B, (g x - a)^2) ≤ t^2*(B-A) :=
    hmean A B (by unfold A; linarith) (by unfold B; linarith) (by unfold A; linarith)
      (by unfold B; linarith)
  have habs : (∫ x in A..B, |g x - a|) ≤ t*(B-A) := by
    have h1 := integral_cauchy hAB (hD.dev_int a A B) (by
      simp only [sq_abs]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hAB.le).mpr
        ((win_int hD hAB.le).mono_set Ioc_subset_Icc_self))
    simp only [sq_abs] at h1
    refine abs_le_of_sq_le_sq' (h1.trans ?_) (by positivity) |>.2
    calc _ ≤ (B-A)*(t^2*(B-A)) := mul_le_mul_of_nonneg_left hsq hw.le
      _ = _ := by ring
  obtain ⟨O, hO, hcalm, hvol⟩ := hD.exists_calm ha0 hAB.le
  obtain ⟨c₀, hc₀, hins⟩ := inside_of_cheap hD hsp (a := a) (by
    have h1 : t ≤ |a|/8 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hw.le
    have h3 : 0 < |a| * (B-A) := mul_pos ha' hw
    linarith)
  have h2 : lo*((B-A)/2) ≤ prim f (B-(B-A)/4) - prim f (A+(B-A)/4) := by
    have h1 := (hsp.time hD.cont zero_le_one (show A ≤ A+(B-A)/4 by linarith)
      (show A+(B-A)/4 ≤ B-(B-A)/4 by linarith) (by linarith)).1
    rw [one_mul, one_mul, one_mul] at h1; linarith
  refine ⟨a, lo, hi, A, B, A₀, L, d, ρ, γ, V, κ, η, β, δ, q, W, _, c₀, O, N₀,
    ⟨hsp, hcalm, hO, hpar, rfl, hA₀, hκ, hβ, hδ, min_le_right _ _, hq, min_le_right _ _,
      rfl, rfl, lt_of_lt_of_le (by positivity) h2, hc₀, hins, ?_⟩,
    fun n T R p h1 h2 h3 h4 h5 h6 D hDs => ?_⟩
  · have h3 : volume.real (O ∩ Icc A B) ≤ 32/|a| * (t*(B-A)) := by
      have hI : 0 ≤ ∫ x in A..B, |g x - a| :=
        intervalIntegral.integral_nonneg_of_forall hAB.le fun _ => abs_nonneg _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left habs (by positivity))
      exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono inter_subset_left).trans hvol)
    have h4 : t^2 ≤ t := by nlinarith [min_le_left 1 (min (|a|/8) (θ'/K))]
    have h5 : t*K ≤ θ' := (le_div_iff₀ hK).mp ((min_le_right _ _).trans (min_le_right _ _))
    calc _ ≤ hi/(δ*d)*(32/|a| * (t*(B-A))) + t*(B-A) := by
          refine add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) (hsq.trans ?_)
          gcongr
      _ = t*K*(B-A) := by unfold K; ring
      _ ≤ θ'*(B-A) := by gcongr
      _ = q/(128*W)*(lo*((B-A)/2)) := by unfold θ'; field_simp; norm_num
      _ ≤ q/(128*W)*(prim f (B-(B-A)/4) - prim f (A+(B-A)/4)) := by gcongr
      _ = _ := by ring
  · obtain ⟨E, e1, e2, e3⟩ := hlaw n T R p h1 h2 h3 h4 h5 h6 D
      ⟨hDs.meas, hDs.weight, hDs.small.trans (min_le_left _ _)⟩
    exact ⟨E, e1, (min_le_left _ _).trans e2, e3⟩

variable {a lo hi A B A₀ L d ρ γ V κ η β δ q W σ c₀ N₀ : ℝ} {O : Set ℝ}

/-- With high probability there are many good blocks, and one partition has a small loss. -/
theorem Site.blocks (S : Site f g a lo hi A B A₀ L d ρ γ V κ η β δ q W σ c₀ O)
    (hD : Dens f g) (hlaw : BlockLaws A₀ L d γ η β δ q N₀) {δ' : ℝ} (hδ' : 0 < δ') :
    ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real Eᶜ ≤ δ' ∧ ∀ X ∈ E, Reg f X ∧
        (∃ C, FreePartition C ∧ lossOf f X C ≤ c₀/2) ∧
        ∃ s : Finset ℝ, q*σ/(128*W)*(n:ℝ)^(1/3:ℝ) ≤ (s.card:ℝ) ∧
          (∀ p ∈ s, Blk f g X a A B hi O ((n:ℝ)^(1/3:ℝ)) (A₀+130) L d δ η β γ p) ∧
          (s : Set ℝ).PairwiseDisjoint fun p => Ioc (p-4*L) (p+2*d+4*L) := by
  have sp := S.spot
  have hlo := sp.pos
  have hhi := sp.hi_pos
  have hAB := sp.lt
  have hd := S.par.hd
  have hL1 := S.par.wide.one
  have hq := S.hq
  have hσ := S.σ_pos
  have hc₀ := S.hc₀
  have hW : 0 < W := by rw [S.hW]; positivity
  obtain ⟨C, hC, hfail⟩ := failure_transfer
  have hC0 : 0 < C := by linarith
  have := hD.prob
  -- number of comparison bins
  have hG : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_ge ((∫ x in (0:ℝ)..1, g x ^ 2)/(c₀/4))
  have hN' : (1/((N+1:ℕ):ℝ))^2*(∫ x in (0:ℝ)..1, g x ^ 2) ≤ c₀/4 := by
    have h1 : (∫ x in (0:ℝ)..1, g x ^ 2) ≤ c₀/4*(N+1:ℕ) := by
      rw [div_le_iff₀ (by positivity)] at hN; push_cast; nlinarith
    have h2 : (1:ℝ) ≤ (N+1:ℕ) := by push_cast; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    rw [one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [pack_scale_sub hW hq hC0 hδ' hσ, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop N₀, ht.eventually_ge_atTop (36*((N+1:ℕ):ℝ)^2/c₀),
    eventually_gt_atTop 0] with n hs hT1 hTN hTc hn0
  obtain ⟨m, hm, h1, h2, h3, h4⟩ := hs
  obtain ⟨-, hn, he⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ) with hTdef
  have hT : 0 < T := by linarith
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  let R := W*(m:ℝ)^3/4
  have hR : 0 < R := by positivity
  let u := T*prim f (A+(B-A)/4)
  have hu0 : 0 ≤ u := mul_nonneg hT.le (by
    have := hD.mono (show 0 ≤ A+(B-A)/4 by linarith [sp.left]); rwa [prim_zero] at this)
  have huS : u + σ*T = T*prim f (B-(B-A)/4) := by rw [S.hσ]; unfold u; ring
  have huT : u + σ*T ≤ T := by
    rw [huS]
    have := hD.mono (show B-(B-A)/4 ≤ 1 by linarith [sp.right])
    rw [hD.prim_one] at this
    nlinarith
  -- blocks with their buffers, packed as intervals of length 8L+2d
  obtain ⟨E₁, hE₁, hp₁, hE₁'⟩ := pack_in (n := n) (u := u) (S := σ*T) (T := T) (d := 2*d+8*L)
    (K := fun p => Keep f g a A B hi O T L d δ (p+4*L))
    (P := fun p w => LocalBlock n T A₀ L d γ η β R (p+4*L) w ∧ CoreOff n T (p+4*L) d η β ∅ w)
    (by linarith : 0 < L) (by positivity) S.hW hm h1 hT hq S.hq1
    (fun p hp hp' _ => by
      change u ≤ p-4*L-R at hp
      change p+2*(2*d+8*L)+4*L+R ≤ u+σ*T at hp'
      have h5 := hlaw n T R (p+4*L) hT1 hTN hn hR (by linarith) (by linarith) ∅
        (smallSet_empty S.hδ.le)
      exact ZoneSuccess.mono h5 hT (by change p-4*L-R ≤ _; linarith)
        (by change _ ≤ p+2*(2*d+8*L)+4*L+R; linarith))
    (fun I hI hdis => by
      let J := I.image (· + 4*L)
      have hJ : J.card = I.card := Finset.card_image_of_injective _ (add_left_injective _)
      rw [← hJ]
      refine (few_discarded (a := a) (L := L) (d := d) (δ := δ) hD hAB.le hT hhi hd S.hδ S.meas J
        (fun p hp => ?_) ?_).trans ?_
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
        exact (hI r hr).2.2
      · intro x hx y hy hxy
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact (hdis hr hr' fun e => hxy (by rw [e])).mono
          (Ioc_subset_Ioc (by linarith) (by linarith))
          (Ioc_subset_Ioc (by linarith) (by linarith))
      · refine (mul_le_mul_of_nonneg_left S.discard hT.le).trans ?_
        have : T*(q*σ/(128*W)) = q/(128*W)*(σ*T) := by ring
        rw [this]
        refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
        field_simp; norm_num)
  obtain ⟨E₂, hE₂, hp₂, hE₂'⟩ := zone_max hT hn le_rfl hT le_rfl (by positivity : (0:ℝ) < m)
  have hE₂m : MeasurableSet E₂ := region_le measurableSet_Ioc _ hE₂
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hD.reg n))
  refine ⟨times f ⁻¹' (E₂ ∩ E₁) ∩ Zᶜ,
    (hD.measurable_times n (hE₂m.inter hE₁)).inter hZm.compl, ?_, ?_⟩
  · rw [compl_inter, compl_compl, ← preimage_compl]
    refine (measureReal_union_le _ _).trans ?_
    have hz : (iidLaw (densLaw f) n).real Z = 0 := by rw [measureReal_def, hZ0]; rfl
    rw [hz, add_zero]
    refine (hfail hD n hn0 _ (hE₂m.inter hE₁).compl).trans (le_trans ?_ h4)
    rw [compl_inter]
    exact mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans (add_le_add hp₂ hp₁))
      (by positivity)
  rintro X ⟨⟨hX₂, hX₁⟩, hXZ⟩
  have hX : Reg f X := by
    by_contra hno; exact hXZ (hZ hno)
  have hosc := hE₂' _ hX₂
  rw [sub_zero] at hosc
  have hg : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      |batchZ n T (times f X) s - batchZ n T (times f X) t| ≤ R := by
    intro s hs t ht'
    refine (abs_sub_le _ (batchZ n T (times f X) 0) _).trans ?_
    rw [abs_sub_comm (batchZ n T (times f X) 0)]
    exact (add_le_add (hosc s hs) (hosc t ht')).trans (by rw [← two_mul]; exact h3)
  obtain ⟨s, hcard, hsP, hdis⟩ := hE₁' _ hX₁
  refine ⟨hX, ?_, s.image (· + 4*L), ?_, fun p hp => ?_, ?_⟩
  · have hRT : R ≤ T := by
      have h5 : W*(m:ℝ)^3 ≤ W*(m:ℝ)^4 := by gcongr; norm_num
      have h6 : σ*T ≤ T := by linarith
      have h7 : 0 ≤ W*(m:ℝ)^3 := by positivity
      unfold R; linarith
    obtain ⟨C, hC, hl⟩ := hD.crude hT1 hn hX N hR.le hg
    refine ⟨C, hC, hl.trans ?_⟩
    have h5 : ((N+1:ℕ):ℝ)^2*(R+2)^2/T^4 ≤ c₀/4 := by
      have h6 : (R+2)^2 ≤ (3*T)^2 := by gcongr; linarith
      have h7 : 36*((N+1:ℕ):ℝ)^2 ≤ T*c₀ := (div_le_iff₀ hc₀).mp hTc
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ ((N+1:ℕ):ℝ)^2*(3*T)^2 := by gcongr
        _ = 36*((N+1:ℕ):ℝ)^2*T^2/4 := by ring
        _ ≤ T*c₀*T^2/4 := by gcongr
        _ = c₀/4*(T^3*1) := by ring
        _ ≤ c₀/4*(T^3*T) := by gcongr
        _ = _ := by ring
    linarith
  · rw [Finset.card_image_of_injective _ (add_left_injective _)]
    refine le_trans ?_ hcard
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ q/(128*W))
    refine (le_of_eq_of_le (by ring) this).trans_eq ?_
    field_simp; norm_num
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨g1, g2, g3, g4, g5⟩ := hsP r hr
    rw [huS] at g2
    change u ≤ _ at g1
    exact ⟨by change u ≤ _; linarith, by linarith, g3,
      hX.buff hT hn hd S.par.hd1 (by linarith) S.hA₀ S.par.hγ1 g4 g5 hg, ∅, g5⟩
  · intro x hx y hy hxy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact (hdis hr hr' fun e => hxy (by rw [e])).mono
      (Ioc_subset_Ioc (by linarith) (by linarith)) (Ioc_subset_Ioc (by linarith) (by linarith))

/-- The lower bound for a density on the line. -/
theorem dens_ups_lower (hD : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ' : ℝ, 0 < δ' → ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ),
      MeasurableSet E ∧ (iidLaw (densLaw f) n).real Eᶜ ≤ δ' ∧ ∀ X ∈ E, ∀ P, FreePartition P →
        ∀ K, (∀ Q, FreePartition Q → K ≤ lossOf f X Q) →
          n*lossOf f X P ≤ n*K + c*(n:ℝ)^(1/3:ℝ) → c*(n:ℝ)^(2/3:ℝ) ≤ ups X P univ := by
  obtain ⟨a, lo, hi, A, B, A₀, L, d, ρ, γ, V, κ, η, β, δ, q, W, σ, c₀, O, N₀, S, hlaw⟩ :=
    exists_site hD hne
  have hd := S.par.hd
  have hκ := S.hκ
  have hβ := S.hβ
  have hγ := S.par.hγ
  have hc₀ := S.hc₀
  have hq := S.hq
  have hσ := S.σ_pos
  have hL1 := S.par.wide.one
  have hW : 0 < W := by rw [S.hW]; positivity
  have hsd := sqrt_pos.mpr hd
  let c₁ := q*σ/(128*W)
  have hc₁ : 0 < c₁ := by positivity
  let c := min (κ*c₁/2) (c₁*β*√d/2)
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun δ' hδ' => ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [S.blocks hD hlaw hδ', ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (1/d),
    ht.eventually_ge_atTop (2/γ), ht.eventually_ge_atTop (4*c/c₀), eventually_gt_atTop 0]
    with n hE hT1 hTd hTγ hTc hn0
  obtain ⟨E, hE, hp, h⟩ := hE
  obtain ⟨-, hn, he⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ) with hTdef
  have hT : 0 < T := by linarith
  refine ⟨E, hE, hp, fun X hX P hP K hK hloss => ?_⟩
  obtain ⟨hR, ⟨C, hC, hCl⟩, s, hs, hb, hdis⟩ := h X hX
  have hcheap : lossOf f X P < c₀ := by
    have h1 := (hK C hC).trans hCl
    have h2 : 4*c ≤ T*c₀ := (div_le_iff₀ hc₀).mp hTc
    have h3 : c*T ≤ n*(c₀/4) := by
      rw [hn]
      calc c*T ≤ T*c₀/4*T := by gcongr; linarith
        _ = c₀/4*(T^2*1) := by ring
        _ ≤ c₀/4*(T^2*T) := by gcongr
        _ = _ := by ring
    have h4 : (n:ℝ)*lossOf f X P ≤ n*(K+c₀/4) := by linarith
    have := le_of_mul_le_mul_left h4 (by exact_mod_cast hn0 : (0:ℝ) < n)
    linarith
  have hTd' : 1 ≤ T*d := (div_le_iff₀ hd).mp hTd
  have h1 := sample_ups hP hn0 hD S.spot S.calm S.par S.hV S.hδ1 hκ hβ hT hn hR (by nlinarith)
    (by rw [div_le_iff₀ hγ] at hTγ; rw [div_le_iff₀ hT]; linarith)
    (S.inside n X P hP hcheap) hK s hb hdis
  refine le_trans ?_ h1
  have h2 : n*(lossOf f X P - K)/κ ≤ c₁/2*T := by
    rw [div_le_iff₀ hκ]
    have h3 : c*T ≤ κ*c₁/2*T := mul_le_mul_of_nonneg_right (min_le_left _ _) hT.le
    linarith
  have h3 : c₁/2*T ≤ s.card - n*(lossOf f X P - K)/κ := by
    have : c₁*T ≤ s.card := hs
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (by positivity))
  rw [← he]
  calc c*T^2 ≤ c₁*β*√d/2*T^2 := by gcongr; exact min_le_right _ _
    _ = _ := by ring

/-- **Lemma 10.** With probability tending to one, every partition of small excess has at least
c n^{2/3} up-crossings. -/
theorem ups_lower {f : ℝ → ℝ} (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ WHP f fun n X => ∀ B, Excess f X B c →
      c * (n:ℝ)^(2/3:ℝ) ≤ ups X B univ := by
  have hD := h.dens
  obtain ⟨c, hc, hlow⟩ := dens_ups_lower hD (by
    obtain ⟨x, hx, hx1⟩ := hne
    exact ⟨x, hx, by rwa [ext_eq hx]⟩)
  refine ⟨c, hc, fun δ hδ => ?_⟩
  have hl : densLaw (ext f) = densLaw f := densLaw_congr fun x hx => ext_eq hx
  filter_upwards [hlow δ hδ] with n hn
  obtain ⟨E, hE, hp, hX⟩ := hn
  rw [hl] at hp
  refine ⟨E, hE, hp, fun X hXE B hB => ?_⟩
  have e (Q : Bins) (hQ : FreePartition Q) : histLoss f X Q = lossOf (ext f) X Q := by
    rw [← hQ.histLoss_cont X hD.cont]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [ext_eq hx]
  refine hX X hXE B hB.1 (oracleLoss f X) (fun Q hQ => ?_) ?_
  · rw [← e Q hQ]; exact oracleLoss_le f X hQ
  · rw [← e B hB.1]; exact hB.2

end OracleCount.SharpCount
