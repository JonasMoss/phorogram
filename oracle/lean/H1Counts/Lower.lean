module

public import H1Counts.Scale

/-! Lower bound n^{2/3} for every nonuniform density with a square integrable
derivative. All constants are chosen before n: first the slope a at a Lebesgue
point, then the block, then the interval [A,B], then n. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
open H1Counts (Near level)
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ}

/-- Everything chosen before n. -/
structure Setup (f g : ℝ → ℝ) (a lo hi A B A₀ L d ρ γ V κ η β δ q M W σ c₀ : ℝ) (O : Set ℝ) :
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
  hM : M = 2*hi + 4*(lo*η^2)/β
  hW : W = 2*(8*L+2*(8*L+2*d))
  hσ : σ = prim f (B-(B-A)/4) - prim f (A+(B-A)/4)
  hc₀ : 0 < c₀
  inside : ∀ (n : ℕ) (X : Fin n → ℝ) (P : Bins), FreePartition P → lossOf f X P < c₀ →
    ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B
  discard : hi/(δ*d)*volume.real (O ∩ Icc A B) + (∫ x in A..B, (g x - a)^2) ≤ q*σ/(128*W)

variable {a lo hi A B A₀ L d ρ γ V κ η β δ q M W σ c₀ T : ℝ} {O : Set ℝ}

/-- The threshold for the tolerance. It is positive for each n. -/
def tol (a κ β M c₀ : ℝ) (n : ℕ) : ℝ :=
  min (κ/n) (min (c₀/4) (β/n/M*level a (β/n) M * |a|/8))

/-- Cell length in block time. -/
def cell (β lo M d T : ℝ) (n : ℕ) : ℝ := β/n/M*(T*lo)/d

/-- Deterministic conclusion on one sample. -/
theorem Setup.sample (S : Setup f g a lo hi A B A₀ L d ρ γ V κ η β δ q M W σ c₀ O)
    (hD : Dens f g) (hn0 : 0 < n) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hX : Reg f X)
    (hT1 : 1 ≤ T^2*d) (hj : 1/T ≤ γ/2) {R : ℝ} (hg : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      |batchZ n T (times f X) s - batchZ n T (times f X) t| ≤ R)
    (hcomp : ∃ C, FreePartition C ∧ lossOf f X C ≤ c₀/2) (s : Finset ℝ)
    (hs : ∀ p ∈ s, T*prim f (A+(B-A)/4) ≤ p-4*L ∧ p+2*d+4*L ≤ T*prim f (B-(B-A)/4) ∧
      Keep f g a A B hi O T L d δ p ∧ LocalBlock n T A₀ L d γ η β R p (times f X) ∧
      CoreOff n T p d η β (badTimes f T A B O p d (cell β lo M d T n)) (times f X))
    (hdis : (s : Set ℝ).PairwiseDisjoint (fun p => Ioc p (p+d))) :
    0 < tol a κ β M c₀ n ∧ ∀ P, Near f X P (tol a κ β M c₀ n) →
      (s.card:ℝ)*(β*T*√d) ≤ occupied X P := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have sp := S.spot
  have hlo := sp.pos
  have hhi := sp.hi_pos
  have hAB := sp.lt
  have hβ := S.hβ
  have hd := S.par.hd
  have hd1 := S.par.hd1
  have ha := S.par.wide.slope
  have hL1 := S.par.wide.one
  have hη := S.par.hη
  have hM0 : 0 < M := by rw [S.hM]; positivity
  have hm0 : 0 < β/n := by positivity
  have hlev := level_pos ha hm0 hM0
  have hg0 : 0 < β/n/M*level a (β/n) M * |a|/8 := by have := abs_pos.mpr ha; positivity
  have hκ := S.hκ
  have hc₀ := S.hc₀
  refine ⟨lt_min (by positivity) (lt_min (by positivity) hg0), fun P hP => ?_⟩
  set ε := tol a κ β M c₀ n with hε
  have e1 : ε ≤ κ/n := min_le_left _ _
  have e2 : ε ≤ c₀/4 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε < β/n/M*level a (β/n) M * |a|/4 := by
    have : ε ≤ β/n/M*level a (β/n) M * |a|/8 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨C, hC, hCl⟩ := hcomp
  have hin := S.inside n X P hP.valid (by linarith [hP.bound C hC])
  have hcell : 0 < cell β lo M d T n := by unfold cell; positivity
  have hblock : ∀ p ∈ s, ∃ U : Finset ℝ, β*T*√d ≤ (U.card:ℝ) ∧
      ∀ x ∈ U, T*prim f x ∈ Ioc p (p+d) ∧
        (T*prim f x - p)/d ∉ badTimes f T A B O p d (cell β lo M d T n) ∧
        ∃ e ∈ P, A ≤ e.1 ∧ e.2 ≤ B ∧ (n:ℝ)*binLossOf f X e.1 e.2 ≤ lo*η^2 ∧
          x ∈ Ico e.1 e.2 ∧ RobustCrossing X e.1 e.2 (β/n) x := by
    intro p hp
    obtain ⟨h1, h2, hk, hl, hc⟩ := hs p hp
    refine hP.block hD sp S.par hT hn hX ?_ ?_ hj (u := A+(B-A)/4) (v := B-(B-A)/4)
      (by linarith) (by linarith) (by linarith) hin h1 h2 ?_ ?_
      (hX.buff hT hn hd hd1 (by linarith) S.hA₀ S.par.hγ1 hl hc hg) hc
    · rw [hn, show T^3*(d/T) = T^2*d by field_simp]; exact hT1
    · rw [le_div_iff₀ hn'] at e1; linarith
    · intro l r hAl hlr hrB ho
      rcases ho with ⟨o1, o2⟩ | ⟨o1, o2⟩
      · exact hk.near hD sp S.calm hT hL1 hd hd1 S.hδ1 hAl hlr hrB o1
          (by linarith : p-4*L+2*L ≤ _) le_rfl (by linarith)
      · exact hk.near hD sp S.calm hT hL1 hd hd1 S.hδ1 hAl hlr hrB o1
          (by linarith : p+2*d+2*L+2*L ≤ _) (by linarith) (by linarith)
    · intro l r hAl hlr hrB o1 o2
      rw [S.hV]; exact hk.energy hD sp hT hd1 hAl hlr hrB o1 o2
  choose! U hU using hblock
  have hAu := mul_le_mul_of_nonneg_left (hD.mono (show A ≤ A+(B-A)/4 by linarith)) hT.le
  have hBu := mul_le_mul_of_nonneg_left (hD.mono (show B-(B-A)/4 ≤ B by linarith)) hT.le
  refine hP.count hD sp S.calm ha hn0 hβ S.hM.ge e3 s U (fun p hp => (hU p hp).1) ?_ ?_
  · intro p hp r hr hpr
    exact Finset.disjoint_left.mpr fun x hx hy =>
      disjoint_left.mp (hdis hp hr hpr) ((hU p hp).2 x hx).1 ((hU r hr).2 x hy).1
  · intro p hp x hx
    obtain ⟨hw, hb, he⟩ := (hU p hp).2 x hx
    obtain ⟨h1, h2, -⟩ := hs p hp
    refine ⟨?_, he⟩
    have hx' : x ∈ Icc A B := by
      obtain ⟨e, -, h3, h4, -, h5, -⟩ := he
      exact ⟨h3.trans h5.1, h5.2.le.trans h4⟩
    obtain ⟨z, hz, hO, hzx⟩ := badTimes_near hD sp hT hd hcell hx' hb
    refine ⟨z, hz, hO, hzx.trans_eq ?_⟩
    unfold cell; field_simp

/-- The law of the blocks: high probability of sufficiently many of them. -/
theorem Setup.probability (S : Setup f g a lo hi A B A₀ L d ρ γ V κ η β δ q M W σ c₀ O)
    (hD : Dens f g) {N₀ : ℝ} (hlaw : ∀ (n : ℕ) (T R p : ℝ), 1 ≤ T → N₀ ≤ T → (n:ℝ)=T^3 →
      0 < R → 0 ≤ p-4*L-R → p+2*d+4*L+R ≤ T → ∀ D : Set ℝ, SmallSet D δ →
      ZoneSuccess n T (p-4*L-R) (p+2*d+4*L+R) q
        (fun w => LocalBlock n T A₀ L d γ η β R p w ∧ CoreOff n T p d η β D w)) :
    ∃ c > 0, ∀ δ' > 0, ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real Eᶜ ≤ δ' ∧ ∀ X ∈ E, ∃ ε > 0, ∀ P, Near f X P ε →
        c*(n:ℝ)^(2/3:ℝ) ≤ occupied X P := by
  have sp := S.spot
  have hlo := sp.pos
  have hhi := sp.hi_pos
  have hAB := sp.lt
  have hβ := S.hβ
  have hd := S.par.hd
  have hL1 := S.par.wide.one
  have hq := S.hq
  have hη := S.par.hη
  have hγ := S.par.hγ
  have hc₀ := S.hc₀
  have hM0 : 0 < M := by rw [S.hM]; positivity
  have hW : 0 < W := by rw [S.hW]; positivity
  have hσ : 0 < σ := by
    rw [S.hσ]
    have h1 := hD.prim_lt (show A+(B-A)/4 < B-(B-A)/4 by linarith)
      (.inl (sp.fpos ⟨by linarith, by linarith⟩))
    linarith
  obtain ⟨C, hC, hfail⟩ := failure_transfer
  have hC0 : 0 < C := by linarith
  have := hD.prob
  -- number of comparison bins
  have hG : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_ge ((∫ x in (0:ℝ)..1, g x ^ 2)/(c₀/4))
  have hN' : (1/((N+1:ℕ):ℝ))^2*(∫ x in (0:ℝ)..1, g x ^ 2) ≤ c₀/4 := by
    have h0 : (0:ℝ) < (N+1:ℕ) := by positivity
    have h1 : (∫ x in (0:ℝ)..1, g x ^ 2) ≤ c₀/4*(N+1:ℕ) := by
      rw [div_le_iff₀ (by positivity)] at hN; push_cast; nlinarith
    have h2 : (1:ℝ) ≤ (N+1:ℕ) := by push_cast; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    rw [one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith
  refine ⟨q*σ*β*√d/(128*W), by have := sqrt_pos.mpr hd; positivity, ?_⟩
  intro δ' hδ'
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [pack_scale_sub hW hq hC0 hδ' hσ, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop N₀, ht.eventually_ge_atTop (1/d), ht.eventually_ge_atTop (2/γ),
    ht.eventually_ge_atTop (36*((N+1:ℕ):ℝ)^2/c₀), eventually_gt_atTop 0]
    with n hs hT1 hTN hTd hTγ hTc hn0
  obtain ⟨m, hm, h1, h2, h3, h4⟩ := hs
  obtain ⟨-, hn, he⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ) with hTdef
  have hT : 0 < T := by linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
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
  have hcell : 0 < cell β lo M d T n := by unfold cell; positivity
  have hAu := mul_le_mul_of_nonneg_left (hD.mono (show A ≤ A+(B-A)/4 by linarith)) hT.le
  have hBu := mul_le_mul_of_nonneg_left (hD.mono (show B-(B-A)/4 ≤ B by linarith)) hT.le
  obtain ⟨E₁, hE₁, hp₁, hE₁'⟩ := pack_in (n := n) (u := u) (S := σ*T) (T := T)
    (K := Keep f g a A B hi O T L d δ)
    (P := fun p w => LocalBlock n T A₀ L d γ η β R p w ∧
      CoreOff n T p d η β (badTimes f T A B O p d (cell β lo M d T n)) w)
    (by linarith : 0 < L) hd S.hW hm h1 hT hq S.hq1
    (fun p hp hp' hk => by
      refine hlaw n T R p hT1 hTN hn hR (hu0.trans hp) (hp'.trans huT) _ ?_
      rw [huS] at hp'
      exact badTimes_small hD sp hT hd (by linarith) S.meas hk hcell
        (by change u ≤ p-4*L-R at hp; change T*prim f (A+(B-A)/4) ≤ _ at hp; linarith)
        (by change p+2*d+4*L+R ≤ _ at hp'; linarith))
    (fun I hI hdis => by
      refine (few_discarded (a := a) hD hAB.le hT hhi hd S.hδ S.meas I
        (fun p hp => (hI p hp).2.2) hdis).trans ?_
      refine (mul_le_mul_of_nonneg_left S.discard hT.le).trans ?_
      have : T*(q*σ/(128*W)) = q/(128*W)*(σ*T) := by ring
      rw [this]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
      field_simp; norm_num)
  obtain ⟨E₂, hE₂, hp₂, hE₂'⟩ := zone_max hT hn le_rfl hT le_rfl (by positivity : (0:ℝ) < m)
  have hE₂m : MeasurableSet E₂ := region_le measurableSet_Ioc _ hE₂
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hD.reg n))
  refine ⟨times f ⁻¹' (E₂ ∩ E₁) ∩ Zᶜ, (hD.measurable_times n (hE₂m.inter hE₁)).inter hZm.compl, ?_, ?_⟩
  · rw [compl_inter, compl_compl, ← preimage_compl]
    refine (measureReal_union_le _ _).trans ?_
    have hz : (iidLaw (densLaw f) n).real Z = 0 := by rw [measureReal_def, hZ0]; rfl
    rw [hz, add_zero]
    refine (hfail hD n hn0 _ (hE₂m.inter hE₁).compl).trans (le_trans ?_ h4)
    rw [compl_inter]
    exact mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans (add_le_add hp₂ hp₁))
      (by positivity)
  · rintro X ⟨⟨hX₂, hX₁⟩, hXZ⟩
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
    have hRT : R ≤ T := by
      have h5 : W*(m:ℝ)^3 ≤ W*(m:ℝ)^4 := by gcongr; norm_num
      have h6 : σ*T ≤ T := by linarith
      have h7 : 0 ≤ W*(m:ℝ)^3 := by positivity
      unfold R; linarith
    have hcomp : ∃ C, FreePartition C ∧ lossOf f X C ≤ c₀/2 := by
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
    obtain ⟨ht0, hcount⟩ := S.sample hD hn0 hT hn hX (by
        have h5 : 1 ≤ T*d := (div_le_iff₀ hd).mp hTd
        nlinarith) (by
        rw [div_le_iff₀ hγ] at hTγ; rw [div_le_iff₀ hT]; linarith) hg hcomp s
        (fun p hp => by
          obtain ⟨g1, g2, g3, g4, g5⟩ := hsP p hp
          rw [huS] at g2
          exact ⟨g1, g2, g3, g4, g5⟩) hdis
    refine ⟨_, ht0, fun P hP => ?_⟩
    refine le_trans ?_ (hcount P hP)
    rw [← he]
    have h5 : q*σ/(128*W)*T ≤ (s.card:ℝ) := by
      refine le_trans ?_ hcard
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ q/(128*W))
      refine (le_of_eq_of_le (by ring) this).trans_eq ?_
      field_simp; norm_num
    have h6 : 0 ≤ β*T*√d := by positivity
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h5 h6)

end OracleCount
