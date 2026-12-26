module

public import GridH1.BinStrip
public import GridH1.SpotLower

/-! A lower bound on the number of grid sites near zero drift.
For each deterministic grid the same event works for all fits and widths. -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral GeneralPilot

variable {f g : ℝ → ℝ}

def SiteSupply {n : ℕ} (X : Fin n → ℝ) (f : ℝ → ℝ) (G : ℕ) (A B c D : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ b : ℝ, D ≤ b → D*((n:ℝ)/G) ≤ b → b ≤ (n:ℝ)^(1/3:ℝ) →
    c*b*G/(n:ℝ)^(1/3:ℝ) ≤ (stripSites X P G ⌈A*G⌉₊ ⌊B*G⌋₊ (4*b)).card

private theorem site_arith {T b c M G m : ℝ} (ht : 1 ≤ T) (hc : 0 < c) (hm : 0 ≤ M)
    (hg : 0 < G) (hb : 1 ≤ b) (hl : 24/c ≤ T)
    (h : c*b*T^2 ≤ 6*b + m*((M+1)*(T^3/G)) + c*T^2/4) :
    c/(2*(M+1))*b*G/T ≤ m := by
  have ht' : 0 < T := by linarith
  have h1 : 24 ≤ c*T^2 := by
    rw [div_le_iff₀ hc] at hl
    nlinarith [mul_le_mul_of_nonneg_left (show T ≤ T^2 by nlinarith) hc.le]
  have h2 : c*b*T^2/2 ≤ m*((M+1)*(T^3/G)) := by
    linarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ b),
      mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ c*T^2)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (M+1)*(T^3/G))
  convert h2 using 1
  field_simp

/-- The boundary charge is paid by occupied bins. The remaining sites
belong to their interiors and have the prescribed slope certificate. -/
def SlopeSupply {n : ℕ} (X : Fin n → ℝ) (f g : ℝ → ℝ) (G : ℕ) (A B a c D : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ m t, GridSeq P G m t → ∀ b : ℝ,
    D ≤ b → D*((n:ℝ)/G) ≤ b → b ≤ (n:ℝ)^(1/3:ℝ) → ∀ Q : ℕ,
    c*b*G/(n:ℝ)^(1/3:ℝ) ≤ (16*b*G/n + 2*Q)*occupied X P +
      slopeCount X P g A B a G m t Q (4*b)

private theorem slope_arith {T b c M G m z Q : ℝ} (ht : 0 < T) (hm : 0 ≤ M)
    (hg : 0 < G) (hb : 1 ≤ b) (hc : 0 < c) (hm' : 0 ≤ m)
    (h : c*b*T^2 ≤ (16*b + 2*Q*((M+1)*(T^3/G)))*m + z*((M+1)*(T^3/G)) + c*T^2/4) :
    c/(2*(M+1))*b*G/T ≤ (16*b*G/T^3 + 2*Q)*m + z := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (M+1)*(T^3/G))
  rw [show c/(2*(M+1))*b*G/T*((M+1)*(T^3/G)) = c*b*T^2/2 by field_simp,
    add_mul,mul_right_comm _ m,add_mul,
    show 16*b*G/T^3*((M+1)*(T^3/G)) = 16*b*(M+1) by field_simp]
  have h0 : 0 ≤ b := by linarith
  linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ c*T^2),
    show 0 ≤ c*T^2 by positivity, show 0 ≤ b*M*m by positivity]

set_option maxHeartbeats 1200000 in
theorem joint_supply_dens (hf : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ A B a c D : ℝ, a ≠ 0 ∧ 0 < A ∧ A < B ∧ B < 1 ∧ (∀ x ∈ Icc A B, 0 < f x) ∧
      0 < c ∧ 1 ≤ D ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G →
        (iidLaw (densLaw f) n).real {X | ¬(SiteSupply X f G A B c D ∧ SlopeSupply X f g G A B a c D)} ≤ δ := by
  have := hf.prob
  obtain ⟨a,lo,hi,A,B,O,c,D,ha,hA,hB,_,sp,hc,hD,strip⟩ := strip_spot hf hne
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hf.cont.continuousOn
  have hab := sp.lt
  have hm : 0 ≤ M := sp.pos.le.trans ((sp.lower A ⟨le_rfl,hab.le⟩).trans
    (hM (mem_image_of_mem f (show A ∈ Icc (0:ℝ) 1 from ⟨hA.le,by linarith⟩))))
  let D' := max D (M+1)
  have hd := le_max_left D (M+1)
  refine ⟨A,B,a,c/(2*(M+1)),D',ha,hA,hab,hB,fun x hx => sp.pos.trans_le (sp.lower x hx),
    by positivity,hD.trans hd,?_⟩
  intro δ hδ
  let C := 4*(∫ x in (0:ℝ)..1, g x ^ 2) + 4
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [strip (δ/2) (by positivity),ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (24/c),ht.eventually_ge_atTop (8/(B-A)),
    ht.eventually_ge_atTop (16*C/(δ*c))] with n supply ht1 htc htab htδ G hG
  let T := (n:ℝ)^(1/3:ℝ)
  have ht0 : 0 < T := by unfold T; linarith
  have hn : (n:ℝ) = T^3 := (cube_scale n).2.1
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hgd : D*T ≤ G := (mul_le_mul_of_nonneg_right hd ht0.le).trans hG
  have htg : T ≤ G := (le_mul_of_one_le_left ht0.le hD).trans hgd
  have hg := ht0.trans_le htg
  have hg' : 0 < G := by exact_mod_cast hg
  obtain ⟨E,_,hE,sel⟩ := supply G hgd
  obtain ⟨Y,_,hY,hiY,hYm,cheap⟩ := grid_cheap_all hf ht1 hn htg
  let μ := iidLaw (densLaw f) n
  have htail : μ.real {X | c*T^2/8 ≤ Y X} ≤ δ/2 := by
    refine le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ hY) hiY _).trans (hYm.trans ?_)) (by positivity : 0 < c*T^2/8)
    rw [div_le_iff₀ (by positivity)] at htδ
    change C*T ≤ _
    change 16*C ≤ T*(δ*c) at htδ
    linarith [mul_le_mul_of_nonneg_right htδ ht0.le]
  refine le_trans (b := μ.real (Eᶜ ∪ {X | c*T^2/8 ≤ Y X})) ?_
    ((measureReal_union_le _ _).trans (by linarith))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hf.reg n] with X hx hbad
  by_contra hno
  obtain ⟨he,hy⟩ := not_or.mp hno
  apply hbad
  have inj : Function.Injective X := fun i j hij => hx.inj (show prim f (X i) = prim f (X j) by rw [hij])
  have loss (P) (hP : GridFit f X G P) : (n:ℝ)*lossOf f X P ≤ c*T^2/8 := by
    obtain ⟨Q,hQ,hcheap⟩ := cheap X
    exact (mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont hP hQ) hn0.le).trans
      (hcheap.trans (not_le.mp hy).le)
  constructor
  · intro P hP b hb hk hbt
    have hb' := hd.trans hb
    obtain ⟨_,cnt⟩ := sel X (not_not.mp he) P hP
    let S := Finset.univ.filter fun i : Fin n => SpotAt A B O G ⌊X i*G⌋₊ ∧ |drift X P (X i)| ≤ b
    have hcnt : c*b*T^2 ≤ S.card := cnt b hb' hbt
    have hpos : 0 < (S.card:ℝ) := lt_of_lt_of_le
      (mul_pos (mul_pos hc (lt_of_lt_of_le zero_lt_one (hD.trans hb'))) (by positivity)) hcnt
    have loc (i) (h : i ∈ S) : ⌊X i*G⌋₊ ∈ Finset.Ico ⌈A*G⌉₊ ⌊B*G⌋₊ := by
      have hsp := (Finset.mem_filter.mp h).2.1.inSpot (htab.trans htg) hab
      exact Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr ((le_div_iff₀ hg).mp hsp.1),
        Nat.le_floor ((div_le_iff₀ hg).mp hsp.2)⟩
    obtain ⟨i,his⟩ := Finset.card_pos.mp (by exact_mod_cast hpos : 0 < S.card)
    have hlu := (Finset.mem_Ico.mp (loc i his)).1.trans (Finset.mem_Ico.mp (loc i his)).2.le
    have hu : ⌊B*G⌋₊ ≤ G := Nat.floor_le_of_le (by nlinarith)
    have pay := strip_transfer hlu hu hP.1 hf.cont (by exact_mod_cast hn0) hg' inj hx.mem hm
      (fun x h => hM (mem_image_of_mem f h)) (hD.trans hb')
      ((mul_le_mul_of_nonneg_right (le_max_right D (M+1)) (by positivity : 0 ≤ (n:ℝ)/G)).trans hk)
      S loc (fun i h => (Finset.mem_filter.mp h).2.2)
    apply site_arith ht1 hc hm hg (hD.trans hb') htc
    exact hcnt.trans (pay.trans (add_le_add (by rw [← hn])
      ((loss P hP).trans (by linarith [show 0 ≤ c*T^2 by positivity]))))
  · intro P hP m t s b hb hk hbt Q
    have hb' := hd.trans hb
    obtain ⟨cert,cnt⟩ := sel X (not_not.mp he) P hP
    let S := Finset.univ.filter fun i : Fin n => SpotAt A B O G ⌊X i*G⌋₊ ∧ |drift X P (X i)| ≤ b
    have hcnt : c*b*T^2 ≤ S.card := cnt b hb' hbt
    have pay := slope_transfer (g := g) (A := A) (B := B) (a := a) Q s hP.1 hf.cont
      (by exact_mod_cast hn0) hg' inj hx.mem hm (fun x h => hM (mem_image_of_mem f h))
      (hD.trans hb') ((mul_le_mul_of_nonneg_right (le_max_right D (M+1))
        (by positivity : 0 ≤ (n:ℝ)/G)).trans hk) S (fun i h => (Finset.mem_filter.mp h).2.2)
      (fun i h l r he => cert l r _ 2 he (Finset.mem_filter.mp h).2.1 le_rfl)
    dsimp only at pay
    rw [show 16*b*G/(n:ℝ) = 16*b*G/T^3 by rw [hn]]
    apply slope_arith ht0 hm hg (hD.trans hb') hc (Nat.cast_nonneg _)
    exact hcnt.trans (pay.trans (add_le_add (by rw [← hn]) (by linarith [loss P hP])))

theorem site_supply_dens (hf : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ A B c D : ℝ, 0 < A ∧ A < B ∧ B < 1 ∧ (∀ x ∈ Icc A B, 0 < f x) ∧
      0 < c ∧ 1 ≤ D ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G →
        (iidLaw (densLaw f) n).real {X | ¬SiteSupply X f G A B c D} ≤ δ := by
  have := hf.prob
  obtain ⟨A,B,a,c,D,_,hA,hab,hB,hpos,hc,hd,h⟩ := joint_supply_dens hf hne
  refine ⟨A,B,c,D,hA,hab,hB,hpos,hc,hd,fun δ hδ => ?_⟩
  filter_upwards [h δ hδ] with n hh G hg
  refine le_trans ?_ (hh G hg)
  exact measureReal_mono fun X hx hpair => hx hpair.1

/-- Uniform in strip width and ties. The grid is deterministic.
No restriction on the zero set outside the selected interval. -/
theorem grid_site_supply (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ A B c D : ℝ, 0 < A ∧ A < B ∧ B < 1 ∧ (∀ x ∈ Icc A B, 0 < f x) ∧
      0 < c ∧ 1 ≤ D ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G →
        (iidLaw (densLaw f) n).real {X | ¬SiteSupply X f G A B c D} ≤ δ := by
  obtain ⟨x,hx,hx'⟩ := hne
  obtain ⟨A,B,c,D,hA,hab,hB,hpos,hc,hD,h⟩ :=
    site_supply_dens hf.dens ⟨x,hx,by rwa [ext_eq hx]⟩
  refine ⟨A,B,c,D,hA,hab,hB,?_,hc,hD,?_⟩
  · intro z hz
    have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hA.le.trans hz.1,hz.2.trans hB.le⟩
    simpa only [ext_eq hz'] using hpos z hz
  have hl {n : ℕ} (X : Fin n → ℝ) (P : Bins) : histLoss (ext f) X P = histLoss f X P := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le zero_le_one] at hz
    simp only [ext_eq hz]
  simpa only [hf.law_ext,SiteSupply,GridFit,hl] using h

theorem strip_scale {n G : ℕ} {D : ℝ} (hd : 1 ≤ D) (hn : 0 < n) (hG : 0 < G)
    (large : D^4 ≤ (n:ℝ)^(1/3:ℝ)) (lo : n^3 ≤ G^4) (up : G ≤ n^2) :
    let H := √((n:ℝ)/G*criticalSize n G)
    1 ≤ H ∧ (n:ℝ)/G ≤ H ∧ D*H ≤ (n:ℝ)^(1/3:ℝ) ∧
    H*G/(n:ℝ)^(1/3:ℝ) = criticalSize n G*gridOrder n G ∧ H*G/n ≤ criticalSize n G := by
  intro H
  let T := (n:ℝ)^(1/3:ℝ)
  have ht : 0 < T := by unfold T; positivity
  have ht3 : (n:ℝ) = T^3 := (cube_scale n).2.1
  have hg : (0:ℝ) < G := by positivity
  have hq := criticalSize_pos hn hG
  have h0 : 0 < H := by unfold H; positivity
  have hd0 : 0 < D := by linarith
  have h2 : H^2 = (n:ℝ)/G*criticalSize n G := sq_sqrt (by positivity)
  have h5 : H^5 = (n:ℝ)^2/G := by
    apply le_antisymm <;> apply le_of_sq_le_sq _ (by positivity) <;>
      rw [← pow_mul, Nat.mul_comm 5 2, pow_mul,h2,mul_pow,criticalSize_pow] <;>
      apply le_of_eq <;> field_simp
  have h1 : 1 ≤ H := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) h0.le
    rw [one_pow,h5,one_le_div hg]
    exact_mod_cast up
  have hν : (n:ℝ)/G ≤ H := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) h0.le
    rw [h5,div_pow]
    field_simp
    exact_mod_cast lo
  have h4 : H^4 ≤ (n:ℝ) := by
    refine le_of_mul_le_mul_right ?_ h0
    rw [← pow_succ,h5]
    convert mul_le_mul_of_nonneg_left hν (Nat.cast_nonneg n) using 1
    ring
  have hb : D*H ≤ T := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) ht.le
    rw [mul_pow]
    exact (mul_le_mul large h4 (by positivity) ht.le).trans_eq
      (by change T*(n:ℝ) = T^4; rw [ht3]; ring)
  have eq : H*G/T = criticalSize n G*gridOrder n G := by
    have ho := gridOrder_nonneg (n := n) (G := G)
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,mul_pow,h2,mul_pow,show criticalSize n G^2 * gridOrder n G^2 =
      criticalSize n G * (gridOrder n G^2 * criticalSize n G) by ring,
      gridOrder_sq hn hG ht ht3,ht3]
    field_simp
  refine ⟨h1,hν,hb,eq,?_⟩
  calc H*G/n ≤ H^2*G/n := by gcongr; nlinarith
    _ = criticalSize n G := by rw [h2]; field_simp

/-- At the critical width the site count contains exactly one factor of
the critical bin length beyond the conjectured occupied count. -/
theorem SiteSupply.critical {n G : ℕ} {X : Fin n → ℝ} {A B c D : ℝ}
    (h : SiteSupply X f G A B c D) (hd : 1 ≤ D) (hn : 0 < n)
    (large : D^4 ≤ (n:ℝ)^(1/3:ℝ)) (lo : n^3 ≤ G^4) (up : G ≤ n^2)
    (P : Bins) (hp : GridFit f X G P) :
    let H := √((n:ℝ)/G*criticalSize n G)
    c*D*criticalSize n G*gridOrder n G ≤
      (stripSites X P G ⌈A*G⌉₊ ⌊B*G⌋₊ (4*(D*H))).card := by
  intro H
  obtain ⟨h1,hν,hb,eq,_⟩ := strip_scale hd hn (gridFit_pos hp) large lo up
  have hd0 : 0 < D := by linarith
  refine le_trans (le_of_eq ?_) (h P hp (D*H) (le_mul_of_one_le_right hd0.le h1)
    (mul_le_mul_of_nonneg_left hν hd0.le) hb)
  unfold H
  linear_combination -c*D*eq

/-- At critical width the charge per occupied bin is O(q) for any fixed
multiple of q removed at the two ends. The inequality holds for all Q. -/
theorem SlopeSupply.critical {n G : ℕ} {X : Fin n → ℝ} {A B a c D : ℝ}
    (h : SlopeSupply X f g G A B a c D) (hd : 1 ≤ D) (hn : 0 < n)
    (large : D^4 ≤ (n:ℝ)^(1/3:ℝ)) (lo : n^3 ≤ G^4) (up : G ≤ n^2)
    (P : Bins) (hp : GridFit f X G P) {m : ℕ} {t : ℕ → ℕ} (s : GridSeq P G m t) (Q : ℕ) :
    let H := √((n:ℝ)/G*criticalSize n G)
    c*D*criticalSize n G*gridOrder n G ≤ (16*D*criticalSize n G + 2*Q)*occupied X P +
      slopeCount X P g A B a G m t Q (4*(D*H)) := by
  intro H
  obtain ⟨h1,hν,hb,eq,edge⟩ := strip_scale hd hn (gridFit_pos hp) large lo up
  have hd0 : 0 < D := by linarith
  have hs := h P hp m t s (D*H) (le_mul_of_one_le_right hd0.le h1)
    (mul_le_mul_of_nonneg_left hν hd0.le) hb Q
  refine le_trans (le_of_eq ?_) (hs.trans (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) (Nat.cast_nonneg _)) le_rfl))
  · unfold H
    linear_combination -c*D*eq
  · unfold H
    convert mul_le_mul_of_nonneg_left edge (by positivity : 0 ≤ 16*D) using 1
    ring

/-- Uniform in strip width, trimming distance and tied fits. The derivative
of the extension by constants is used only inside the positive interval. -/
theorem grid_slope_supply (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ A B a c D : ℝ, a ≠ 0 ∧ 0 < A ∧ A < B ∧ B < 1 ∧ (∀ x ∈ Icc A B, 0 < f x) ∧
      0 < c ∧ 1 ≤ D ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G →
        (iidLaw (densLaw f) n).real
          {X | ¬SlopeSupply X f ((Ioc (0:ℝ) 1).indicator (deriv f)) G A B a c D} ≤ δ := by
  have := hf.prob
  obtain ⟨x,hx,hx'⟩ := hne
  obtain ⟨A,B,a,c,D,ha,hA,hab,hB,hpos,hc,hD,h⟩ :=
    joint_supply_dens hf.dens ⟨x,hx,by rwa [ext_eq hx]⟩
  refine ⟨A,B,a,c,D,ha,hA,hab,hB,?_,hc,hD,?_⟩
  · intro z hz
    have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hA.le.trans hz.1,hz.2.trans hB.le⟩
    simpa only [ext_eq hz'] using hpos z hz
  have hl {n : ℕ} (X : Fin n → ℝ) (P : Bins) : histLoss (ext f) X P = histLoss f X P := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le zero_le_one] at hz
    simp only [ext_eq hz]
  intro δ hδ
  filter_upwards [h δ hδ] with n hh G hg
  have h' := hh G hg
  simp only [hf.law_ext,SlopeSupply,GridFit,hl] at h' ⊢
  refine le_trans ?_ h'
  exact measureReal_mono fun X hx hpair => hx hpair.2

end OracleCount.GridH1
