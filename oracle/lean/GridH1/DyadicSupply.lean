module

public import GridH1.CertifiedBlocks
public import GridH1.NearNodes

/-! # Certified supply from dyadic cells of small drift

Charge the short blocks only to probability-time cells containing selected
observations. At a fixed dyadic depth N the expected number of these cells
is at most a constant times T² / √(n width(N)), where T = n^(1/3). Thus the
charge can be absorbed once n width(N) is large enough for the failure budget.
The event works simultaneously for all minimizers, radii and trimmings. -/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral GeneralPilot

variable {f g : ℝ → ℝ} {lam M : ℝ}

def DyadicSupply {n : ℕ} (X : Fin n → ℝ) (f g : ℝ → ℝ) (G N : ℕ)
    (A B a : ℝ) (O : Set ℝ) (lam M c D : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ m t, GridSeq P G m t → ∀ b : ℝ,
    D ≤ b → (M+1)*((n:ℝ)/G) ≤ b → b ≤ (n:ℝ)^(1/3:ℝ) → b ≤ √(n*width N) →
    ∀ (Q d : ℕ) (w : ℝ), 4*b ≤ Q*((n:ℝ)/G) → 0 < d →
      ((d:ℝ)+2)/G ≤ w → width N ≤ lam*((d:ℝ)-1)/G →
      c*b*G/(n:ℝ)^(1/3:ℝ) ≤ 6*Q*occupied X P +
        certifiedCount X P f g A B a O G m t Q (4*b) w

private theorem absorb_cells {T u K c δ : ℝ} (ht : 0 < T) (hu : 0 < u) (hc : 0 < c)
    (hδ : 0 < δ) (depth : (72*K/(δ*c))^2 ≤ T^3*u) :
    K*√(T/u) ≤ c/24*T^2*(δ/3) := by
  have h1 := le_sqrt_of_sq_le depth
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : √(T^3*u)*√(T/u) = T^2 := by
    rw [← sqrt_mul (by positivity), show T^3*u*(T/u) = (T^2)^2 by field_simp,
      sqrt_sq (sq_nonneg _)]
  have h3 := mul_le_mul_of_nonneg_right h1 (sqrt_nonneg (T/u))
  rw [mul_right_comm _ (δ*c), h2] at h3
  linarith

private theorem supply_arith {T b c M G m z Q : ℝ} (ht : 0 < T) (hm : 0 ≤ M)
    (hg : 0 < G) (hb : 0 < b) (hm' : 0 ≤ m) (hq : 4*b ≤ Q*(T^3/G))
    (h : c*b*T^2 ≤ (16*b + 2*Q*((M+1)*(T^3/G)))*m + z*((M+1)*(T^3/G)) + c*b*T^2/2) :
    c/(2*(M+1))*b*G/T ≤ 6*Q*m + z := by
  have hp : 4*b ≤ Q*((M+1)*(T^3/G)) := by
    rw [mul_left_comm]
    exact hq.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (M+1)*(T^3/G))
  rw [show c/(2*(M+1))*b*G/T*((M+1)*(T^3/G)) = c*b*T^2/2 by field_simp]
  linarith only [h,mul_le_mul_of_nonneg_right hp hm']

set_option maxHeartbeats 1200000 in
theorem dyadic_supply_dens (hf : PosDens f g lam) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) :
    ∃ (a lo hi A B : ℝ) (O : Set ℝ) (c D : ℝ),
      OracleCount.Calm g a A B O ∧ a ≠ 0 ∧ 0 < A ∧ B < 1 ∧ Spot f lo hi A B ∧
      0 < c ∧ 1 ≤ D ∧ ∀ δ > 0, ∃ L : ℝ, 2 ≤ L ∧ ∀ᶠ n : ℕ in atTop,
        ∀ G N : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G → L ≤ n*width N →
        (iidLaw (densLaw f) n).real {X | ¬DyadicSupply X f g G N A B a O lam M c D} ≤ δ := by
  have := hf.prob
  have hm : 0 ≤ M := (hf.fpos 0).le.trans (bound 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨a,lo,hi,A,B,O,c,D,_,_,_,_,_,calm,ha,hA,hB,_,sp,hc,hD,strip⟩ :=
    strip_spot_full hf.toDens hne
  obtain ⟨K,_,nodes⟩ := grid_near_nodes hf
  refine ⟨a,lo,hi,A,B,O,c/(2*(M+1)),D,calm,ha,hA,hB,sp,by positivity,hD,?_⟩
  intro δ hδ
  refine ⟨max 2 ((72*K/(δ*c))^2),le_max_left _ _,?_⟩
  let γ := c/(4*(M+2))
  have gp : 0 < γ := by positivity
  let C := 4*(∫ x in (0:ℝ)..1, g x ^ 2) + 4
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [strip (δ/3) (by positivity),ht.eventually_ge_atTop 2,
    ht.eventually_ge_atTop (3*C/(δ*γ))] with n supply ht2 htδ G N hG hN
  let T := (n:ℝ)^(1/3:ℝ)
  have ht0 : 0 < T := by unfold T; linarith
  have hn : (n:ℝ) = T^3 := (cube_scale n).2.1
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have htg : T ≤ G := (le_mul_of_one_le_left ht0.le hD).trans hG
  have hg := ht0.trans_le htg
  have hg' : 0 < G := by exact_mod_cast hg
  obtain ⟨E,_,hE,sel⟩ := supply G hG
  obtain ⟨Y,_,hY,hiY,hYm,cheap⟩ := grid_cheap_all hf.toDens (by linarith) hn htg
  obtain ⟨Z,hiZ,hZ,hZm,near⟩ := nodes n T ht2 hn G N htg (le_max_left _ _ |>.trans hN)
  let μ := iidLaw (densLaw f) n
  have htail : μ.real {X | γ*T^2 ≤ Y X} ≤ δ/3 := by
    refine le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ hY) hiY _).trans (hYm.trans ?_)) (by positivity : 0 < γ*T^2)
    rw [div_le_iff₀ (by positivity)] at htδ
    change C*T ≤ _
    change 3*C ≤ T*(δ*γ) at htδ
    linarith [mul_le_mul_of_nonneg_right htδ ht0.le]
  have ztail : μ.real {X | c/24*T^2 ≤ Z X} ≤ δ/3 := by
    refine le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ hZ) hiZ _).trans (hZm.trans ?_)) (by positivity : 0 < c/24*T^2)
    apply absorb_cells ht0 (width_pos N) hc hδ
    rw [← hn]
    exact (le_max_right _ _).trans hN
  refine le_trans (b := μ.real (Eᶜ ∪ {X | γ*T^2 ≤ Y X} ∪ {X | c/24*T^2 ≤ Z X})) ?_
    ((measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans
      (add_le_add hE htail)) ztail).trans (by linarith)))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hf.reg n, near] with X hx hnear hbad
  by_contra hno
  obtain ⟨he',hz⟩ := not_or.mp hno
  obtain ⟨he,hy⟩ := not_or.mp he'
  apply hbad
  intro P hP m t s b hb hk hbt hbn Q d w hq hd hw depth
  have inj : Function.Injective X := fun i j hij =>
    hx.inj (show prim f (X i) = prim f (X j) by rw [hij])
  have loss : (n:ℝ)*lossOf f X P ≤ γ*T^2 := by
    obtain ⟨R,hR,hcheap⟩ := cheap X
    exact (mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont hP hR) hn0.le).trans
      (hcheap.trans (not_le.mp hy).le)
  have b1 := hD.trans hb
  have bp : 0 < b := by linarith
  obtain ⟨cert,cnt⟩ := sel X (not_not.mp he) P hP
  let S := Finset.univ.filter fun i : Fin n => SpotAt A B O G ⌊X i*G⌋₊ ∧ |drift X P (X i)| ≤ b
  have hcnt : c*b*T^2 ≤ S.card := (cnt b hb hbt).2
  have pay := certified_transfer_dyadic (A := A) (B := B) (a := a) (O := O) Q N hd hw s hP.1
    hf depth (by exact_mod_cast hn0) hg' inj hx.mem hm bound b1 hk
    S (fun i h => (Finset.mem_filter.mp h).2.1) (fun i h => (Finset.mem_filter.mp h).2.2)
    (fun i h l r he => cert l r _ 2 he (Finset.mem_filter.mp h).2.1 le_rfl)
  have hits : ∀ x ∈ S.image X, x ∈ Ioc (0:ℝ) 1 ∧ |drift X P x| ≤ √(n*width N) := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨⟨(hx.mem i).1,(hx.mem i).2.le⟩,(Finset.mem_filter.mp hi).2.2.trans hbn⟩
  have leaves := (hnear P hP (S.image X) hits).1
  rw [Finset.image_image] at leaves
  have charge : 6*b*(S.image fun i => cellOf N (prim f (X i))).card ≤ c*b*T^2/4 := by
    refine (mul_le_mul_of_nonneg_left (leaves.trans (not_le.mp hz).le) (by positivity : 0 ≤ 6*b)).trans_eq ?_
    ring
  have err : (M+2)*n*lossOf f X P ≤ c*b*T^2/4 := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left loss (by positivity : 0 ≤ M+2)).trans ?_
    calc
      _ = c*T^2/4 := by unfold γ; field_simp
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right b1 (by positivity : 0 ≤ c*T^2)]
  refine supply_arith ht0 hm hg bp (Nat.cast_nonneg _) (by rwa [← hn]) ?_
  rw [← hn]
  dsimp only at pay
  linarith only [hcnt,pay,charge,err]

/-- Choose the block size from the witness radius. No lower bound on w T²
is needed when the dyadic length is small compared with the radius. -/
theorem DyadicSupply.apply_width {n G N m : ℕ} {X : Fin n → ℝ} {P : Bins}
    {t : ℕ → ℕ} {A B a c D w b : ℝ} {O : Set ℝ}
    (supply : DyadicSupply X f g G N A B a O lam M c D) (fit : GridFit f X G P)
    (seq : GridSeq P G m t) (hb : D ≤ b) (hk : (M+1)*((n:ℝ)/G) ≤ b)
    (hbt : b ≤ (n:ℝ)^(1/3:ℝ)) (hbn : b ≤ √(n*width N))
    (Q : ℕ) (hq : 4*b ≤ Q*((n:ℝ)/G)) (hl : 0 < lam) (hw : 8 ≤ w*G)
    (depth : width N ≤ lam*w/4) :
    c*b*G/(n:ℝ)^(1/3:ℝ) ≤ 6*Q*occupied X P +
      certifiedCount X P f g A B a O G m t Q (4*b) w := by
  let d := ⌊w*G/2⌋₊
  have hg : (0:ℝ) < G := by exact_mod_cast gridFit_pos fit
  have hlo : w*G/4 ≤ (d:ℝ)-1 := by unfold d; linarith [Nat.lt_floor_add_one (w*G/2)]
  have hd : (0:ℝ) < d := by linarith
  refine supply P fit m t seq b hb hk hbt hbn Q d w hq (by exact_mod_cast hd)
    ((div_le_iff₀ hg).mpr ?_) (depth.trans ((le_div_iff₀ hg).mpr ?_))
  · unfold d
    linarith [Nat.floor_le (by linarith : 0 ≤ w*G/2)]
  · linarith only [mul_le_mul_of_nonneg_left hlo hl.le]

end OracleCount.GridH1
