module
public import GridH1.CertifiedBlocks

/-! Simultaneous certified supply, with explicit short-block overhead.
The event works for every minimizer, trimming and strip radius. -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral GeneralPilot

variable {f g : ℝ → ℝ}

def CertifiedSupply {n : ℕ} (X : Fin n → ℝ) (f g : ℝ → ℝ) (G : ℕ)
    (A B a : ℝ) (O : Set ℝ) (c D : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ m t, GridSeq P G m t → ∀ b : ℝ,
    D ≤ b → D*((n:ℝ)/G) ≤ b → b ≤ (n:ℝ)^(1/3:ℝ) → ∀ (Q J : ℕ) (w : ℝ),
    0 < J → ((J:ℝ)+2)/G ≤ w → 24*((G:ℝ)/J) ≤ c*((n:ℝ)^(1/3:ℝ))^2 →
    c*b*G/(n:ℝ)^(1/3:ℝ) ≤ (16*b*G/n + 2*Q)*occupied X P +
      certifiedCount X P f g A B a O G m t Q (4*b) w

private theorem certified_arith {T b c M G m z Q : ℝ} (ht : 0 < T) (hm : 0 ≤ M)
    (hg : 0 < G) (hb : 1 ≤ b) (hc : 0 < c) (hm' : 0 ≤ m)
    (h : c*b*T^2 ≤ (16*b + 2*Q*((M+1)*(T^3/G)))*m + z*((M+1)*(T^3/G)) + c*b*T^2/2) :
    c/(2*(M+1))*b*G/T ≤ (16*b*G/T^3 + 2*Q)*m + z := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (M+1)*(T^3/G))
  rw [show c/(2*(M+1))*b*G/T*((M+1)*(T^3/G)) = c*b*T^2/2 by field_simp,
    add_mul,mul_right_comm _ m,add_mul,
    show 16*b*G/T^3*((M+1)*(T^3/G)) = 16*b*(M+1) by field_simp]
  have : 0 ≤ b := by linarith
  linarith [show 0 ≤ b*M*m by positivity]

set_option maxHeartbeats 1200000 in
theorem certified_supply_dens (hf : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ (a lo hi A B : ℝ) (O : Set ℝ) (M c D : ℝ),
      OracleCount.Calm g a A B O ∧ a ≠ 0 ∧ 0 < A ∧ B < 1 ∧ Spot f lo hi A B ∧
      0 ≤ M ∧ (∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) ∧ 0 < c ∧ 1 ≤ D ∧
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G →
        (iidLaw (densLaw f) n).real {X | ¬CertifiedSupply X f g G A B a O c D} ≤ δ := by
  have := hf.prob
  obtain ⟨a,lo,hi,A,B,O,c,D,_,_,_,_,_,calm,ha,hA,hB,_,sp,hc,hD,strip⟩ := strip_spot_full hf hne
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hf.cont.continuousOn
  have hab := sp.lt
  have hm : 0 ≤ M := sp.pos.le.trans ((sp.lower A ⟨le_rfl,hab.le⟩).trans
    (hM (mem_image_of_mem f (show A ∈ Icc (0:ℝ) 1 from ⟨hA.le,by linarith⟩))))
  let D' := max D (M+1)
  have hd := le_max_left D (M+1)
  let c' := c/(2*(M+1))
  have cp : 0 < c' := by unfold c'; positivity
  have le : c' ≤ c := div_le_self hc.le (by linarith)
  let γ := c/(4*(M+2))
  have gp : 0 < γ := by unfold γ; positivity
  refine ⟨a,lo,hi,A,B,O,M,c',D',calm,ha,hA,hB,sp,hm,fun x h => hM (mem_image_of_mem f h),
    cp,hD.trans hd,?_⟩
  intro δ hδ
  let C := 4*(∫ x in (0:ℝ)..1, g x ^ 2) + 4
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [strip (δ/2) (by positivity),ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (2*C/(δ*γ))] with n supply ht1 htδ G hG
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
  have htail : μ.real {X | γ*T^2 ≤ Y X} ≤ δ/2 := by
    refine le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ hY) hiY _).trans (hYm.trans ?_)) (by positivity : 0 < γ*T^2)
    rw [div_le_iff₀ (by positivity)] at htδ
    change C*T ≤ _
    change 2*C ≤ T*(δ*γ) at htδ
    linarith [mul_le_mul_of_nonneg_right htδ ht0.le]
  refine le_trans (b := μ.real (Eᶜ ∪ {X | γ*T^2 ≤ Y X})) ?_
    ((measureReal_union_le _ _).trans (by linarith))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hf.reg n] with X hx hbad
  by_contra hno
  obtain ⟨he,hy⟩ := not_or.mp hno
  apply hbad
  have inj : Function.Injective X := fun i j hij => hx.inj (show prim f (X i) = prim f (X j) by rw [hij])
  have loss (P) (hP : GridFit f X G P) : (n:ℝ)*lossOf f X P ≤ γ*T^2 := by
    obtain ⟨Q,hQ,hcheap⟩ := cheap X
    exact (mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont hP hQ) hn0.le).trans
      (hcheap.trans (not_le.mp hy).le)
  intro P hP m t s b hb hk hbt Q J w hJ hw tiny
  have hb' := hd.trans hb
  have b1 := hD.trans hb'
  have bp : 0 < b := by linarith
  obtain ⟨cert,cnt⟩ := sel X (not_not.mp he) P hP
  let S := Finset.univ.filter fun i : Fin n => SpotAt A B O G ⌊X i*G⌋₊ ∧ |drift X P (X i)| ≤ b
  have hcnt : c*b*T^2 ≤ S.card := (cnt b hb' hbt).2
  have pay := certified_transfer (g := g) (A := A) (B := B) (a := a) (O := O) Q hJ hw s hP.1 hf.cont
    (by exact_mod_cast hn0) hg' inj hx.mem hm (fun x h => hM (mem_image_of_mem f h))
    b1 ((mul_le_mul_of_nonneg_right (le_max_right D (M+1)) (by positivity : 0 ≤ (n:ℝ)/G)).trans hk)
    S (fun i h => (Finset.mem_filter.mp h).2.1) (fun i h => (Finset.mem_filter.mp h).2.2)
    (fun i h l r he => cert l r _ 2 he (Finset.mem_filter.mp h).2.1 le_rfl)
  have charge : 6*b*((G:ℝ)/J) ≤ c*b*T^2/4 := by
    have h : 24*((G:ℝ)/J) ≤ c*T^2 := tiny.trans (mul_le_mul_of_nonneg_right le (by positivity))
    linarith only [mul_le_mul_of_nonneg_right h bp.le]
  have err : (M+2)*n*lossOf f X P ≤ c*b*T^2/4 := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (loss P hP) (by positivity : 0 ≤ M+2)).trans ?_
    calc
      _ = c*T^2/4 := by unfold γ; field_simp
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right b1 (by positivity : 0 ≤ c*T^2)]
  rw [show 16*b*G/(n:ℝ) = 16*b*G/T^3 by rw [hn]]
  apply certified_arith ht0 hm hg b1 hc (Nat.cast_nonneg _)
  rw [← hn]
  dsimp only at pay
  linarith only [hcnt,pay,charge,err]

/-- Choose the block size from the witness radius. The two extra requirements
are automatic at w = n^(-5/8) and G comparable to n^(4/3). -/
theorem CertifiedSupply.apply_width {n G m : ℕ} {X : Fin n → ℝ} {P : Bins}
    {t : ℕ → ℕ} {A B a c D w b : ℝ} {O : Set ℝ}
    (supply : CertifiedSupply X f g G A B a O c D) (fit : GridFit f X G P)
    (seq : GridSeq P G m t) (hb : D ≤ b) (hk : D*((n:ℝ)/G) ≤ b)
    (hbt : b ≤ (n:ℝ)^(1/3:ℝ)) (Q : ℕ) (hw : 4 ≤ w*G)
    (cost : 96 ≤ w*(c*((n:ℝ)^(1/3:ℝ))^2)) :
    c*b*G/(n:ℝ)^(1/3:ℝ) ≤ (16*b*G/n + 2*Q)*occupied X P +
      certifiedCount X P f g A B a O G m t Q (4*b) w := by
  let J := ⌊w*G/2⌋₊
  have hg : (0:ℝ) < G := by exact_mod_cast gridFit_pos fit
  have wp : 0 < w := pos_of_mul_pos_left (by linarith : 0 < w*G) hg.le
  have jl : w*G/4 ≤ (J:ℝ) := by unfold J; linarith [Nat.lt_floor_add_one (w*G/2)]
  have jp : (0:ℝ) < J := lt_of_lt_of_le (by positivity) jl
  refine supply P fit m t seq b hb hk hbt Q J w (by exact_mod_cast jp)
    ((div_le_iff₀ hg).mpr ?_) ?_
  · unfold J
    linarith [Nat.floor_le (by positivity : 0 ≤ w*G/2)]
  · calc
      _ ≤ 24*((G:ℝ)/(w*G/4)) := by gcongr
      _ = 96/w := by field_simp; ring
      _ ≤ _ := (div_le_iff₀ wp).mpr (by rwa [mul_comm _ w])

end OracleCount.GridH1
