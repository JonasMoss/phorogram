module

public import PseudoRegular.WindowNear
import Mathlib.Tactic

open Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
variable {m j : ℕ}

def ScanRun.phase (r : ScanRun m j) : ℝ := (↑((j-r.i)%r.w):ℝ)/r.w

def ScanRun.freq (r : ScanRun m j) (δ : ℝ) := 1 / ((r.w:ℝ)*δ)

def ScanRun.leftLen (r : ScanRun m j) (δ : ℝ) := (↑(j-r.i):ℝ)*δ

def ScanRun.nearBand (r : ScanRun m j) (δ L A : ℝ) :=
  L ≤ r.len δ ∧ r.len δ ≤ 2*L ∧ r.gap δ ≤ A*√(L*log L)

private def phaseRadius (A L : ℝ) := √(2*A/binRate * √(log L/L))

private theorem phase_card {A K ε : ℝ} (ha : 0 < A) (hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, K * phaseRadius A L * L ≤ L^(3/4+ε)/2 := by
  have hv := binRate_pos
  have he' : 0 < 4*ε := by positivity
  have ht := ((isLittleO_log_rpow_atTop he').const_mul_left
    (16*K^4*(2*A/binRate)^2)).bound zero_lt_one
  filter_upwards [ht,eventually_gt_atTop 1] with L hl hL
  have h0 : 0 < L := by linarith
  have hg := log_pos hL
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul] at hl
  have hr : (phaseRadius A L)^4 = (2*A/binRate)^2 * (log L/L) := by
    unfold phaseRadius
    rw [show 4=2*2 by rfl,pow_mul,sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
  have hq : (L^(3/4+ε))^4 = L^3 * L^(4*ε) := by
    rw [← Real.rpow_mul_natCast h0.le,show (3/4+ε)*(↑(4:ℕ)) = (↑(3:ℕ))+4*ε by push_cast; ring,
      Real.rpow_add h0,Real.rpow_natCast]
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [mul_pow,mul_pow,div_pow,hq,hr]
  field_simp at hl ⊢
  linarith

private def phaseBin (D x : ℝ) : Fin (⌊D⌋₊+1) :=
  ⟨min ⌊D⌋₊ ⌊x⌋₊,Nat.lt_succ_of_le (min_le_left _ _)⟩

private theorem phaseBin_close {D x y s : ℝ} (hs : 0 < s)
    (hx : 0 ≤ x ∧ x ≤ D*s) (hy : 0 ≤ y ∧ y ≤ D*s)
    (h : phaseBin D (x/s) = phaseBin D (y/s)) : |x-y| ≤ s := by
  have hx' := Nat.floor_mono ((div_le_iff₀ hs).mpr hx.2)
  have hy' := Nat.floor_mono ((div_le_iff₀ hs).mpr hy.2)
  have he := congrArg Fin.val h
  simp only [phaseBin,min_eq_right hx',min_eq_right hy'] at he
  have h1 := Nat.floor_le (div_nonneg hx.1 hs.le)
  have h2 := Nat.lt_floor_add_one (x/s)
  rw [he] at h1 h2
  rw [abs_sub_le_iff]
  constructor
  · have hu : x/s - y/s ≤ 1 := by linarith [Nat.floor_le (div_nonneg hy.1 hs.le)]
    rw [← sub_div,div_le_iff₀ hs,one_mul] at hu
    exact hu
  · have hu : y/s - x/s ≤ 1 := by linarith [Nat.lt_floor_add_one (y/s)]
    rw [← sub_div,div_le_iff₀ hs,one_mul] at hu
    exact hu

theorem ScanRun.freq_ratio (r : ScanRun m j) {δ : ℝ} (hd : 0 < δ) :
    r.freq δ * r.ratio δ = binRate := by
  have hw := r.hw
  unfold freq ratio
  field_simp

private theorem phase_freq {A L δ : ℝ} (hd : 0 < δ) (hl : 0 < L)
    (hr : phaseRadius A L ≤ 1/2) (r : ScanRun m j) (h : r.nearBand δ L A) :
    |r.freq δ - binRate| ≤ 2*binRate*phaseRadius A L := by
  have hv := binRate_pos
  have hw := r.hw
  have hp : 0 ≤ r.freq δ := by unfold ScanRun.freq; positivity
  have ht : |r.ratio δ - 1| ≤ phaseRadius A L := by
    unfold phaseRadius
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    exact r.near_width hd hl h.1 h.2.2
  have hx : 1/2 ≤ r.ratio δ := by linarith [(abs_le.mp ht).1]
  have he := r.freq_ratio hd
  have hy : r.freq δ ≤ 2*binRate := by nlinarith
  rw [show r.freq δ - binRate = -(r.freq δ*(r.ratio δ-1)) by linarith,
    abs_neg,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul hy ht (abs_nonneg _) (by positivity)

private theorem phase_bounds {L δ h : ℝ} (hd : 0 < δ)
    (hh : 0 < h) (r : ScanRun m j) (hr : r.len δ ≤ 2*L) :
    (0 ≤ r.leftLen δ ∧ r.leftLen δ ≤ (2/h)*(h*L)) ∧
    (0 ≤ r.len δ ∧ r.len δ ≤ (2/h)*(h*L)) ∧
    (0 ≤ r.phase ∧ r.phase ≤ (2/h)*h) := by
  have hs : r.leftLen δ ≤ r.len δ := by
    unfold ScanRun.leftLen ScanRun.len
    have := r.right
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j-r.i ≤ r.q*r.w by omega)) hd.le
  rw [show 2/h*(h*L) = 2*L by field_simp,div_mul_cancel₀ _ hh.ne']
  have hw := r.hw
  refine ⟨⟨by unfold ScanRun.leftLen; positivity,hs.trans hr⟩,
    ⟨hd.le.trans (r.bounds hd).1,hr⟩,by unfold ScanRun.phase; positivity,?_⟩
  apply le_trans (b := 1) _ (by norm_num)
  unfold ScanRun.phase
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (Nat.mod_lt (j-r.i) hw).le

/-- Four-coordinate encoding on any bounded frequency interval. -/
theorem phase_encode {L δ h D : ℝ} (hd : 0 < δ) (hl : 0 < L) (hh : 0 < h)
    (F : ℝ) (m j : ℕ) :
    ∃ (N : ℕ) (f : ScanRun m j → Fin N),
      N = (⌊2/h⌋₊+1)*((⌊2/h⌋₊+1)*((⌊2/h⌋₊+1)*(⌊D⌋₊+1))) ∧
      ∀ r s, r.len δ ≤ 2*L → s.len δ ≤ 2*L →
      (0 ≤ r.freq δ-F ∧ r.freq δ-F ≤ D*(h/L)) →
      (0 ≤ s.freq δ-F ∧ s.freq δ-F ≤ D*(h/L)) →
      f r = f s → |r.leftLen δ-s.leftLen δ| ≤ h*L ∧ |r.len δ-s.len δ| ≤ h*L ∧
        |r.phase-s.phase| ≤ h ∧ |r.freq δ-s.freq δ| ≤ h/L := by
  let M := ⌊2/h⌋₊+1
  let B := Fin M × Fin M × Fin M × Fin (⌊D⌋₊+1)
  let code : ScanRun m j → B := fun r =>
    (phaseBin (2/h) (r.leftLen δ/(h*L)),phaseBin (2/h) (r.len δ/(h*L)),
      phaseBin (2/h) (r.phase/h),phaseBin D ((r.freq δ-F)/(h/L)))
  refine ⟨Fintype.card B, fun r => Fintype.equivFin B (code r), ?_, ?_⟩
  · simp only [B,Fintype.card_prod,Fintype.card_fin,M]
  intro r s hr hs hf hg eq
  have hcode := (Fintype.equivFin B).injective eq
  have h1 := congrArg (fun z : B => z.1) hcode
  have h2 := congrArg (fun z : B => z.2.1) hcode
  have h3 := congrArg (fun z : B => z.2.2.1) hcode
  have h4 := congrArg (fun z : B => z.2.2.2) hcode
  obtain ⟨hr1,hr2,hr3⟩ := phase_bounds hd hh r hr
  obtain ⟨hs1,hs2,hs3⟩ := phase_bounds hd hh s hs
  refine ⟨phaseBin_close (by positivity) hr1 hs1 h1,phaseBin_close (by positivity) hr2 hs2 h2,
    phaseBin_close hh hr3 hs3 h3,?_⟩
  simpa only [sub_sub_sub_cancel_right] using
    phaseBin_close (show 0 < h/L by positivity) hf hg h4

/-- For a fixed tolerance the two endpoints and the phase cost a bounded
number of boxes. Only the frequency contributes to the exponent 3/4. -/
theorem phase_boxes {A h ε : ℝ} (ha : 0 < A) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → ∀ m j : ℕ,
      ∃ (N : ℕ) (f : ScanRun m j → Fin N), (N:ℝ) ≤ L^(3/4+ε) ∧
        ∀ r s, r.nearBand δ L A → s.nearBand δ L A → f r = f s →
          |r.leftLen δ-s.leftLen δ| ≤ h*L ∧ |r.len δ-s.len δ| ≤ h*L ∧
          |r.phase-s.phase| ≤ h ∧ |r.freq δ-s.freq δ| ≤ h/L := by
  have hv := binRate_pos
  let M := ⌊2/h⌋₊+1
  let c := (M:ℝ)*((M:ℝ)*M)
  have hc : 0 < c := by unfold c M; positivity
  have ht := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.sqrt).const_mul (2*A/binRate)).sqrt
  rw [sqrt_zero,mul_zero,sqrt_zero] at ht
  have hc' := tendsto_rpow_atTop (show 0 < 3/4+ε by positivity)
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    hc'.eventually (eventually_ge_atTop (2*c)), eventually_gt_atTop 0,
    phase_card ha (show 0 < c*4*binRate/h by positivity) he] with L hL hC hl hK
  intro δ hd m j
  let D := 4*binRate*phaseRadius A L*L/h
  let F := binRate-2*binRate*phaseRadius A L
  obtain ⟨N,f,hN,hf⟩ := phase_encode (D := D) hd hl hh F m j
  refine ⟨N,f,?_,?_⟩
  · change N = M*(M*(M*(⌊D⌋₊+1))) at hN
    rw [hN]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hD : 0 ≤ D := by unfold D phaseRadius; positivity
    calc
      _ = c*((⌊D⌋₊:ℝ)+1) := by unfold c; ring
      _ ≤ c*(D+1) := by gcongr; exact Nat.floor_le hD
      _ = c*4*binRate/h*phaseRadius A L*L + c := by unfold D; ring
      _ ≤ _ := by linarith
  intro r s hr hs eq
  have hg (u : ScanRun m j) (hu : u.nearBand δ L A) :
      0 ≤ u.freq δ-F ∧ u.freq δ-F ≤ D*(h/L) := by
    have hb := abs_le.mp (phase_freq hd hl (le_of_lt hL) u hu)
    rw [show D*(h/L) = 4*binRate*phaseRadius A L by unfold D; field_simp]
    unfold F
    constructor <;> linarith
  exact hf r s hr.2.1 hs.2.1 (hg r hr) (hg s hs) eq

end OracleCount.PseudoRegular
