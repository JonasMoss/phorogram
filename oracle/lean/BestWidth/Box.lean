module
public import BestWidth.Charge
import Mathlib.Tactic

/-! A fit with a small loss has its width and price in a compact set. The statement holds for one path,
given a bound for the toll and bounds for two best costs. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {d p q s L : ℝ} {W : Path} {l : List Bin}

/-- The limit of `best d p q L`/L. -/
def limitCost (d p q : ℝ) : ℝ := H (d^(3/2:ℝ)) p q/d

/-- The bins l are within s of the best score at width d and price p. -/
def NearBest (s L : ℝ) (W : Path) (d p : ℝ) (l : List Bin) : Prop :=
  Wide d 0 L l ∧ ∀ k, Wide d 0 L k → total (cost W 1 p 0) l ≤ total (cost W 1 p 0) k+s

/-- The best cost at price p and smaller widths is below the cost at price p' ≥ p and larger widths. -/
theorem NearBest.upper (h : NearBest s L W d p l) {d' p' : ℝ} (hd : 0 < d') (hdd : d ≤ d') (hL : d' ≤ L)
    (hpp : p ≤ p') : total (cost W 1 p 0) l ≤ best d' p' 0 L W+s := by
  obtain ⟨k,hk,he⟩ := best_attained' hd hL p' 0 W
  refine (h.2 k (hk.mono hdd)).trans (add_le_add_left ?_ s)
  rw [← he,price_split W p,price_split W p']
  have : p*(k.length:ℝ) ≤ p'*k.length := by gcongr
  linarith

theorem tiny_width (hp : 0 ≤ p) (B : ℝ) : ∃ d, 0 < d ∧ d ≤ 1 ∧ limitCost d p 0 ≤ -B := by
  obtain ⟨K,hK,_,hm⟩ := WidthLog.horizon hp
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hB : 0 ≤ |B| := abs_nonneg B
  let d := 1/((K:ℝ)*(2*|B|+1))
  have hd : 0 < d := by unfold d; positivity
  have h1 : d*K*(2*|B|+1) = 1 := by unfold d; field_simp
  have h2 : d*K ≤ 1 := by nlinarith [mul_pos hd (by linarith : (0:ℝ) < K)]
  have h3 : d ≤ 1 := by nlinarith
  refine ⟨d,hd,h3,?_⟩
  have g1 := WidthLog.H_le_mean (d^(3/2:ℝ)) hp hK
  have g2 := WidthLog.mean_flat (d^(3/2:ℝ)) p K
  have e : (d^(3/2:ℝ))^2 = d^3 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hd.le]; norm_num
  rw [e] at g2
  have g3 : d^3*(K:ℝ)^3/12 ≤ 1/12 := by
    have : (d*K)^3 ≤ 1 := pow_le_one₀ (by positivity) h2
    rw [mul_pow] at this; linarith
  unfold limitCost
  have g4 : H (d^(3/2:ℝ)) p 0 ≤ -(11/12)/K := g1.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))
  rw [div_le_iff₀ hd]
  refine g4.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have g5 : B ≤ |B| := le_abs_self B
  have g6 : d*K*B ≤ d*K*|B| := by gcongr
  nlinarith [mul_pos hd (by linarith : (0:ℝ) < K)]

/-- **The compact set.** -/
theorem box {M : ℝ} (hM : 1 ≤ M) (A : ℝ) : ∃ d₀ D P : ℝ, 0 < d₀ ∧ d₀ ≤ D ∧ 0 ≤ P ∧
    ∀ (s L : ℝ) (W : Path) (d p : ℝ) (l : List Bin), 2*D ≤ L → s ≤ L → 0 < d → 0 ≤ p →
      NearBest s L W d p l → total (risk W 1) l ≤ M*L → toll W L ≤ A*L →
      best (2*D) 0 0 L W ≤ (limitCost (2*D) 0 0+1)*L →
      best d₀ P 0 L W ≤ (limitCost d₀ P 0+1)*L → d ∈ Icc d₀ D ∧ p ∈ Icc 0 P := by
  let a := √(12*M)
  have ha2 : a^2 = 12*M := Real.sq_sqrt (by linarith)
  have ha : 1 ≤ a := Real.le_sqrt_of_sq_le (by linarith)
  let P := max 0 (2*a*(2*M+A+limitCost (2*a) 0 0+2))
  have hP : 0 ≤ P := le_max_left _ _
  obtain ⟨d₀,h0,h1,hneg⟩ := tiny_width hP (2*M+A+3)
  refine ⟨d₀,a,P,h0,h1.trans ha,hP,fun s L W d p l hL hs hd hp hf hr ht hb1 hb2 => ?_⟩
  have hL0 : 0 < L := by linarith
  have hda : d ≤ a := by
    have h := hf.1.floor_low W hd
    have : d^2*L ≤ a^2*L := by rw [ha2]; linarith
    exact (pow_le_pow_iff_left₀ hd.le (by linarith) two_ne_zero).mp (le_of_mul_le_mul_right this hL0)
  have hlow := hf.1.cost_low W hd le_rfl p
  have h00 := toll_nonneg W (b := 0) le_rfl
  have hcount : L/a ≤ l.length := by
    have h := hf.1.count_low W hd (r := a) (by linarith)
    have e : 12*total (risk W 1) l/a^3 ≤ L/a := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 12*total (risk W 1) l*a ≤ 12*(M*L)*a := by gcongr
      have e2 : L*a^3 = 12*(M*L)*a := by rw [pow_succ,ha2]; ring
      linarith
    have e3 : 3*(L-0)/a = 3*(L/a) := by ring
    linarith
  have hpP : p ≤ P := by
    refine le_trans ?_ (le_max_right _ _)
    have g1 := hf.upper (d' := 2*a) (p' := p) (by linarith) (by linarith) hL le_rfl
    obtain ⟨k,hk,he⟩ := best_attained' (d := 2*a) (by linarith) hL 0 0 W
    have g2 := best_le (d := 2*a) (by linarith) hL p 0 W hk
    rw [price_split,he] at g2
    have g3 := hk.length_le
    have g4 : p*(k.length:ℝ) ≤ p*(L/(2*a)) := by
      gcongr; rw [le_div_iff₀ (by linarith)]; linarith
    have g5 : p*(L/a) ≤ p*l.length := by gcongr
    have g6 : p*(L/a)-p*(L/(2*a)) = p/(2*a)*L := by field_simp; ring
    have g7 : p/(2*a)*L ≤ (2*M+A+limitCost (2*a) 0 0+2)*L := by nlinarith
    have g8 := le_of_mul_le_mul_right g7 hL0
    rwa [div_le_iff₀ (by linarith),mul_comm] at g8
  refine ⟨⟨?_,hda⟩,hp,hpP⟩
  by_contra! hlt
  have g1 := hf.upper h0 hlt.le (by linarith) hpP
  have g2 : (limitCost d₀ P 0+1)*L ≤ (-(2*M+A+3)+1)*L := by gcongr
  have g3 : 0 ≤ p*(l.length:ℝ) := by positivity
  nlinarith

end OracleCount.BestWidth
