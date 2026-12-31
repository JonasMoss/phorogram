import HistogramAIC.Packed
import Penalised.Coercive
import Penalised.Identity
import Mathlib.Tactic

/-! # Tilings with almost as many bins as fit

A tiling of N blocks that is paid P for every bin costs at least as much as shifted unit grids in
the good blocks. The bad blocks are few, because each of them wastes length. -/

open Set
noncomputable section
namespace OracleCount.CountCurve
open Penalised.Local
open HistogramAIC (Packed.few_bad Packed.extract Packed.budget Packed.tracks)

variable {W : Path} {θ p q P γ a b x y s δ : ℝ} {l v : List Bin}

theorem total_append (F : Bin → ℝ) (l m : List Bin) : total F (l ++ m) = total F l + total F m := by
  simp [total]

theorem total_price (W : Path) (θ p q : ℝ) (l : List Bin) :
    total (cost W θ p q) l = total (cost W θ 0 q) l + p * l.length := by
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ] at ih ⊢
    rw [ih]; unfold cost; ring

theorem account_mono (W : Path) (h : a ≤ b) : account W a ≤ account W b := by
  have h0 : ∀ {i j : ℕ}, i ≤ j → prefixSq W i ≤ prefixSq W j := fun h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => sq_nonneg _
  have h1 := Nat.floor_mono h
  exact add_le_add (h0 h1) (h0 (Nat.succ_le_succ h1))

theorem account_nonneg (W : Path) (a : ℝ) : 0 ≤ account W a :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem tiles_lower (h : Tiles a b l) (ha : 0 ≤ a) (hq : |q| ≤ 1/2) :
    -(600 * (account W b - account W a)) ≤ total (cost W θ 0 q) l := by
  linarith [(h.coercive ha W θ le_rfl hq).1, h.risk_nonneg W θ]

/-- Bins that follow a unit grid cost almost as much as the grid. -/
theorem grid_lower {F : Bin → ℝ} {ω : ℕ → ℝ} (hv : Tiles a b v) (ht : Packed.tracks x δ v)
    (h : ∀ i < v.length, ∀ e : Bin, e.1 + 1 ≤ e.2 → e.1 ∈ Icc (x+i) (x+i+δ) →
      e.2 ∈ Icc (x+i+1) (x+i+1+δ) → F (x+i, x+i+1) - ω i ≤ F e) :
    ∑ i ∈ Finset.range v.length, (F (x+i, x+i+1) - ω i) ≤ total F v := by
  induction hv generalizing x ω with
  | nil => simp [total]
  | @cons a c b l hac hl ih =>
    rw [List.length_cons, Finset.sum_range_succ', add_comm]
    simp only [total, List.map_cons, List.sum_cons]
    have h0 := ht 0 (a,c) rfl
    refine add_le_add (h 0 (by simp) _ hac h0.1 h0.2) ?_
    have := ih (x := x+1) (ω := fun i => ω (i+1)) (fun i e he => by
      have := ht (i+1) e (by simpa using he)
      push_cast at this
      rwa [show x + (i+1) = x+1+i by ring] at this) fun i hi e he h1 h2 => by
      have := h (i+1) (by simpa using hi) e he
      push_cast at this
      rw [show x + ((i:ℝ)+1) = x+1+i by ring] at this
      exact this h1 h2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) this
    push_cast
    rw [show x + ((i:ℝ)+1) = x+1+i by ring]

private theorem blocks_lower {m N : ℕ} (hm : 2 ≤ m) (hq : |q| ≤ 1/2) (hγ : γ < 1/2) (_hγ0 : 0 ≤ γ)
    {Φ : ℕ → ℝ} (S : Finset ℕ)
    (hΦ : ∀ i < N, ∀ α ∈ Icc (0:ℝ) 1, ∀ x y v, Tiles x y v → 0 ≤ x → v.length = m →
      Packed.tracks (i*((m:ℝ)+2)+α) (2*γ) v → Φ i ≤ total (cost W θ 0 q) v)
    (d : ℕ) : ∀ i a l, i + d = N → 0 ≤ a → a ≤ i*((m:ℝ)+2) → Tiles a (N*((m:ℝ)+2)) l →
      (∀ j ∈ S, i ≤ j → j < N →
        HistogramAIC.Packed.charge (j*((m:ℝ)+2)) ((j+1)*((m:ℝ)+2)) l ≤ γ) →
      ∑ j ∈ Finset.Ico i N, (if j ∈ S then Φ j + 600*(account W (j*((m:ℝ)+2)+m) -
        account W (j*((m:ℝ)+2)+2)) else 0) ≤
      total (cost W θ 0 q) l + 600*(account W (N*((m:ℝ)+2)) - account W a) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  induction d with
  | zero =>
    intro i a l hi ha _ hl _
    obtain rfl : i = N := by omega
    simpa using (by linarith [tiles_lower (W := W) (θ := θ) hl ha hq] :
      0 ≤ total (cost W θ 0 q) l + 600*(account W (i*((m:ℝ)+2)) - account W a))
  | succ d ih =>
    intro i a l hi ha hai hl hc
    have hiN : i < N := by omega
    have hstep : ((i+1:ℕ):ℝ)*((m:ℝ)+2) = i*((m:ℝ)+2) + m + 2 := by push_cast; ring
    rw [Finset.sum_eq_sum_Ico_succ_bot hiN]
    by_cases hS : i ∈ S
    · rw [ite_eq_left hS]
      have hle : ((i+1:ℕ):ℝ)*((m:ℝ)+2) ≤ N*((m:ℝ)+2) := by gcongr; omega
      have hci := hc i hS le_rfl hiN
      have hcast : ((i:ℝ)+1)*((m:ℝ)+2) = ((i+1:ℕ):ℝ)*((m:ℝ)+2) := by push_cast; ring
      rw [hcast] at hci
      obtain ⟨α,x,y,u,v,w,hα,rfl,hu,hv,hw,hx,hy,hlen,htr⟩ := Packed.extract m hl hai hle
        (le_of_eq hstep.symm) hγ hci
      have hx0 : 0 ≤ x := (by positivity : (0:ℝ) ≤ i*((m:ℝ)+2)).trans hx
      have hy0 : 0 ≤ y := hx0.trans hv.ordered
      have h1 := hΦ i hiN α hα x y v hv hx0 hlen htr
      have h2 := tiles_lower (W := W) (θ := θ) hu ha hq
      have h3 := ih (i+1) y w (by omega) hy0 hy hw fun j hj hij hjN => by
        have h4 := hc j hj (by omega) hjN
        have hord : (j:ℝ)*((m:ℝ)+2) ≤ (j+1)*((m:ℝ)+2) := by nlinarith
        have h5 := (Packed.budget hu hord).1
        have h6 := (Packed.budget hv hord).1
        have h7 : HistogramAIC.Packed.charge (j*((m:ℝ)+2)) ((j+1)*((m:ℝ)+2)) (u++v++w) =
          HistogramAIC.Packed.charge (j*((m:ℝ)+2)) ((j+1)*((m:ℝ)+2)) u +
          HistogramAIC.Packed.charge (j*((m:ℝ)+2)) ((j+1)*((m:ℝ)+2)) v +
          HistogramAIC.Packed.charge (j*((m:ℝ)+2)) ((j+1)*((m:ℝ)+2)) w := by
          unfold HistogramAIC.Packed.charge; simp only [total_append]; ring
        linarith
      -- the endpoints of the grid part
      have hv0 : v ≠ [] := by rintro rfl; simp at hlen; omega
      have hx2 : x ≤ i*((m:ℝ)+2)+2 := by
        cases hv with
        | nil => exact (hv0 rfl).elim
        | cons h _ => linarith [(htr 0 _ rfl).1.2, hα.2, Nat.cast_zero (R := ℝ)]
      have hym : i*((m:ℝ)+2)+m ≤ y := by
        have : ∀ {a b : ℝ} {l : List Bin}, Tiles a b l → a + l.length ≤ b := by
          intro a b l h
          induction h with
          | nil => simp
          | cons h _ ih => rw [List.length_cons]; push_cast; linarith
        have := this hv
        rw [hlen] at this; linarith
      have h8 := account_mono W hx2
      have h9 := account_mono W hym
      simp only [total_append]
      linarith
    · rw [ite_eq_right hS, zero_add]
      refine ih (i+1) a l (by omega) ha ?_ hl fun j hj hij hjN => hc j hj (by omega) hjN
      rw [hstep]; linarith

/-- The cost of a tiling of N blocks of length m + 2, when every bin is paid P. -/
theorem path_lower {m N : ℕ} (hm : 2 ≤ m) (hq : |q| ≤ 1/2) (hγ : γ < 1/2) (hγ0 : 0 < γ)
    (hP : 0 ≤ P) {Φ : ℕ → ℝ} (hl : Tiles 0 (N*((m:ℝ)+2)) l)
    (hΦ : ∀ i < N, ∀ α ∈ Icc (0:ℝ) 1, ∀ x y v, Tiles x y v → 0 ≤ x → v.length = m →
      Packed.tracks (i*((m:ℝ)+2)+α) (2*γ) v → Φ i ≤ total (cost W θ 0 q) v) :
    let acc := fun j : ℕ => account W ((j+1:ℕ)*((m:ℝ)+2)) - account W (j*((m:ℝ)+2))
    let inner := fun j : ℕ => account W (j*((m:ℝ)+2)+m) - account W (j*((m:ℝ)+2)+2)
    ∑ j ∈ Finset.range N, min (Φ j - 600*(acc j - inner j)) (P*γ/4 - 600*acc j) ≤
      total (cost W θ (-P) q) l + P*(N*((m:ℝ)+2)) := by
  intro acc inner
  let S := (Finset.range N).filter fun j : ℕ =>
    ¬ γ < HistogramAIC.Packed.charge (j*((m:ℝ)+2)) ((j+1)*((m:ℝ)+2)) l
  have h1 := blocks_lower hm hq hγ hγ0.le S hΦ N 0 0 l (by omega) le_rfl (by simp) hl
    fun j hj _ _ => not_lt.mp (Finset.mem_filter.mp hj).2
  rw [← Finset.range_eq_Ico] at h1
  have h2 := Packed.few_bad (γ := γ) hl N (L := (m:ℝ)+2) (by positivity)
  dsimp only at h2
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul] at h2
  have h3 : ∑ j ∈ Finset.range N, acc j = account W (N*((m:ℝ)+2)) - account W 0 := by
    rw [Finset.sum_range_sub (fun j : ℕ => account W (j*((m:ℝ)+2)))]; simp
  rw [total_price]
  have h4 : ∑ j ∈ Finset.range N, min (Φ j - 600*(acc j - inner j)) (P*γ/4 - 600*acc j) ≤
      ∑ j ∈ Finset.range N, ((if j ∈ S then Φ j + 600*inner j else 0) - 600*acc j + P/4*
        (((if γ < HistogramAIC.Packed.charge (j*((m:ℝ)+2)) ((j+1)*((m:ℝ)+2)) l
          then 1 else 0 : ℕ):ℝ)*γ)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases h : γ < HistogramAIC.Packed.charge (j*((m:ℝ)+2)) ((j+1)*((m:ℝ)+2)) l
    · have : j ∉ S := fun hS => (Finset.mem_filter.mp hS).2 h
      rw [ite_eq_right this, ite_eq_left h]
      exact (min_le_right _ _).trans (le_of_eq (by push_cast; ring))
    · have : j ∈ S := Finset.mem_filter.mpr ⟨hj,h⟩
      rw [ite_eq_left this, ite_eq_right h]
      exact (min_le_left _ _).trans (le_of_eq (by push_cast; ring))
  refine h4.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3]
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ P/4 by positivity)
  dsimp only [inner]
  linarith

end OracleCount.CountCurve
