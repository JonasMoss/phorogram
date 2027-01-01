import Greedy.BlockSelect
import SharpRisk.KnotRisk

/-!
# A mesh block whose nodes are close to allowed cuts

The nodes of one block of a fixed mesh are moved to allowed cuts at most d below them. The best mesh
partition of the block becomes a partition with allowed cuts, and the loss grows by a small factor and a
small error (`mesh_piece`).
-/

open MeasureTheory Set Filter OracleCount
open scoped Topology
noncomputable section
namespace GreedyBlock

open GreedyStuck

variable {f g : ℝ → ℝ} {n : ℕ}

/-- A cheapest chain is a partition. -/
theorem chain_piece (hf : Continuous f) {X : List ℝ} {S : Set (Cut X)} {c : ℕ → Cut X} {K : ℕ → ℕ → ℝ} {m : ℕ}
    (hS : ∀ i ≤ m, c i ∈ S) (hx : ∀ i j, i < j → j ≤ m → (c i).x < (c j).x)
    (hK : ∀ i j, i < j → j ≤ m → loss f (c i) [] (c j) ≤ K i j) :
    ∀ j, 0 < j → j ≤ m → Piece f S (c 0) (c j) (SharpRisk.opt K j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro h0 hj
    obtain ⟨i, hi, he⟩ := SharpRisk.opt_eq K h0
    rw [he]
    have h1 : Piece f S (c i) (c j) (K i j) := Piece.single (hx i j hi hj) (hK i j hi hj)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [SharpRisk.opt_zero, zero_add]; exact h1
    · exact (ih i hi hi0 (by omega)).append hf (hS i (by omega)) h1

theorem bias_same (f : ℝ → ℝ) (hf : Continuous f) (s t : ℝ) : SharpRisk.bias f s t = bias f s t := by
  unfold SharpRisk.bias bias avg
  rw [prim_sub hf]
  congr 1; ext x; ring

/-- One bin between cuts against the bin with the same ends in the convention of the mesh. -/
theorem cut_bin (hD : Dens f g) (hn : 0 < n) {X : Fin n → ℝ} (hX : Function.Injective X) {l r : Cut (List.ofFn X)}
    {ε D : ℝ} (hε : 0 < ε) (hD0 : 0 < D) (h : D ≤ r.x - l.x) :
    n*loss f l [] r ≤ (1+ε)*(n*binLossOf f X l.x r.x) + (1+1/ε)/(n*D) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < r.x - l.x := hD0.trans_le h
  have hlr : l.x < r.x := sub_pos.mp hL
  rw [loss_nil hD.cont hlr, SharpRisk.binLossOf_bias hD.cont X hlr, bias_same f hD.cont]
  have h1 := err_massErr hD.cont hX hn hlr.le
  set y := massErr f X l.x r.x
  set z := err f l r
  have h2 : (n*z)^2 ≤ (1+ε)*(n*y)^2 + (1+1/ε) := by
    have h3 : (n*z - n*y)^2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs, one_pow] at this
    have h4 : 0 ≤ 1/ε*(ε*(n*y) - (n*z-n*y))^2 := by positivity
    have h5 : 1/ε*(ε*(n*y) - (n*z-n*y))^2 = ε*(n*y)^2 - 2*(n*y)*(n*z-n*y) + 1/ε*(n*z-n*y)^2 := by field_simp; ring
    have h6 : (1+1/ε)*(n*z-n*y)^2 ≤ (1+1/ε)*1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have hb : 0 ≤ bias f l.x r.x := bias_nonneg hlr.le
  have h7 : n*(z^2/(r.x-l.x)) ≤ (1+ε)*(n*(y^2/(r.x-l.x))) + (1+1/ε)/(n*D) := by
    have e1 : n*(z^2/(r.x-l.x)) = (n*z)^2/(n*(r.x-l.x)) := by field_simp
    have e2 : (1+ε)*(n*(y^2/(r.x-l.x))) = (1+ε)*(n*y)^2/(n*(r.x-l.x)) := by field_simp
    rw [e1, e2]
    have h8 : (1+1/ε)/(n*(r.x-l.x)) ≤ (1+1/ε)/(n*D) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left h hn'.le)
    refine le_trans ?_ (add_le_add_right h8 _)
    rw [← add_div]; exact div_le_div_of_nonneg_right h2 (by positivity)
  have h9 : 0 ≤ ε*(n*bias f l.x r.x) := by positivity
  rw [mul_add, mul_add]; linarith

/-- The error in `mesh_piece`. -/
def meshErr (g : ℝ → ℝ) (n N m : ℕ) (d ε : ℝ) (J : ℕ) (W : ℕ → ℝ) : ℝ :=
  2*(m*(2*n*d/N*(∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x^2) + 8*n*N*m/ε*∑ i ∈ Finset.range (m+1), W i)) +
    m*((1+1/ε)*(2*N*m)/n)

/-- **Moving the nodes of a mesh block to allowed cuts.** -/
theorem mesh_piece (hD : Dens f g) (hn : 0 < n) {X : Fin n → ℝ} (hX : Function.Injective X) {N m J : ℕ} (hN : 0 < N)
    (hm : 0 < m) (hJ : J < N) {d ε : ℝ} (hd0 : 0 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hd : d ≤ ε*(1/((N:ℝ)*m)))
    {S : Set (Cut (List.ofFn X))} {c : ℕ → Cut (List.ofFn X)} (hS : ∀ i ≤ m, c i ∈ S)
    (hc0 : ∀ i ≤ m, 0 ≤ (c i).x)
    (hc : ∀ i ≤ m, SharpRisk.node N m J i - d ≤ (c i).x ∧ (c i).x ≤ SharpRisk.node N m J i) {W : ℕ → ℝ}
    (hW : ∀ i ≤ m, ∀ s, 0 ≤ s → s ≤ SharpRisk.node N m J i → SharpRisk.node N m J i - s ≤ d →
      massErr f X s (SharpRisk.node N m J i)^2 ≤ W i) :
    Piece f S (c 0) (c m) (((1+ε)*(1+3*ε)*SharpRisk.blockOpt f X N m J + meshErr g n N m d ε J W)/n) := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set D := 1/((N:ℝ)*m) with hDd
  have hD0 : 0 < D := by positivity
  have hdD : d ≤ D/3 := hd.trans (by nlinarith)
  have hnode : ∀ i : ℕ, SharpRisk.node N m J i = (J:ℝ)/N + i*D := fun i => by unfold SharpRisk.node; rw [hDd]; ring
  have hinj : ∀ i j : ℕ, SharpRisk.node N m J i = SharpRisk.node N m J j → i = j := by
    intro i j h
    rw [hnode, hnode] at h
    have := mul_right_cancel₀ hD0.ne' (add_left_cancel h)
    exact_mod_cast this
  -- the moved nodes as a function on the line
  let ρ : ℝ → ℝ := fun z => if h : ∃ i ≤ m, SharpRisk.node N m J i = z then (c h.choose).x else z
  have hρn : ∀ i ≤ m, ρ (SharpRisk.node N m J i) = (c i).x := by
    intro i hi
    have h : ∃ i' ≤ m, SharpRisk.node N m J i' = SharpRisk.node N m J i := ⟨i, hi, rfl⟩
    have e : h.choose = i := hinj _ _ h.choose_spec.2
    change (if h : ∃ i' ≤ m, SharpRisk.node N m J i' = SharpRisk.node N m J i then (c h.choose).x else _) = _
    rw [dite_eq_left h, e]
  have hρ : ∀ z ∈ Icc (0:ℝ) 1, ρ z ∈ (univ : Set ℝ) ∧ 0 ≤ ρ z ∧ ρ z ≤ z ∧ z - ρ z ≤ d := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    by_cases h : ∃ i ≤ m, SharpRisk.node N m J i = z
    · obtain ⟨i, hi, rfl⟩ := h
      rw [hρn i hi]
      exact ⟨hc0 i hi, (hc i hi).2, by linarith [(hc i hi).1]⟩
    · have : ρ z = z := dite_eq_right h
      rw [this]; exact ⟨hz.1, le_rfl, by simpa using hd0⟩
  have hsep : ∀ i j, i < j → j ≤ m → D/2 ≤ (c j).x - (c i).x := by
    intro i j hij hj
    have h1 := (hc j hj).1
    have h2 := (hc i (by omega)).2
    rw [hnode] at h1 h2
    have h3 : ((i:ℝ)+1)*D ≤ j*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hD0.le
    linarith
  have h1 := SharpRisk.move_block hD X hρ hN hm hd0 hε hε1 hd hJ (W := W) (fun i hi => by
    rw [hρn i hi]; exact hW i hi _ (hc0 i hi) (hc i hi).2 (by linarith [(hc i hi).1]))
  have h2 : SharpRisk.opt (fun i j => n*loss f (c i) [] (c j)) m ≤
      (1+ε)*SharpRisk.opt (SharpRisk.moveCost f X ρ N m J) m + m*((1+1/ε)*(2*N*m)/n) := by
    refine SharpRisk.opt_affine (by positivity) fun i j hij hj => ?_
    have h3 := cut_bin hD hn hX hε (half_pos hD0) (hsep i j hij hj)
    unfold SharpRisk.moveCost
    rw [hρn i (by omega), hρn j hj]
    refine h3.trans_eq ?_
    congr 1; rw [hDd]; field_simp
  have h3 := chain_piece hD.cont (K := fun i j => 1/n*(n*loss f (c i) [] (c j))) hS
    (fun i j hij hj => by linarith [hsep i j hij hj]) (fun i j _ _ => by
      have : 1/(n:ℝ)*(n*loss f (c i) [] (c j)) = loss f (c i) [] (c j) := by field_simp
      exact this.ge) m hm le_rfl
  refine h3.mono ?_
  rw [SharpRisk.opt_smul _ (by positivity), one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right (h2.trans ?_) hn'.le
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1+ε)
  have h5 : 0 ≤ (m:ℝ)*(2*n*d/N*(∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x^2) + 8*n*N*m/ε*∑ i ∈ Finset.range (m+1), W i) := by
    have i1 : 0 ≤ ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x^2 :=
      intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right (by linarith) hN'.le) fun x _ => sq_nonneg _
    have i2 : 0 ≤ ∑ i ∈ Finset.range (m+1), W i := Finset.sum_nonneg fun i hi => by
      have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
      exact (sq_nonneg _).trans (hW i hi' (c i).x (hc0 i hi') (hc i hi').2 (by linarith [(hc i hi').1]))
    positivity
  have h6 := mul_le_mul_of_nonneg_right hε1 h5
  unfold meshErr
  nlinarith

end GreedyBlock
