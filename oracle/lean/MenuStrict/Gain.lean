module

public import MenuStrict.Tent
import Mathlib.Tactic

/-! # The gain in one block

`gain`: in a block where the path B₀ is flat, a path φ from a finite list can be added so that the
trees that may use p in the block are better by a constant than the trees that may not. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.MenuStrict
open HaarRisk CountGap

/-! ### The five points -/

def q1 (M u v : ℝ) : ℝ := u+M*(v-u)
def q3 (M m u v : ℝ) : ℝ := q1 M u v+m*(v-q1 M u v)
def q2 (M m p u v : ℝ) : ℝ := q1 M u v+p*(q3 M m u v-q1 M u v)

variable {S : Finset ℝ} {s0 d M m p u v u' v' e δ η b : ℝ}

theorem q_shift (c : ℝ) : q1 M (u-c) (v-c) = q1 M u v - c ∧ q3 M m (u-c) (v-c) = q3 M m u v - c ∧
    q2 M m p (u-c) (v-c) = q2 M m p u v - c := by
  simp only [q1, q2, q3]; refine ⟨?_, ?_, ?_⟩ <;> ring

theorem q_near (hM : M ∈ Ioo (0:ℝ) 1) (hm : m ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (h1 : |u-u'| ≤ δ) (h2 : |v-v'| ≤ δ) : |q1 M u v - q1 M u' v'| ≤ δ ∧
      |q3 M m u v - q3 M m u' v'| ≤ δ ∧ |q2 M m p u v - q2 M m p u' v'| ≤ δ := by
  have key {s x x' y y' : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hx : |x-x'| ≤ δ) (hy : |y-y'| ≤ δ) :
      |(x+s*(y-x)) - (x'+s*(y'-x'))| ≤ δ := by
    have hx := abs_le.1 hx
    have hy := abs_le.1 hy
    have e : (x+s*(y-x)) - (x'+s*(y'-x')) = (1-s)*(x-x') + s*(y-y') := by ring
    have h0 := sub_nonneg.2 hs.2.le
    have h1 := hs.1.le
    rw [e, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 h0, mul_le_mul_of_nonneg_left hx.2 h0,
      mul_le_mul_of_nonneg_left hy.1 h1, mul_le_mul_of_nonneg_left hy.2 h1]
  have a1 : |q1 M u v - q1 M u' v'| ≤ δ := key hM h1 h2
  have a3 : |q3 M m u v - q3 M m u' v'| ≤ δ := key hm a1 h2
  exact ⟨a1, a3, key hp a1 a3⟩

/-- The fractions, and the smallest and the largest of S. -/
structure Menu (S : Finset ℝ) (s0 d M m p : ℝ) : Prop where
  h0 : 0 < s0
  h1 : s0 ≤ 1/2
  hd : 0 < d
  hd1 : d ≤ 1
  hM : s0 ≤ M ∧ M ≤ 1-s0
  hm : s0 ≤ m ∧ m ≤ 1-s0
  hp : s0 ≤ p ∧ p ≤ 1-s0
  hS : ∀ s ∈ S, m ≤ s ∧ s ≤ M ∧ d ≤ |s-p|

private theorem two (h0 : 0 < s0) {x y : ℝ} (hx : s0 ≤ x) (hy : s0 ≤ y) : s0^2 ≤ x*y := by
  nlinarith

private theorem three (h0 : 0 < s0) {x y z : ℝ} (hx : s0 ≤ x) (hy : s0 ≤ y) (hz : s0 ≤ z) :
    s0^3 ≤ x*y*z := by
  have := mul_le_mul (two h0 hx hy) hz h0.le (mul_pos (h0.trans_le hx) (h0.trans_le hy)).le
  linarith [show s0^2*s0 = s0^3 by ring]

private theorem four (h0 : 0 < s0) {x y z w : ℝ} (hx : s0 ≤ x) (hy : s0 ≤ y) (hz : s0 ≤ z)
    (hw : s0 ≤ w) : s0^4 ≤ x*y*z*w := by
  have := mul_le_mul (three h0 hx hy hz) hw h0.le
    (mul_pos (mul_pos (h0.trans_le hx) (h0.trans_le hy)) (h0.trans_le hz)).le
  linarith [show s0^3*s0 = s0^4 by ring]

theorem Menu.len (h : Menu S s0 d M m p) (huv : u < v) :
    s0^4*d*(v-u) ≤ q1 M u v - u ∧ s0^4*d*(v-u) ≤ q2 M m p u v - q1 M u v ∧
    s0^4*d*(v-u) ≤ q3 M m u v - q2 M m p u v ∧ s0^4*d*(v-u) ≤ v - q3 M m u v := by
  obtain ⟨h0, h1, hd, hd1, hM, hm, hp, -⟩ := h
  have hl := sub_pos.2 huv
  have a4 : s0^4*d ≤ s0^3 := by
    have : s0^4 ≤ s0^3 := pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
    nlinarith [pow_pos h0 4]
  have a3 : s0^3 ≤ s0^2 := pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
  have a2 : s0^2 ≤ s0 := by nlinarith
  have hM' : s0 ≤ 1-M := by linarith
  have hm' : s0 ≤ 1-m := by linarith
  have hp' : s0 ≤ 1-p := by linarith
  have e1 : q1 M u v - u = M*(v-u) := by unfold q1; ring
  have e2 : q2 M m p u v - q1 M u v = p*m*(1-M)*(v-u) := by unfold q2 q3 q1; ring
  have e3 : q3 M m u v - q2 M m p u v = (1-p)*m*(1-M)*(v-u) := by unfold q2 q3 q1; ring
  have e4 : v - q3 M m u v = (1-m)*(1-M)*(v-u) := by unfold q3 q1; ring
  rw [e1, e2, e3, e4]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) hl.le,
    mul_le_mul_of_nonneg_right (a4.trans (three h0 hp.1 hm.1 hM')) hl.le,
    mul_le_mul_of_nonneg_right (a4.trans (three h0 hp' hm.1 hM')) hl.le,
    mul_le_mul_of_nonneg_right (by linarith [two h0 hm' hM']) hl.le⟩

theorem Menu.pts (h : Menu S s0 d M m p) (huv : u < v) (he : 0 < e)
    (he' : 4*e < s0^4*d*(v-u)) : Pts S e u (q1 M u v) (q2 M m p u v) (q3 M m u v) v := by
  obtain ⟨l1, l2, l3, l4⟩ := h.len huv
  obtain ⟨h0, h1, hd, hd1, hM, hm, hp, hS⟩ := h
  have hl := sub_pos.2 huv
  have a5 : s0^4*d ≤ s0^4 := mul_le_of_le_one_right (by positivity) hd1
  have a4 : s0^4*d ≤ s0^3 := by
    have : s0^4 ≤ s0^3 := pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
    linarith
  have hM' : s0 ≤ 1-M := by linarith
  have hm' : s0 ≤ 1-m := by linarith
  have w := mul_pos (mul_pos (h0.trans_le hm.1) (h0.trans_le hM')) hl
  refine ⟨he, by linarith, by linarith, by linarith, by linarith, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨s1, s2, s3⟩ := hS s hs
    have b1 : s0^4 ≤ p*m*(1-M)*(1-m) := four h0 hp.1 hm.1 hM' hm'
    have b2 := mul_le_mul_of_nonneg_right (a5.trans b1) hl.le
    have b3 : 0 ≤ (s-m)*(v-q2 M m p u v) := mul_nonneg (by linarith) (by
      have := mul_pos (mul_pos (pow_pos h0 4) hd) hl; linarith)
    have e1 : q2 M m p u v + s*(v-q2 M m p u v) - q3 M m u v =
      (s-m)*(v-q2 M m p u v) + p*m*(1-M)*(1-m)*(v-u) := by unfold q2 q3 q1; ring
    linarith
  · obtain ⟨s1, s2, s3⟩ := hS s hs
    have b2 := mul_le_mul_of_nonneg_right (a4.trans (three h0 hp.1 hm.1 hM')) hl.le
    have b3 : 0 ≤ (M-s)*(q3 M m u v-u) := mul_nonneg (by linarith) (by
      have := mul_pos (mul_pos (pow_pos h0 4) hd) hl; linarith)
    have b4 : 0 ≤ (1-M)*(M*(1-m))*(v-u) := by
      have : 0 ≤ M := by linarith
      have : 0 ≤ 1-M := by linarith
      have : 0 ≤ 1-m := by linarith
      positivity
    have e1 : q2 M m p u v - (u + s*(q3 M m u v-u)) =
      (M-s)*(q3 M m u v-u) + (1-M)*(M*(1-m))*(v-u) + p*m*(1-M)*(v-u) := by unfold q2 q3 q1; ring
    linarith
  · obtain ⟨s1, s2, s3⟩ := hS s hs
    have e1 : q1 M u v + s*(q3 M m u v-q1 M u v) - q2 M m p u v = (s-p)*(m*(1-M)*(v-u)) := by
      unfold q2 q3 q1; ring
    rw [e1, abs_mul, abs_of_pos w]
    refine he'.trans_le ?_
    have b1 : s0^4 ≤ m*(1-M) :=
      (pow_le_pow_of_le_one h0.le (by linarith) (by norm_num : 2 ≤ 4)).trans (two h0 hm.1 hM')
    calc _ = d*(s0^4*(v-u)) := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨s1, s2, s3⟩ := hS s hs
    have b2 := mul_le_mul_of_nonneg_right (a4.trans (three h0 (by linarith : s0 ≤ 1-s) hm.1 hM')) hl.le
    have e1 : q3 M m u v - (q1 M u v + s*(q3 M m u v-q1 M u v)) = (1-s)*m*(1-M)*(v-u) := by
      unfold q3 q1; ring
    linarith

/-! ### The tree that makes the partition -/

section
variable {S' : Finset ℝ} (hM' : M ∈ S') (hm' : m ∈ S') (hp' : p ∈ S')

def gTree : Shape S' := .fork ⟨M, hM'⟩ .leaf (.fork ⟨m, hm'⟩ (.fork ⟨p, hp'⟩ .leaf .leaf) .leaf)

theorem gTree_cost (B : ℝ → ℝ) : treeCost B (gTree hM' hm' hp') u v = binCost B u (q1 M u v) +
    (binCost B (q1 M u v) (q2 M m p u v) + binCost B (q2 M m p u v) (q3 M m u v) +
      binCost B (q3 M m u v) v) := by
  rw [gTree, treeCost_fork, treeCost_fork, treeCost_fork]
  simp only [treeCost_leaf]
  rfl

theorem gTree_le (h : Menu S s0 d M m p) {B : ℝ → ℝ} {y θ l : ℝ} (hl : 0 < l) (huv : l ≤ v-u)
    (h1 : |B u - y| ≤ θ) (h2 : |B (q1 M u v) - y| ≤ θ) (h3 : |B (q2 M m p u v) - y| ≤ θ)
    (h4 : |B (q3 M m u v) - y| ≤ θ) (h5 : |B v - y| ≤ θ) :
    treeCost B (gTree hM' hm' hp') u v ≤ bias u (q1 M u v) (q2 M m p u v) (q3 M m u v) v +
      16*θ^2/(s0^4*d*l) := by
  have hσ : 0 < s0^4*d := mul_pos (pow_pos h.h0 4) h.hd
  obtain ⟨l1, l2, l3, l4⟩ := h.len (by linarith : u < v)
  have hσ' : s0^4*d*l ≤ s0^4*d*(v-u) := mul_le_mul_of_nonneg_left huv hσ.le
  have key {x x' : ℝ} (hx : |B x - y| ≤ θ) (hx' : |B x' - y| ≤ θ) (hq : s0^4*d*l ≤ x'-x) :
      binCost B x x' ≤ (x'-x)^3/12 + 4*θ^2/(s0^4*d*l) := by
    have hx := abs_le.1 hx
    have hx' := abs_le.1 hx'
    have : (B x' - B x)^2 ≤ 4*θ^2 := by nlinarith
    exact add_le_add_right (div_le_div₀ (by positivity) this (by positivity) hq) _
  rw [gTree_cost, bias]
  have e : 16*θ^2/(s0^4*d*l) = 4*(4*θ^2/(s0^4*d*l)) := by ring
  rw [e]
  linarith [key h1 h2 (hσ'.trans l1), key h2 h3 (hσ'.trans l2), key h3 h4 (hσ'.trans l3),
    key h4 h5 (hσ'.trans l4)]

end

/-- The bias on two nodes of almost the same length. -/
theorem bias_near (h : Menu S s0 d M m p) (hl' : 0 ≤ v'-u') (h1 : v'-u' ≤ v-u) (h2 : v-u ≤ 1)
    (h3 : v-u ≤ v'-u'+2*δ) :
    bias u (q1 M u v) (q2 M m p u v) (q3 M m u v) v ≤
      bias u' (q1 M u' v') (q2 M m p u' v') (q3 M m u' v') v' + δ/2 := by
  obtain ⟨h0, -, -, -, hM, hm, hp, -⟩ := h
  have e (u v : ℝ) : bias u (q1 M u v) (q2 M m p u v) (q3 M m u v) v =
      (M^3 + (p*m*(1-M))^3 + ((1-p)*m*(1-M))^3 + ((1-m)*(1-M))^3)*(v-u)^3/12 := by
    unfold bias q2 q3 q1; ring
  rw [e, e]
  set l := v-u
  set l' := v'-u'
  have g1 : l^3 - l'^3 ≤ 6*δ := by
    have a : l^3 - l'^3 = (l-l')*(l^2+l*l'+l'^2) := by ring
    have a1 : l^2+l*l'+l'^2 ≤ 3 := by nlinarith
    have a2 : 0 ≤ l^2+l*l'+l'^2 := by nlinarith
    rw [a]; nlinarith
  have g0 : l'^3 ≤ l^3 := pow_le_pow_left₀ hl' h1 3
  have M0 : 0 ≤ M := by linarith
  have M1 : 0 ≤ 1-M := by linarith
  have m0 : 0 ≤ m := by linarith
  have m1 : 0 ≤ 1-m := by linarith
  have p0 : 0 ≤ p := by linarith
  have p1 : 0 ≤ 1-p := by linarith
  have cub {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : x^3 ≤ x := by
    have : x^2 ≤ 1 := pow_le_one₀ hx hx1
    nlinarith
  have y1 : m*(1-M) ≤ 1 := by nlinarith
  have w1 := cub M0 (by linarith)
  have w2 := cub (x := p*m*(1-M)) (by positivity) (by nlinarith [mul_nonneg m0 M1])
  have w3 := cub (x := (1-p)*m*(1-M)) (by positivity) (by nlinarith [mul_nonneg m0 M1])
  have w4 := cub (x := (1-m)*(1-M)) (by positivity) (by nlinarith)
  set G := M^3 + (p*m*(1-M))^3 + ((1-p)*m*(1-M))^3 + ((1-m)*(1-M))^3
  have G1 : G ≤ 1 := by
    have : M + p*m*(1-M) + (1-p)*m*(1-M) + (1-m)*(1-M) = 1 := by ring
    linarith
  nlinarith

/-! ### The gain -/

/-- The least cost of the allowed trees on [0,L]. -/
def low (S' : Finset ℝ) (a : ℝ → ℝ → ℝ → Prop) (L : ℝ) (B : ℝ → ℝ) : ℝ :=
  ⨅ T : {T : Shape S' // Ok a T 0 L}, treeCost B T.1 0 L

instance {S' : Finset ℝ} {a : ℝ → ℝ → ℝ → Prop} {L : ℝ} : Nonempty {T : Shape S' // Ok a T 0 L} :=
  ⟨⟨.leaf, trivial⟩⟩

theorem low_le {S' : Finset ℝ} (hs : ∀ p ∈ S', p ∈ Ioo (0:ℝ) 1) {a : ℝ → ℝ → ℝ → Prop} {L : ℝ}
    (hL : 0 < L) (B : ℝ → ℝ) {T : Shape S'} (hT : Ok a T 0 L) : low S' a L B ≤ treeCost B T 0 L :=
  ciInf_le (f := fun T : {T : Shape S' // Ok a T 0 L} => treeCost B T.1 0 L)
    ⟨0, forall_mem_range.2 fun T => cost_nonneg hs T.1 hL⟩ ⟨T, hT⟩

/-- The constants of the block. -/
private theorem consts (h0 : 0 < s0) (h1 : s0 ≤ 1/2) (hd : 0 < d) (hd1 : d ≤ 1) (hb : 1 ≤ b) :
    ∃ ρ e H δ τ κ η : ℝ, 0 < ρ ∧ 0 < e ∧ 0 < H ∧ 0 < δ ∧ 0 < τ ∧ 0 < κ ∧ 0 < η ∧
      ρ = (s0^4*d*(s0/2))^3/2 ∧ ρ ≤ 1/2 ∧ 4*e < s0^4*d*(s0/2) ∧ 16*e ≤ ρ ∧ 2*b+1 ≤ H*e - 2 ∧
      2*δ ≤ s0/2 ∧ δ ≤ e ∧ 8*δ ≤ ρ ∧ 16*(η+4*H*δ)^2/(s0^4*d*s0) ≤ ρ/16 ∧ τ ≤ 1 ∧
      τ^2/12 + 4*η^2/(s0*τ)^2 ≤ κ ∧ κ*(2*b) ≤ ρ/16 ∧ η ≤ s0/8 := by
  set σ := s0^4*d with hσ
  have σ0 : 0 < σ := by positivity
  have σ1 : σ ≤ 1 := (mul_le_of_le_one_right (by positivity) hd1).trans (pow_le_one₀ h0.le (by linarith))
  set ρ := (σ*(s0/2))^3/2 with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ ≤ 1/2 := by
    have : (σ*(s0/2))^3 ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
    linarith
  set e := min (σ*s0/16) (ρ/16) with he
  have e0 : 0 < e := by positivity
  have e1 : e ≤ σ*s0/16 := min_le_left _ _
  have e2 : e ≤ ρ/16 := min_le_right _ _
  set H := (2*b+3)/e with hH
  have H0 : 0 < H := by positivity
  set θ := σ*s0*ρ/256 with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ 1 := by
    have : σ*s0 ≤ 1 := by nlinarith
    have : σ*s0*ρ ≤ 1 := by nlinarith [mul_pos σ0 h0]
    linarith
  set δ := min (min (s0/4) e) (min (ρ/8) (θ/(8*H))) with hδ
  have δ0 : 0 < δ := by positivity
  have d1 : δ ≤ s0/4 := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ e := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ ρ/8 := (min_le_right _ _).trans (min_le_left _ _)
  have d4 : δ ≤ θ/(8*H) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at d4
  set κ := ρ/(32*b) with hκ
  have κ0 : 0 < κ := by positivity
  have κ1 : κ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  set η := min (min (s0/8) (θ/2)) (s0*κ*κ/4) with hη
  have η0 : 0 < η := by positivity
  have n1 : η ≤ s0/8 := (min_le_left _ _).trans (min_le_left _ _)
  have n2 : η ≤ θ/2 := (min_le_left _ _).trans (min_le_right _ _)
  have n3 : η ≤ s0*κ*κ/4 := min_le_right _ _
  refine ⟨ρ, e, H, δ, κ, κ, η, ρ0, e0, H0, δ0, κ0, κ0, η0, rfl, ρ1, ?_, by linarith, ?_, by linarith,
    d2, by linarith, ?_, κ1, ?_, ?_, n1⟩
  · nlinarith [mul_pos σ0 h0]
  · rw [hH, div_mul_cancel₀ _ e0.ne']; linarith
  · rw [div_le_iff₀ (by positivity)]
    have a1 : η+4*H*δ ≤ θ := by linarith
    have a2 : (η+4*H*δ)^2 ≤ θ := (pow_le_pow_left₀ (by positivity) a1 2).trans (by nlinarith)
    have a3 : ρ/16*(σ*s0) = 16*θ := by rw [hθ]; ring
    linarith
  · have a1 : 4*η^2/(s0*κ)^2 ≤ κ^2/4 := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ η0.le n3 2
      calc 4*η^2 ≤ 4*(s0*κ*κ/4)^2 := by linarith
        _ = _ := by ring
    nlinarith
  · exact le_of_eq (by rw [hκ]; field_simp; norm_num)

/-- What is lost when two bins are joined. -/
private theorem rho_le (h : Menu S s0 d M m p) (uv : u < v) (hl : s0/2 ≤ v-u) :
    (s0^4*d*(s0/2))^3/2 ≤ (q2 M m p u v-q1 M u v)*(q3 M m u v-q2 M m p u v)*
      (q3 M m u v-q1 M u v)/4 ∧
    (s0^4*d*(s0/2))^3/2 ≤ (q3 M m u v-q2 M m p u v)*(v-q3 M m u v)*(v-q2 M m p u v)/4 := by
  obtain ⟨g1, g2, g3, g4⟩ := h.len uv
  have h0 := h.h0
  have hd := h.hd
  have σl : s0^4*d*(s0/2) ≤ s0^4*d*(v-u) := mul_le_mul_of_nonneg_left hl (by positivity)
  set x := s0^4*d*(s0/2) with hx
  have x0 : 0 < x := by positivity
  have cub {y1 y2 y3 : ℝ} (h1 : x ≤ y1) (h2 : x ≤ y2) (h3 : 2*x ≤ y3) : x^3/2 ≤ y1*y2*y3/4 := by
    have a1 : x*x ≤ y1*y2 := mul_le_mul h1 h2 x0.le (x0.le.trans h1)
    have a2 : x*x*(2*x) ≤ y1*y2*y3 := mul_le_mul a1 h3 (by positivity) (le_trans (by positivity) a1)
    linarith [show x*x*(2*x) = 2*x^3 by ring]
  exact ⟨cub (σl.trans g2) (σl.trans g3) (by linarith), cub (σl.trans g3) (σl.trans g4) (by linarith)⟩

private theorem bias_small (h : Menu S s0 d M m p) (uv : u < v) (hl : v-u ≤ 1) :
    bias u (q1 M u v) (q2 M m p u v) (q3 M m u v) v ≤ 1/12 := by
  obtain ⟨g1, g2, g3, g4⟩ := h.len uv
  have : 0 ≤ s0^4*d*(v-u) := mul_nonneg (mul_pos (pow_pos h.h0 4) h.hd).le (sub_pos.2 uv).le
  have c {y : ℝ} (h : 0 ≤ y) (h' : y ≤ 1) : y^3 ≤ y := by
    have : y^2 ≤ 1 := pow_le_one₀ h h'
    nlinarith
  rw [bias]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  linarith [c (this.trans g1) (by linarith), c (this.trans g2) (by linarith),
    c (this.trans g3) (by linarith), c (this.trans g4) (by linarith)]

/-- The cost of the gadget tree. -/
private theorem gain_up (h : Menu S s0 d M m p) {S' : Finset ℝ} (hM : M ∈ S') (hm : m ∈ S')
    (hp : p ∈ S') {B₀ : ℝ → ℝ} {c H ρ : ℝ} (hF : Flat B₀ c b η)
    (hP : Pts S e u' (q1 M u' v') (q2 M m p u' v') (q3 M m u' v') v') (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (hδe : δ ≤ e) (k7 : 16*(η+4*H*δ)^2/(s0^4*d*s0) ≤ ρ/16) (h0 : 0 < s0) (hu : c-b ≤ u)
    (hv : v ≤ c+b) (i1 : u ≤ u') (i2 : u' ≤ u+δ) (j1 : v' ≤ v) (j2 : v-δ ≤ v') (uv : u' ≤ v')
    (l0 : s0 ≤ v-u) (l1 : v-u ≤ 1) (_ : 0 ≤ v-u) :
    treeCost (fun t => B₀ t + tents H u' (q1 M u' v') (q2 M m p u' v') (q3 M m u' v') v' t)
      (gTree hM hm hp) u v ≤ bias u' (q1 M u' v') (q2 M m p u' v') (q3 M m u' v') v' + δ/2 + ρ/16 := by
  have m1 {s : ℝ} (h : s0 ≤ s ∧ s ≤ 1-s0) : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨n1, n3, n2⟩ := q_near (δ := δ) (u := u) (u' := u') (v := v) (v' := v')
    (m1 h.hM) (m1 h.hm) (m1 h.hp) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have near {t : ℝ} (h1 : u ≤ t) (h2 : t ≤ v) (h3 : |t-u'| ≤ δ ∨ |t-q1 M u' v'| ≤ δ ∨
      |t-q2 M m p u' v'| ≤ δ ∨ |t-q3 M m u' v'| ≤ δ ∨ |t-v'| ≤ δ) :
      |(B₀ t + tents H u' (q1 M u' v') (q2 M m p u' v') (q3 M m u' v') v' t) - B₀ c| ≤ η+4*H*δ := by
    have b1 := hF.near t (abs_le.2 ⟨by linarith, by linarith⟩)
    have b2 := tents_near hP hH hδ hδe h3
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add b1 b2)
  obtain ⟨f1, f2, f3, f4⟩ := h.len (by linarith : u < v)
  have f0 : 0 < s0^4*d*(v-u) := mul_pos (mul_pos (pow_pos h0 4) h.hd) (by linarith)
  refine (gTree_le hM hm hp h (y := B₀ c) (θ := η+4*H*δ) h0 l0
    (near le_rfl (by linarith) (.inl (abs_le.2 ⟨by linarith, by linarith⟩)))
    (near (by linarith) (by linarith) (.inr (.inl n1)))
    (near (by linarith) (by linarith) (.inr (.inr (.inl n2))))
    (near (by linarith) (by linarith) (.inr (.inr (.inr (.inl n3)))))
    (near (by linarith) le_rfl (.inr (.inr (.inr (.inr (abs_le.2
      ⟨by linarith, by linarith⟩))))))).trans ?_
  exact add_le_add (bias_near h (by linarith) (by linarith) l1 (by linarith)) k7

/-- The cost of the other trees. -/
private theorem gain_low {S' : Finset ℝ} {B₀ : ℝ → ℝ} {a : ℝ → ℝ → ℝ → Prop}
    {L c H ρ τ κ x0 x1 x2 x3 x4 : ℝ} (hF : Flat B₀ c b η) (h0 : 0 < s0)
    (hs' : ∀ s ∈ S', s0 ≤ s ∧ s ≤ 1-s0) (hη0 : 0 ≤ η) (hη : η ≤ s0/8) (hb : 40/s0 ≤ b) (hsub : S ⊆ S')
    (hne : S.Nonempty) (h1 : s0 ≤ 1/2) (ha : ∀ s ∈ S, ∀ u v, a s u v)
    (hac : ∀ s u v, c-b ≤ u → v ≤ c+b → u < v → a s u v → s ∈ S) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hκ : τ^2/12 + 4*η^2/(s0*τ)^2 ≤ κ) (hε : κ*(2*b) ≤ ρ/16) (hρ : ρ ≤ 1/2) (hb1 : 80 ≤ b)
    (hc : b ≤ c) (hL : c+b ≤ L) (hu : c-1 ≤ x0) (hv : x4 ≤ c+1) (uv : x0 < x4) (hl : x4-x0 ≤ 1)
    (hP : Pts S e x0 x1 x2 x3 x4) (r1 : ρ ≤ (x2-x1)*(x3-x2)*(x3-x1)/4)
    (r2 : ρ ≤ (x3-x2)*(x4-x3)*(x4-x2)/4) (hH : 0 ≤ H) (hHe : 2*b+1 ≤ H*e-2) :
    low S' a L B₀ + min (1/2) (bias x0 x1 x2 x3 x4 + ρ - 2*e - ρ/8) ≤
      low S' a L (fun t => B₀ t + tents H x0 x1 x2 x3 x4 t) := by
  have hin := menu_in h0 hs'
  set B : ℝ → ℝ := fun t => B₀ t + tents H x0 x1 x2 x3 x4 t with hBd
  have wout (t : ℝ) (ht : t ≤ x0 ∨ x4 ≤ t) : B t = B₀ t :=
    (congrArg _ (tents_out hP ht)).trans (add_zero _)
  have bad {x' y' : ℝ} (hx' : x' ≤ x0) (hy' : x4 ≤ y') (hx1 : c-b ≤ x') (hy1 : y' ≤ c+b) (t : ℝ)
      (ht1 : x' < t) (ht2 : t < y') (ht : Bad e x0 x1 x2 x3 x4 t) :
      1 ≤ (B t - B x')^2/(t-x') ∧ 1 ≤ (B y' - B t)^2/(y'-t) := by
    have w1 := tents_bad hP hH ht
    have e1 := wout x' (.inl hx')
    have e2 := wout y' (.inr hy')
    have n0 := abs_le.1 (hF.near t (abs_le.2 ⟨by linarith, by linarith⟩))
    have n1 := abs_le.1 (hF.near x' (abs_le.2 ⟨by linarith, by linarith⟩))
    have n2 := abs_le.1 (hF.near y' (abs_le.2 ⟨by linarith, by linarith⟩))
    have e3 : B t = B₀ t + tents H x0 x1 x2 x3 x4 t := rfl
    have z1 : 2*b+1 ≤ B t - B x' := by linarith
    have z2 : 2*b+1 ≤ B t - B y' := by linarith
    have sq {y : ℝ} (hy : 2*b+1 ≤ y) : 2*b ≤ y^2 := by nlinarith
    rw [one_le_div (by linarith), one_le_div (by linarith), ← neg_sq (B y' - B t), neg_sub]
    exact ⟨by linarith [sq z1], by linarith [sq z2]⟩
  have mm : min (1/2) (bias x0 x1 x2 x3 x4 + ρ - 2*e - ρ/8) ≤
      min 1 (bias x0 x1 x2 x3 x4 + ρ - 2*e) - ρ/8 := by
    rw [← min_sub_sub_right]
    exact min_le_min (by linarith) le_rfl
  have hρ0 : 0 ≤ ρ := by
    have : 0 ≤ κ*(2*b) := mul_nonneg (le_trans (by positivity) hκ) (by linarith)
    linarith
  refine le_ciInf fun T₁ => ?_
  obtain ⟨T₀, o, hh⟩ := items hF h0 hs' hη0 hη hb hsub hne h1 ha hac hτ hτ1 hκ hε
    (by linarith) uv hl hu hv (B := B) wout T₁.1 (x := 0) (y := L)
    (by linarith) (by linarith) (by linarith) T₁.2
  have hlow := low_le hin (by linarith) B₀ o
  rcases hh with hh | ⟨x', y', T₂, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ |
    ⟨-, -, x', z, y', T₂, T₃, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
  · linarith [hh.1, min_le_left (1/2) (bias x0 x1 x2 x3 x4 + ρ - 2*e - ρ/8)]
  · have hx' : x' ≤ x0 := by rcases i6 with rfl | h <;> linarith
    have hy' : x4 ≤ y' := by rcases i7 with rfl | h <;> linarith
    have := cost_one hP hin hx' hy' hl r1 r2 (bad hx' hy' i1 i2) T₂ i8
    linarith
  · have := cost_two hP hin i3 i6 hl r1 r2 (bad i3 i6 i1 i2) T₂ T₃ (i3.trans_lt i4)
      (i5.trans_le i6) i7 i8
    linarith

/-- **The gain.** Adding one of finitely many paths to a flat path makes the trees that may use p in
the block better, by a constant, than those that may not. -/
theorem gain (h : Menu S s0 d M m p) (hM : M ∈ S) (hm : m ∈ S) (hb : 40/s0 ≤ b) :
    ∃ (W : Finset (ℝ → ℝ)) (η ε : ℝ), 0 < η ∧ 0 < ε ∧
      (∀ φ ∈ W, ∃ H u v, |u| ≤ 1 ∧ |v| ≤ 1 ∧
        φ = tents H u (q1 M u v) (q2 M m p u v) (q3 M m u v) v) ∧
      ∀ (S' : Finset ℝ), S ⊆ S' → p ∈ S' → (∀ s ∈ S', s0 ≤ s ∧ s ≤ 1-s0) →
      ∀ (L c : ℝ) (B₀ : ℝ → ℝ) (a a' : ℝ → ℝ → ℝ → Prop), b ≤ c → c+b ≤ L → Flat B₀ c b η →
        (∀ s ∈ S, ∀ u v, a s u v) → (∀ s u v, a s u v → a' s u v) →
        (∀ s u v, c-b ≤ u → v ≤ c+b → u < v → a s u v → s ∈ S) →
        (∀ u v, c-b ≤ u → v ≤ c+b → a' p u v) →
        ∃ φ ∈ W, low S' a' L (fun t => B₀ t + φ (t-c)) + ε ≤ low S' a L (fun t => B₀ t + φ (t-c)) := by
  classical
  obtain ⟨h0, h1, hd, hd1, hM', hm', hp', hS⟩ := id h
  have hb1 : 80 ≤ b := le_trans (by rw [le_div_iff₀ h0]; linarith) hb
  obtain ⟨ρ, e, H, δ, τ, κ, η, ρ0, e0, H0, δ0, τ0, κ0, η0, hρ, ρ1, k1, k2, k3, k4, k5, k6, k7, k8, k9,
    k10, k11⟩ := consts h0 h1 hd hd1 (by linarith : 1 ≤ b)
  have σ0 : 0 < s0^4*d := by positivity
  let ψ (i j : ℤ) : ℝ → ℝ := tents H (i*δ) (q1 M (i*δ) (j*δ)) (q2 M m p (i*δ) (j*δ))
    (q3 M m (i*δ) (j*δ)) (j*δ)
  let I := (Finset.Icc (-⌈1/δ⌉) ⌈1/δ⌉).filter fun i : ℤ => |(i:ℝ)*δ| ≤ 1
  refine ⟨(I ×ˢ I).image fun q => ψ q.1 q.2, η, ρ/2, η0, by positivity, fun φ hφ => ?_, ?_⟩
  · obtain ⟨⟨i, j⟩, hq, rfl⟩ := Finset.mem_image.1 hφ
    obtain ⟨hi, hj⟩ := Finset.mem_product.1 hq
    exact ⟨H, i*δ, j*δ, (Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2, rfl⟩
  intro S' hsub hpS hs' L c B₀ a a' hc hL hF ha haa hac hap
  have hin := menu_in h0 hs'
  have hL0 : 0 < L := by linarith
  have hapS : ∀ s ∈ S, ∀ u v, a' s u v := fun s hs u v => haa _ _ _ (ha s hs u v)
  -- a good tree for B₀
  obtain ⟨⟨T, hT⟩, hTl⟩ := exists_lt_of_ciInf_lt
    (show low S' a L B₀ < low S' a L B₀ + ρ/16 by linarith)
  obtain ⟨u, v, u0, v0, uc, vc, l0, l1, hbase⟩ := base hF h0 hs' η0.le k11 hb hsub ⟨M, hM⟩ h1 ha haa
    T (by linarith : (0:ℝ) ≤ c) (by linarith : c ≤ L) (by linarith) hT
  -- the net
  set i : ℤ := ⌈(u-c)/δ⌉ with hi
  set j : ℤ := ⌊(v-c)/δ⌋ with hj
  have i1 : u-c ≤ i*δ := (div_le_iff₀ δ0).1 (Int.le_ceil _)
  have i2 : i*δ < u-c+δ := by
    have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((u-c)/δ)) δ0
    rwa [add_mul, div_mul_cancel₀ _ δ0.ne', one_mul] at this
  have j1 : j*δ ≤ v-c := (le_div_iff₀ δ0).1 (Int.floor_le _)
  have j2 : v-c-δ < j*δ := by
    have := mul_lt_mul_of_pos_right (Int.sub_one_lt_floor ((v-c)/δ)) δ0
    rwa [sub_mul, div_mul_cancel₀ _ δ0.ne', one_mul] at this
  have hI (i : ℤ) (h : |(i:ℝ)*δ| ≤ 1) : i ∈ I := by
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ?_, h⟩
    rw [abs_le] at h
    have h2 : (i:ℝ) ≤ 1/δ := (le_div_iff₀ δ0).2 h.2
    have h3 : -(1/δ) ≤ (i:ℝ) := by
      rw [← neg_div]; exact (div_le_iff₀ δ0).2 h.1
    constructor
    · have : -(i:ℝ) ≤ ⌈1/δ⌉ := (by linarith : -(i:ℝ) ≤ 1/δ).trans (Int.le_ceil _)
      have : -i ≤ ⌈1/δ⌉ := by exact_mod_cast this
      linarith
    · exact_mod_cast h2.trans (Int.le_ceil _)
  refine ⟨ψ i j, Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2
    ⟨hI i (abs_le.2 ⟨by linarith, by linarith⟩), hI j (abs_le.2 ⟨by linarith, by linarith⟩)⟩, rfl⟩, ?_⟩
  have i1' : u ≤ c+i*δ := by linarith
  have i2' : c+i*δ ≤ u+δ := by linarith
  have j1' : c+j*δ ≤ v := by linarith
  have j2' : v-δ ≤ c+j*δ := by linarith
  set u' := c+i*δ with hu'
  set v' := c+j*δ with hv'
  have uv : u' < v' := by linarith
  have uvl : s0/2 ≤ v'-u' := by linarith
  have eψ (t : ℝ) : ψ i j (t-c) =
      tents H u' (q1 M u' v') (q2 M m p u' v') (q3 M m u' v') v' t := by
    obtain ⟨z1, z3, z2⟩ := q_shift (M := M) (m := m) (p := p) (u := u') (v := v') c
    have a1 : (i:ℝ)*δ = u'-c := by rw [hu']; ring
    have a2 : (j:ℝ)*δ = v'-c := by rw [hv']; ring
    change tents H _ _ _ _ _ _ = _
    rw [a1, a2, z1, z2, z3, tents_shift]
  set w := tents H u' (q1 M u' v') (q2 M m p u' v') (q3 M m u' v') v' with hw
  simp only [eψ]
  set B : ℝ → ℝ := fun t => B₀ t + w t with hBd
  have hP := h.pts uv e0 (k1.trans_le (mul_le_mul_of_nonneg_left uvl σ0.le))
  have wout (t : ℝ) (ht : t ≤ u' ∨ v' ≤ t) : B t = B₀ t := by
    rw [hBd]; exact (congrArg _ (tents_out hP ht)).trans (add_zero _)
  obtain ⟨r1, r2⟩ := rho_le h uv uvl
  rw [← hρ] at r1 r2
  have βsmall := bias_small h uv (by linarith : v'-u' ≤ 1)
  set β := bias u' (q1 M u' v') (q2 M m p u' v') (q3 M m u' v') v' with hβ
  -- the upper bound
  have up : low S' a' L B ≤ treeCost B₀ T 0 L + β + δ/2 + ρ/16 := by
    obtain ⟨T', o, hT'⟩ := hbase (gTree (hsub hM) (hsub hm) hpS)
      ⟨hapS M hM _ _, trivial, hapS m hm _ _, ⟨hap _ _ (by
        have := (cut_in (hin M (hsub hM)) (by linarith : u < v)).1
        change c-b ≤ u+M*(v-u)
        linarith) (by
        have c1 := cut_in (hin M (hsub hM)) (by linarith : u < v)
        have c2 := cut_in (hin m (hsub hm)) c1.2
        exact c2.2.le.trans (by linarith)), trivial, trivial⟩, trivial⟩
    have a1 := (low_le hin hL0 B o).trans (hT' B fun t ht => wout t (by
      rcases ht with ht | ht
      · left; linarith
      · right; linarith))
    have a2 := gain_up h (hsub hM) (hsub hm) hpS hF hP H0.le δ0.le k5 k7 h0 (by linarith) (by linarith)
      i1' i2' j1' j2' (by linarith) l0 l1 (by linarith)
    linarith
  have lower := gain_low hF h0 hs' η0.le k11 hb hsub ⟨M, hM⟩ h1 ha hac τ0 k8 k9 k10 ρ1 (by linarith) hc hL
    (by linarith) (by linarith) uv (by linarith) hP r1 r2 H0.le k3
  have : ρ/2 + (β + δ/2 + ρ/8) ≤ min (1/2) (β + ρ - 2*e - ρ/8) := le_min (by linarith) (by linarith)
  linarith

end OracleCount.MenuStrict
