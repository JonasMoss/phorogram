module

public import LinearZero.RampGapStart
public import LinearZero.RampSplit

/-!
# Quantitative exclusion of a smaller final bin

Consider splitting an occupied bin of width `w` and height `h` at a
distance `d` from its right endpoint. The new right bin should have
share `g*t`, where `t` is its predicted width. The two factors in the
gain are `D = g*t - h*d` and `J = 2*d*(w-d) - D`. Both retain a strictly
positive lower bound when `d` is close to `t`. We bound the improvement
in the loss even when the original partition is only nearly optimal.
-/

noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral
open FreeCuts Rigid GapMove

private theorem stable_factors {N a w g h t d : ℝ} (hN : 1 ≤ N)
    (ha : a ∈ Set.Ioc (0:ℝ) (1/(10000*N^9)))
    (hh : 0 < h) (h4 : h ≤ 4*N) (hg : h < g) (hg2 : g^2 ≤ 25*N^2)
    (ht : 0 ≤ t) (tw : t ≤ w) (hw : w ≤ 1)
    (he : g^2 - h^2 = 2 * (h*w - g*t))
    (hm : (1/N)^2 ≤ g*t * (h*w - g*t)) (err : |d-t| ≤ 8*N^4*a) :
    1/(50*N^4) ≤ g*t - h*d ∧
    1/(50*N^4) ≤ 2*d*(w-d) - (g*t - h*d) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have aux (x : ℝ) (hx : g*t * (h*w - g*t) ≤ g^2*x) : 1/(25*N^4) ≤ x := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (hh.trans hg))
    calc
      _ ≤ 25*N^2 * (1/(25*N^4)) := mul_le_mul_of_nonneg_right hg2 (by positivity)
      _ = (1/N)^2 := by field_simp
      _ ≤ _ := hm.trans hx
  obtain ⟨m₁,m₂⟩ := Scan.margins hh ht hg he
  have budget : 10*N*|d-t| ≤ 1/(50*N^4) := by
    calc
      _ ≤ 10*N*(8*N^4*a) := mul_le_mul_of_nonneg_left err (by positivity)
      _ ≤ 10*N*(8*N^4*(1/(10000*N^9))) := by gcongr; exact ha.2
      _ ≤ _ := by field_simp; norm_num
  have he1 : |d-t| ≤ 1/8 := by
    have cap : 1/(50*N^4) ≤ 1 := by
      rw [div_le_iff₀ (by positivity), one_mul]
      linarith [show 1 ≤ N^4 from one_le_pow₀ hN]
    linarith only [budget,cap,mul_le_mul_of_nonneg_right hN (abs_nonneg (d-t))]
  obtain ⟨hl,hu⟩ := abs_le.mp he1
  have e1 : |h * (d-t)| ≤ 1/(50*N^4) := by
    rw [abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_right (by linarith : h ≤ 10*N) (abs_nonneg _)).trans budget
  have e2 : |(2*(w-d-t)+h) * (d-t)| ≤ 1/(50*N^4) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)).trans budget
    exact abs_le.mpr (by constructor <;> linarith)
  have twice : 1/(25*N^4) = 2*(1/(50*N^4)) := by field_simp; norm_num
  constructor <;> linarith only [twice,aux _ m₁,aux _ m₂,(abs_le.mp e1).2,(abs_le.mp e2).1]

private theorem gain_bound {N w s z D : ℝ} (hN : 0 < N)
    (hw : 0 < w) (hw1 : w ≤ 1) (hs : 0 < s) (hs4 : 4*s ≤ w^2)
    (hz : z*s = D*w) (hD : 1/(50*N^4) ≤ D) (hJ : 1/(50*N^4) ≤ 2*s-D) :
    1/(625*N^8) ≤ s/w * (z*(2*w-z)) := by
  have hD0 := (show 0 < 1/(50*N^4) by positivity).trans_le hD
  have hJ0 := (show 0 < 1/(50*N^4) by positivity).trans_le hJ
  have le : 4*(2*s-D) ≤ 2*w-z := by
    apply le_of_mul_le_mul_right _ hs
    calc
      _ = (2*s-D)*(4*s) := by ring
      _ ≤ (2*s-D)*w := mul_le_mul_of_nonneg_left (hs4.trans (by nlinarith)) hJ0.le
      _ = _ := by linarith only [hz]
  have e : s/w*z = D := by
    rw [div_mul_eq_mul_div, mul_comm s z,hz,mul_div_cancel_right₀ _ hw.ne']
  calc
    _ = 1/(50*N^4) * (4*(1/(50*N^4))) := by field_simp; ring
    _ ≤ D * (4*(2*s-D)) := mul_le_mul hD (by gcongr) (by positivity) hD0.le
    _ ≤ D * (2*w-z) := mul_le_mul_of_nonneg_left le hD0.le
    _ = _ := by rw [← mul_assoc,e]

variable {n : ℕ} {X : Fin n → ℝ} {u v : List Knot} {p q r : Knot} {a e : ℝ}

/-- The proposed split lies strictly inside this bin and improves the
reduced loss by at least `1/(625*n^8)`. -/
theorem gain_split (hn : 0 < n) (ha : 0 < a) (ha' : a ≤ 1/(10000*(n:ℝ)^9))
    (hp : IsPartition X (u ++ p :: q :: v)) (hl : loss ramp n (u ++ p :: q :: v) ≤ 0)
    (pr : p.2 < r.2) (rq : r.2 < q.2) {g : ℝ} (hg : 0 < g)
    (eq : g^2 - height n p q ^ 2 = 2 * Scan.share n p.2 r.2)
    (err : |(q.1-r.1) - Scan.share n r.2 q.2 / g| ≤ 8*(n:ℝ)^4*a) :
    p.1 < r.1 ∧ r.1 < q.1 ∧
    1/(625*(n:ℝ)^8) ≤ binLoss ramp n p q - (binLoss ramp n p r + binLoss ramp n r q) := by
  obtain ⟨h0,pq,h1,_⟩ := step hp
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h4 := (size_control hn hp hl (pr.trans rq)).1
  have hh := height_pos hn pq (pr.trans rq)
  have pn : 0 < 1 / (n:ℝ) := by positivity
  have hL := Scan.share_lb hn pr
  have hR := Scan.share_lb hn rq
  have hlt : height n p q < g := by nlinarith
  have hg2 : g^2 ≤ 25*(n:ℝ)^2 := by
    have rn : (r.2:ℝ) ≤ n := by
      exact_mod_cast rq.le.trans ((hp.count q (by simp)).2.trans (upto_le X _))
    have ub : Scan.share n p.2 r.2 ≤ 1 :=
      (sub_le_self _ (by positivity)).trans ((div_le_one (by positivity)).mpr rn)
    nlinarith [pow_le_pow_left₀ hh.le h4 2]
  have gt : g*(Scan.share n r.2 q.2/g) = Scan.share n r.2 q.2 := mul_div_cancel₀ _ hg.ne'
  have rem : height n p q * (q.1-p.1) - g*(Scan.share n r.2 q.2/g) = Scan.share n p.2 r.2 := by
    rw [height_mul hn pq,gt]
    unfold Scan.share
    ring
  have tw : Scan.share n r.2 q.2/g ≤ q.1-p.1 := by
    apply le_of_mul_le_mul_left _ hg
    linarith [mul_lt_mul_of_pos_right hlt (sub_pos.mpr pq)]
  obtain ⟨hD,hJ⟩ := stable_factors hN ⟨ha,ha'⟩ hh h4 hlt hg2
    (div_nonneg (pn.le.trans hR) hg.le) tw (by linarith)
    (by rw [rem]; exact eq)
    (by rw [rem,gt,sq]; exact mul_le_mul hR hL pn.le (pn.le.trans hR)) err
  rw [gt] at hD hJ
  have hs : 0 < (r.1-p.1)*(q.1-r.1) := by
    linarith only [hD,hJ,show 0 < 1/(50*(n:ℝ)^4) by positivity]
  obtain ⟨hr1,hr2⟩ : p.1 < r.1 ∧ r.1 < q.1 := by
    rcases mul_pos_iff.mp hs with h|h <;> constructor <;> linarith [h.1,h.2]
  refine ⟨hr1,hr2,?_⟩
  rw [cut_ramp hn h0 hr1 hr2 h1]
  refine gain_bound (by positivity) (sub_pos.mpr pq) (by linarith) hs ?_ ?_ hD ?_
  · linarith only [sq_nonneg ((r.1-p.1)-(q.1-r.1))]
  · unfold Scan.share
    linear_combination (r.1-p.1) * height_mul hn hr2 -
      (q.1-r.1) * height_mul hn hr1 + (q.1-r.1) * height_mul hn pq
  · linarith only [hJ]

/-- No near-minimizing bin admits a smaller right share at an allowed
knot within the stated tolerance of its predicted left endpoint. -/
theorem gain_exclude (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (inj : Function.Injective X) (ha : 0 < a) (ha' : a ≤ 1/(10000*(n:ℝ)^9))
    (he : e < 1/(625*(n:ℝ)^8)) (hp : Candidate X e (u ++ p :: q :: v))
    (hr : r ∈ Rigid.allowed X) (pr : p.2 < r.2) (rq : r.2 < q.2)
    {g : ℝ} (hg : 0 < g) (eq : g^2 - height n p q ^ 2 = 2 * Scan.share n p.2 r.2)
    (err : |(q.1-r.1) - Scan.share n r.2 q.2 / g| ≤ 8*(n:ℝ)^4*a) : False := by
  obtain ⟨P,hP⟩ := exists_optimal ramp_density hn (fun i => Set.Ioo_subset_Icc_self (inside i))
  have h1 : e ≤ 1 := by
    apply he.le.trans
    rw [div_le_iff₀ (by positivity),one_mul]
    have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith [show 1 ≤ (n:ℝ)^8 from one_le_pow₀ hN]
  have hl : loss ramp n (u ++ p :: q :: v) ≤ 0 := by
    linarith only [hp.cost,value_eq inj hP,uniform_bound hn hP,h1]
  obtain ⟨hpr,hrq,gain⟩ := gain_split hn ha ha' hp.feasible hl pr rq hg eq err
  have le := hP.2 _ (hp.feasible.insert (z := r) hpr hrq hr)
  rw [← value_eq inj hP,loss_insert] at le
  linarith only [gain,hp.cost,le,he]

end LinearZero.GapIntegral
