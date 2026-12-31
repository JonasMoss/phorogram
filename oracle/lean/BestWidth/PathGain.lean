module
public import BestWidth.Telescope
import Mathlib.Tactic

/-! On one path, many small steps in the least width gain a fixed amount in every good block. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {v s t θ M ε p L : ℝ} {l m : List Bin} {W : Path}

/-- The j-th block of length 36: a sharp peak in the first and in the last third, and a tent in the middle. -/
def GoodBlock (M ε : ℝ) (W : Path) (j : ℕ) : Prop :=
  (∃ x, Peak M ε (1/16) (block (3*j) W) x) ∧ (∀ x : Clock, |block (3*j+1) W x/M-mid (12+x)| ≤ ε) ∧
    ∃ x, Peak M ε (1/16) (block (3*j+2) W) x

theorem block_eq (W : Path) (i : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 12) :
    block i W ⟨x,h0,h1⟩ = W (12*i+x)-W (12*i) := by
  simp only [block,shift,ContinuousMap.coe_mk,max_eq_left h0]
  rw [add_comm x]; push_cast; rfl

theorem good_shaped {j : ℕ} {x₁ x₂ : Clock} (hM : 0 < M) (hε0 : 0 < ε) (hε : ε ≤ 1/64) (hθ : 648*|θ|/M ≤ ε)
    (h1 : Peak M ε (1/16) (block (3*j) W) x₁) (h2 : ∀ x : Clock, |block (3*j+1) W x/M-mid (12+x)| ≤ ε)
    (h3 : Peak M ε (1/16) (block (3*j+2) W) x₂) (h4 : |(x₁:ℝ)-6| ≤ 2*ε) (h5 : |(x₂:ℝ)-6| ≤ 2*ε) :
    Shaped (recentered W θ M (36*j) (W (36*j))) (36*j) (36*j+x₁) (36*j+24+x₂) ε (4*ε) := by
  refine ⟨⟨hε0.le,hε⟩,by rwa [add_sub_cancel_left],
    by rwa [show 36*(j:ℝ)+24+x₂-36*j-30 = x₂-6 by ring],fun x hx hx' => ?_⟩
  set u : ℝ := 36*j
  have a1 := x₁.2.1
  have a2 := x₂.2.2
  have drift : |recentered W θ M u (W u) x-(W x-W u)/M| ≤ ε := by
    have := recentered_drift W θ 0 u (W u) hM (x := x) (by linarith) (by linarith)
    rw [sub_zero] at this
    have e : recentered W 0 M u (W u) x = (W x-W u)/M := by unfold recentered; ring
    rw [e] at this
    exact this.trans hθ
  have e0 : (12:ℝ)*(3*j:ℕ) = u := by push_cast; ring
  have e1 : (12:ℝ)*(3*j+1:ℕ) = u+12 := by push_cast; ring
  have e2 : (12:ℝ)*(3*j+2:ℕ) = u+24 := by push_cast; ring
  have b1 (z : ℝ) (g0 : 0 ≤ z) (g1 : z ≤ 12) : |(W (u+z)-W u)/M-tent 6 z| ≤ ε := by
    have := h1.2.1 ⟨z,g0,g1⟩; rwa [block_eq,e0] at this
  have b2 (z : ℝ) (g0 : 0 ≤ z) (g1 : z ≤ 12) : |(W (u+12+z)-W (u+12))/M-mid (12+z)| ≤ ε := by
    have := h2 ⟨z,g0,g1⟩; rwa [block_eq,e1] at this
  have b3 (z : ℝ) (g0 : 0 ≤ z) (g1 : z ≤ 12) : |(W (u+24+z)-W (u+24))/M-tent 6 z| ≤ ε := by
    have := h3.2.1 ⟨z,g0,g1⟩; rwa [block_eq,e2] at this
  have c1 := abs_le.mp (b1 12 (by norm_num) le_rfl)
  have c2 := abs_le.mp (b2 12 (by norm_num) le_rfl)
  rw [tent_right (by norm_num)] at c1
  rw [mid_right (by norm_num),show u+12+12 = u+24 by ring] at c2
  have split (a b c : ℝ) : (a-c)/M = (a-b)/M+(b-c)/M := by ring
  have d := abs_le.mp drift
  set y := recentered W θ M u (W u) x
  rcases le_or_gt (x-u) 12 with g|g
  · have := abs_le.mp (b1 (x-u) (by linarith) g)
    rw [add_sub_cancel] at this
    have e : shape (x-u) = tent 6 (x-u) := by
      unfold shape; rw [mid_left (by linarith),tent_left (c := 30) (by linarith)]; ring
    rw [e]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  rcases le_or_gt (x-u) 24 with g'|g'
  · have := abs_le.mp (b2 (x-u-12) (by linarith) (by linarith))
    rw [show u+12+(x-u-12) = x by ring,show 12+(x-u-12) = x-u by ring] at this
    have e : shape (x-u) = mid (x-u) := by
      unfold shape; rw [tent_right (c := 6) (by linarith),tent_left (c := 30) (by linarith)]; ring
    have e3 := split (W x) (W (u+12)) (W u)
    rw [e]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have := abs_le.mp (b3 (x-u-24) (by linarith) (by linarith))
    rw [show u+24+(x-u-24) = x by ring] at this
    have e : shape (x-u) = tent 6 (x-u-24) := by
      unfold shape; rw [tent_right (c := 6) (by linarith),mid_right (by linarith)]
      unfold tent; rw [show x-u-24-6 = x-u-30 by ring]; ring
    have e3 := split (W x) (W (u+24)) (W u)
    have e4 := split (W (u+24)) (W (u+12)) (W u)
    rw [e]; exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- One step in the least width, in all good blocks. -/
theorem step_gain {v v' κ : ℝ} {N : ℕ} [DecidablePred (GoodBlock M (1/10^9) W)] {s t : ℕ → ℝ} (hM : 0 < M) (hp : 0 ≤ p)
    (hκ : 0 < κ) (h1 : 1 ≤ v) (hvv : v ≤ v') (hv' : v' ≤ 1+1/10^5)
    (hL : 36*(N:ℝ) ≤ L) (hL1 : 2 ≤ L)
    (hb : ∀ j, GoodBlock M (1/10^9) W j → 36*(j:ℝ) ≤ s j ∧ s j < t j ∧ t j ≤ 36*((j:ℝ)+1))
    (hs : ∀ j, GoodBlock M (1/10^9) W j →
      Shaped (recentered W θ M (36*j) (W (36*j))) (36*j) (s j) (t j) (1/10^9) (4*(1/10^9)))
    (hc : ∀ j < N, GoodBlock M (1/10^9) W j → ∀ l, Wide v' 0 L l →
      (∀ k, Wide v' 0 L k → total (cost W θ p 0) l ≤ total (cost W θ p 0) k) →
      CutAt v' 0 L (s j) l ∧ CutAt v' 0 L (t j) l) :
    bestAt θ v p 0 L W+(∑ j ∈ Finset.range N, if GoodBlock M (1/10^9) W j then
      (M^2*(top v (recentered W θ M (36*j) (W (36*j))) (p/M^2) (s j) (t j)-
        top v' (recentered W θ M (36*j) (W (36*j))) (p/M^2) (s j) (t j))-κ) else 0) ≤ bestAt θ v' p 0 L W := by
  have hv0 : 0 < v := by linarith
  have hv0' : 0 < v' := by linarith
  have hM2 : 0 < M^2 := by positivity
  have hP : 0 ≤ p/M^2 := by positivity
  obtain ⟨l,hl,he⟩ := bestAt_attained θ hv0' (show v' ≤ L by linarith) p 0 W
  obtain ⟨l',g1,g2⟩ := improve (cost W θ p 0) hv0' hvv (GoodBlock M (1/10^9) W) s t (g := fun j => M^2*(top v (recentered W θ M (36*j) (W (36*j))) (p/M^2) (s j) (t j)-
        top v' (recentered W θ M (36*j) (W (36*j))) (p/M^2) (s j) (t j))-κ) hb N L l hl
    (fun j hj h => hc j hj h l hl fun k hk => by rw [he]; exact bestAt_le θ hv0' (by linarith) p 0 W hk)
    fun j hj h u m w _ hm => by
      have hS := hs j h
      have hη : 4*(1/10^9:ℝ) ≤ 1/2 := by norm_num
      set y := recentered W θ M (36*j) (W (36*j))
      obtain ⟨_,⟨m',hm',rfl⟩,h3⟩ := exists_lt_of_lt_csSup (hS.nonempty (v := v) (by linarith) (p/M^2))
        (show top v y (p/M^2) (s j) (t j)-κ/M^2 < top v y (p/M^2) (s j) (t j) by
          have : 0 < κ/M^2 := by positivity
          linarith)
      refine ⟨m',hm',?_⟩
      have h4 := cost_energy h1 hm' (hm.mono hvv) W θ p (36*j) (W (36*j)) hM
      have h5 := le_csSup (hS.bdd hη (h1.trans hvv) (by linarith) hP) ⟨m,hm,rfl⟩
      change _ ≤ top v' y (p/M^2) (s j) (t j) at h5
      have h6 := mul_le_mul_of_nonneg_left (sub_le_sub h5 h3.le) hM2.le
      have h7 : M^2*(κ/M^2) = κ := by field_simp
      rw [← h4] at h6
      linarith
  rw [he] at g2
  linarith [bestAt_le θ hv0 (show v ≤ L by linarith) p 0 W g1]

open Classical in
/-- **The gain on one path.** -/
theorem path_gain {v θ : ℕ → ℝ} {n N : ℕ} (hM : 0 < M) (hp : 0 ≤ p) (hpM : p/M^2 ≤ 1/10^7)
    (hθ0 : θ 0 ≤ M/10^12) (hθn : ∀ k, 0 ≤ θ k) (hθ : Antitone θ)
    (h0 : v 0 = 1) (hv : Monotone v) (hvn : v n ≤ 1+1/10^5) (hvn' : 1+1/(2*10^5) ≤ v n)
    (hL : 36*(N:ℝ) ≤ L) (hL1 : 2 ≤ L) (W : Path) :
    ∑ k ∈ Finset.range n, bestAt (θ k) (v k) p 0 L W+M^2/10^6*(∑ j ∈ Finset.range N, if GoodBlock M (1/10^9) W j then (1:ℝ) else 0) ≤
      ∑ k ∈ Finset.range n, bestAt (θ k) (v (k+1)) p 0 L W := by
  have hM2 : 0 < M^2 := by positivity
  have hv1 (k : ℕ) : 1 ≤ v k := h0 ▸ hv (Nat.zero_le k)
  have hv2 {k : ℕ} (hk : k ≤ n) : v k ≤ 1+1/10^5 := (hv hk).trans hvn
  have hθk (k : ℕ) : |θ k| ≤ M/10^12 := by rw [abs_of_nonneg (hθn k)]; exact (hθ (Nat.zero_le k)).trans hθ0
  have hP : p ≤ M^2/2000 := by rw [div_le_iff₀ hM2] at hpM; linarith
  have sel (j : ℕ) : ∃ st : ℝ × ℝ, GoodBlock M (1/10^9) W j →
      (36*(j:ℝ) ≤ st.1 ∧ st.1 < st.2 ∧ st.2 ≤ 36*((j:ℝ)+1)) ∧
      (∀ k, Shaped (recentered W (θ k) M (36*j) (W (36*j))) (36*j) st.1 st.2 (1/10^9) (4*(1/10^9))) ∧
      (j < N → ∀ k < n, ∀ l, Wide (v (k+1)) 0 L l →
        (∀ m, Wide (v (k+1)) 0 L m → total (cost W (θ k) p 0) l ≤ total (cost W (θ k) p 0) m) →
        CutAt (v (k+1)) 0 L st.1 l ∧ CutAt (v (k+1)) 0 L st.2 l) := by
    by_cases h : GoodBlock M (1/10^9) W j
    · obtain ⟨⟨x₁,h1⟩,h2,⟨x₂,h3⟩⟩ := h
      have six {i : ℕ} {x : Clock} (hx : Peak M (1/10^9) (1/16) (block i W) x) : |(x:ℝ)-6| ≤ 2*(1/10^9) := by
        have hi : 1 ≤ 12*(i:ℝ)+12 := by
          have : (0:ℝ) ≤ i := by positivity
          linarith
        obtain ⟨l,hl,he⟩ := bestAt_attained 0 one_pos hi 0 0 W
        exact (block_cut (θ := 0) (p := 0) le_rfl (by norm_num) hM (by norm_num) (by norm_num)
          (by rw [abs_zero]; positivity) le_rfl (by positivity) hx le_rfl hl
          fun k hk => by rw [he]; exact bestAt_le 0 one_pos hi 0 0 W hk).2
      have a1 := abs_le.mp (six h1)
      have a2 := abs_le.mp (six h3)
      refine ⟨(36*j+x₁,36*j+24+x₂),fun _ => ⟨⟨by linarith [x₁.2.1],by simp only; linarith,by linarith [x₂.2.2]⟩,
        fun k => good_shaped hM (by norm_num) (by norm_num) ?_ h1 h2 h3 (six h1) (six h3),fun hj k hk l hl ho => ?_⟩⟩
      · rw [div_le_iff₀ hM]; linarith [hθk k]
      · have hj' : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
        have c1 := (block_cut (hv1 (k+1)) (hv2 hk) hM (by norm_num) (by norm_num) (by linarith [hθk k]) hp hP h1
          (T := L) (by push_cast; linarith) hl ho).1
        have c2 := (block_cut (hv1 (k+1)) (hv2 hk) hM (by norm_num) (by norm_num) (by linarith [hθk k]) hp hP h3
          (T := L) (by push_cast; linarith) hl ho).1
        rw [show 12*((3*j:ℕ):ℝ)+x₁ = 36*j+x₁ by push_cast; ring] at c1
        rw [show 12*((3*j+2:ℕ):ℝ)+x₂ = 36*j+24+x₂ by push_cast; ring] at c2
        exact ⟨c1,c2⟩
    · exact ⟨0,fun h' => absurd h' h⟩
  choose st hst using sel
  set κ := M^2/(10^6*((n:ℝ)+1))
  have hκ : 0 < κ := by positivity
  have hnκ : n*κ ≤ M^2/10^6 := by
    unfold κ
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have steps := Finset.sum_le_sum fun k (hk : k ∈ Finset.range n) =>
    have hk' := Finset.mem_range.mp hk
    step_gain (W := W) (θ := θ k) (N := N) (s := fun j => (st j).1) (t := fun j => (st j).2) hM hp hκ (hv1 k)
      (hv (Nat.le_succ k)) (hv2 hk') hL hL1 (fun j h => (hst j h).1) (fun j h => (hst j h).2.1 k)
      fun j hj h => (hst j h).2.2 hj k hk'
  rw [Finset.sum_add_distrib,Finset.sum_comm] at steps
  refine le_trans ?_ steps
  gcongr
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : GoodBlock M (1/10^9) W j
  · simp only [ite_eq_left h]
    obtain ⟨b,hs,_⟩ := hst j h
    have tel := telescope (n := n) (P := p/M^2) (v := v) (θ := θ) W hM (by positivity)
      (fun k hk => ⟨hv1 k,(hv2 hk).trans (by norm_num)⟩) h0 (fun k _ => hθ (Nat.le_succ k)) b.1
      (by linarith [b.2.2]) (by norm_num) fun k _ => hs k
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have h3 : 259200*(θ 0-θ n)/M ≤ 1/10^6 := by
      rw [div_le_iff₀ hM]; linarith [hθn n]
    have h4 : 2/v n ≤ 2-8/10^6 := by
      rw [div_le_iff₀ (by linarith [hv1 n])]; nlinarith
    have h5 : 2/10^6 ≤ ∑ k ∈ Finset.range n, (top (v k) (recentered W (θ k) M (36*j) (W (36*j))) (p/M^2) (st j).1 (st j).2-
        top (v (k+1)) (recentered W (θ k) M (36*j) (W (36*j))) (p/M^2) (st j).1 (st j).2) := by
      refine le_trans ?_ tel
      linarith
    have := mul_le_mul_of_nonneg_left h5 hM2.le
    linarith
  · simp only [ite_eq_right h,Finset.sum_const_zero,mul_zero,le_refl]

end OracleCount.BestWidth
