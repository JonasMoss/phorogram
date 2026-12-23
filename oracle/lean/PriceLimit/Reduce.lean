module

public import PriceLimit.LocalX
public import PriceLimit.Sure
import Mathlib.Tactic

/-! # Lemma F for one path

`mrg_split` cuts the cost of thinning into blocks J. `one_path` is the deterministic part of
Lemma F: given the conclusions of Lemma B for the three functionals of `LocalX`, the cost is `a`
times the local time, up to small terms. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {N R p j n b x i k K : ℕ} {σ d δ r z : ℝ} {g e u : ℕ → ℝ}

open Classical in
/-- Number of blocks J' in J with a contact. -/
def vis (R n : ℕ) (e : ℕ → ℝ) : ℕ :=
  ((Finset.range R).filter fun i => ∃ x ∈ Finset.Ico (i*n) ((i+1)*n), e x * e (x+1) ≤ 0).card

theorem blk_shift (s d : ℝ) (e : ℕ → ℝ) (a : ℕ) {q : ℕ} (h : p ≤ q) :
    blk s d (fun x => e (a+x)) 1 p q = blk s d e 1 (a+p) (a+q) := by
  have := blk_image (j := 1) (a := a) (c := 1) (d := d) (d' := d) (by norm_num) (one_dvd a)
    (by norm_num) (by norm_num) s e h
  simpa only [one_pow, one_mul] using this.symm

/-- The cost of thinning, cut into K blocks J. -/
theorem mrg_split (hσ : 0 < σ) (hd : 0 < d) (hn : 0 < n) (hR : 0 < R) (hK : 0 < K) (e : ℕ → ℝ) :
    |mrg (σ^3) d (zer e 1 0 (K*(R*n))) 0 (K*(R*n)) / σ^(5/2:ℝ) -
      ∑ k ∈ Finset.range K, FM σ d R n 1 (fun x => e (k*(R*n)+x))| ≤
        √σ + 2*√σ*∑ k ∈ Finset.range K, (vis R n (fun x => e (k*(R*n)+x)) : ℝ) := by
  classical
  have hS : 0 < σ^(5/2:ℝ) := by positivity
  have hm : K*(R*n) = K*R*n := by ring
  set Y := (Finset.Ico 0 (K*R*n)).filter fun x => 1 ∣ x ∧ e x * e (x+1) ≤ 0
  have h1 := mrg_blocks (s := σ^3) (by positivity) hd hn (Nat.mul_pos hK hR) Y
    fun y hy => by
      have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hy).1).2
      exact Finset.mem_range.2 this
  have hz : insert 0 (insert (K*R*n) Y) = zer e 1 0 (K*R*n) := rfl
  have hin {i x : ℕ} (hi : i < K*R) (hx : x < (i+1)*n) : x < K*R*n :=
    hx.trans_le (Nat.mul_le_mul_right n hi)
  have hb : ∀ i ∈ Finset.range (K*R),
      mrg (σ^3) d (insert (i*n) (insert ((i+1)*n) (Y ∩ Finset.Ico (i*n) ((i+1)*n))))
        (i*n) ((i+1)*n) - σ^3 = blk (σ^3) d e 1 (i*n) ((i+1)*n) := fun i hi => by
    unfold blk
    congr 2
    ext y
    rw [mem_zer_step]
    simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_Ico, Y, Finset.mem_filter]
    have := hin (x := y) (Finset.mem_range.1 hi)
    refine or_congr_right (or_congr_right ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨y.zero_le,
      this h.1.2⟩, h.2⟩, h.1⟩⟩)
  have hv : ((Finset.range (K*R)).filter fun i =>
      (Y ∩ Finset.Ico (i*n) ((i+1)*n)).Nonempty).card =
        ∑ k ∈ Finset.range K, (vis R n (fun x => e (k*(R*n)+x)) : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rw [sum_range_blocks]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [vis, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hki : k*R+i < K*R := by
      have h2 := Finset.mem_range.1 hk
      have h3 := Finset.mem_range.1 hi
      calc k*R+i < (k+1)*R := by rw [add_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right R h2
    have e1 : (k*R+i)*n = k*(R*n)+i*n := by ring
    have e2 : (k*R+i+1)*n = k*(R*n)+(i+1)*n := by ring
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      obtain ⟨h2, h3⟩ := Finset.mem_inter.1 hy
      obtain ⟨-, -, h4⟩ := Finset.mem_filter.1 h2
      rw [e1, e2, Finset.mem_Ico] at h3
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (show k*(R*n) ≤ y by omega)
      exact ⟨x, Finset.mem_Ico.2 (by omega), h4⟩
    · rintro ⟨x, hx, h4⟩
      rw [Finset.mem_Ico] at hx
      have h3 : k*(R*n)+x < (k*R+i+1)*n := by omega
      exact ⟨k*(R*n)+x, Finset.mem_inter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, hin hki h3⟩, one_dvd _, h4⟩,
          Finset.mem_Ico.2 ⟨by omega, h3⟩⟩⟩
  have hf : ∑ i ∈ Finset.range (K*R), blk (σ^3) d e 1 (i*n) ((i+1)*n) =
      (∑ k ∈ Finset.range K, FM σ d R n 1 (fun x => e (k*(R*n)+x)))*σ^(5/2:ℝ) := by
    rw [sum_range_blocks, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [FM, div_mul_cancel₀ _ hS.ne']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [blk_shift _ _ _ _ (small_lt hn i).le]
    congr 1 <;> ring
  rw [hz] at h1
  simp only at h1
  rw [Finset.sum_congr rfl hb, hf, hv, ← hm, cube_split hσ] at h1
  obtain ⟨h2, h3⟩ := h1
  rw [cube_split hσ]
  set T := ∑ k ∈ Finset.range K, FM σ d R n 1 (fun x => e (k*(R*n)+x))
  set V := ∑ k ∈ Finset.range K, (vis R n (fun x => e (k*(R*n)+x)) : ℝ)
  set m := mrg (σ^(5/2:ℝ)*√σ) d (zer e 1 0 (K*(R*n))) 0 (K*(R*n))
  have h4 : 0 ≤ σ^(5/2:ℝ)*√σ := by positivity
  rw [abs_of_nonneg, sub_le_iff_le_add, div_le_iff₀ hS]
  · linarith
  · rw [sub_nonneg, le_div_iff₀ hS]; linarith

theorem vis_le (R n : ℕ) (e : ℕ → ℝ) : vis R n e ≤ R := by
  unfold vis
  exact (@Finset.card_filter_le _ _ _ fun _ => Classical.propDecidable _).trans
    (Finset.card_range R).le

/-- A block with a contact has a near cell. -/
theorem vis_near (hu : ∀ x ≤ R*n, |u x| ≤ r) :
    √(n*d)*(vis R n (fun x => z + path d g x - u x) : ℝ) ≤ XV d r R n g z := by
  unfold XV vis
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card fun i h => ?_))
    (Real.sqrt_nonneg _)
  simp only [Finset.mem_filter] at h ⊢
  obtain ⟨hi, x, hx, h⟩ := h
  have h1 := (Finset.mem_Ico.1 hx).2.trans_le (small_le le_rfl (Finset.mem_range.1 hi))
  exact ⟨hi, x, hx, near_of_cross (e := fun x => z + path d g x) (hu x h1.le) (hu (x+1) h1) h⟩

/-- The error in Lemma F per unit length. -/
def errF (Λ A₀ : ℝ) (N R : ℕ) (η ps δ σ t : ℝ) : ℝ :=
  (2/√N + 4*N^(5/2:ℝ)*η)*(1960*A₀+t) + √R*N^(5/2:ℝ)*(1050*√ps*A₀+t) + t +
    8610*√((1 + Real.log R)/√R)*A₀ + 7000*δ*A₀ +
      (2*√σ*R + (√R*N^(5/2:ℝ)+31)*√(R*N*σ))*(Λ/δ^2)

set_option maxHeartbeats 400000 in
/-- **Lemma F for one path and one curve.** The numbers mM, mV and mE are the means of the three
functionals, and t is the rate of Lemma B. -/
theorem one_path {Λ A₀ η ps t a : ℝ} {E : Set ((ℕ → ℝ) × ℝ)} {mM mV mE : ℝ → ℝ} {G : Finset ℕ}
    {v : ℕ → ℝ} (hN : 0 < N) (hR : 0 < R) (hp : 0 < p) (hj : 0 < j) (hσ : 0 < σ)
    (hd : p*j*d = σ) (hn : n = N*p*j) (hb : b = R*n) (hK : 0 < K) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1/2)
    (ha : 0 ≤ a) (ha1 : a ≤ 31) (hG : G ⊆ Finset.range K)
    (hbad : ((Finset.range K \ G).card : ℝ) ≤ Λ*((K*b:ℕ)*d)/δ^2)
    (hu : ∀ k ∈ G, ∀ x, k*b ≤ x → x ≤ (k+1)*b →
      |u x - v k| ≤ 2*δ*√(R*N*σ))
    (hT : ∀ y, locT d b (K*b) (fun x => path d g x - u x - y) ≤
      A₀*((K*b:ℕ)*d))
    (hE : ∀ (g u : ℕ → ℝ) (z : ℝ), (g, z) ∉ E → (∀ x ≤ b, |u x| ≤ 2*δ*√(R*N*σ)) →
      ∀ i < R, Close d (η*σ)
        (zer (fun x => z + path d g x - u x) 1 (i*n) ((i+1)*n))
        (zer (fun x => z + path d g x) j (i*n) ((i+1)*n)))
    (hmM : ∀ z, |mM z - a*(√(R*N*σ)*hat (z/√(R*N*σ)))| ≤
      123*√((1 + Real.log R)/√R)*√(R*N*σ)*Real.exp (-(|z|/√(R*N*σ))))
    (hmV : ∀ z, mV z ≤ 28*√(R*N*σ)*Real.exp (-(|z|/√(R*N*σ))))
    (hmE : ∀ z, mE z ≤ 15*√ps*(√(R*N*σ)*Real.exp (-(|z|/√(R*N*σ)))))
    (bM : |∑ k ∈ G, (XM σ d R n j (shft (k*b) g) (path d g (k*b) - v k) -
      mM (path d g (k*b) - v k))| ≤ t*((K*b:ℕ)*d))
    (bV : |∑ k ∈ G, (XV d (2*δ*√(R*N*σ)) R n (shft (k*b) g)
      (path d g (k*b) - v k) - mV (path d g (k*b) - v k))| ≤
        t*((K*b:ℕ)*d))
    (bE : |∑ k ∈ G, (XE √(R*N*σ) E (shft (k*b) g) (path d g (k*b) - v k) -
      mE (path d g (k*b) - v k))| ≤ t*((K*b:ℕ)*d)) :
    |mrg (σ^3) d (zer (fun x => path d g x - u x) 1 0 (K*b)) 0 (K*b) /
      σ^(5/2:ℝ) - a*locT d b (K*b) (fun x => path d g x - u x)| ≤
        √σ + errF Λ A₀ N R η ps δ σ t * ((K*b:ℕ)*d) := by
  have hd0 := mesh_pos hp hj hσ hd
  have hlen : (b:ℝ)*d = R*N*σ := by rw [hb, hn]; exact len_block hd
  have hnd : (n:ℝ)*d = N*σ := by rw [hn]; exact len_small hd
  have hn0 : 0 < n := by rw [hn]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have hfc (g u : ℕ → ℝ) (z : ℝ) (h1 : ∀ x ≤ b, |u x| ≤ 2*δ*√(R*N*σ))
      (h2 : (g, z) ∉ E → ∀ i < R, Close d (η*σ)
        (zer (fun x => z + path d g x - u x) 1 (i*n) ((i+1)*n))
        (zer (fun x => z + path d g x) j (i*n) ((i+1)*n))) :
      |FM σ d R n 1 (fun x => z + path d g x - u x) - XM σ d R n j g z| ≤
        4*N^(5/2:ℝ)*η*XV d (2*δ*√(R*N*σ)) R n g z +
          √R*N^(5/2:ℝ)*XE √(R*N*σ) E g z := by
    subst hb hn
    exact fine_coarse hN hR hp hj hσ hd hη hη1 (by positivity) h1 h2
  have hsp := mrg_split hσ hd0 hn0 hR hK (fun x => path d g x - u x)
  have hFl := fun e => FM_le hN hR hσ hd0 hn0 hnd 1 e
  have hvn := fun (g u : ℕ → ℝ) (z : ℝ) => vis_near (R := R) (n := n) (d := d) (g := g) (u := u)
    (z := z) (r := 2*δ*√(R*N*σ))
  rw [← hb] at hsp hvn
  have hR0 : (0:ℝ) < R := Nat.cast_pos.2 hR
  have hN0 : (0:ℝ) < N := Nat.cast_pos.2 hN
  have hτ : 0 < R*N*σ := by positivity
  set w := √(R*N*σ) with hwdef
  have hw : 0 < w := by positivity
  set l := ((K*b:ℕ):ℝ)*d with hl
  have hl0 : 0 < l := by positivity
  set c0 := √R*N^(5/2:ℝ) with hc0
  have hc0' : 0 ≤ c0 := by positivity
  set ε := √((1 + Real.log R)/√R)
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  set e : ℕ → ℝ := fun x => path d g x - u x with he
  set z : ℕ → ℝ := fun k => path d g (k*b) - v k with hz
  set gk : ℕ → ℕ → ℝ := fun k => shft (k*b) g
  set H : ℕ → ℝ := fun k => w*hat (e (k*b)/w)
  set F : ℕ → ℝ := fun k => FM σ d R n 1 (fun x => e (k*b+x))
  set V : ℕ → ℝ := fun k => (vis R n (fun x => e (k*b+x)) : ℝ)
  have hA : 0 ≤ A₀*l := by
    refine le_trans ?_ (hT 0)
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (hat_nonneg _)
  -- the block in local coordinates
  have hloc (k x : ℕ) : z k + path d (gk k) x - (u (k*b+x) - v k) = e (k*b+x) := by
    simp only [hz, he, gk, path_shft]; ring
  have hul : ∀ k ∈ G, ∀ x ≤ b, |u (k*b+x) - v k| ≤ 2*δ*w := fun k hk x hx =>
    hu k hk _ (Nat.le_add_right _ _) (by rw [add_mul]; omega)
  -- the exponential sums
  have hs1 : ∑ k ∈ Finset.range K, Real.exp (-(|e (k*b)|/w)) ≤ 25*(A₀*l)/w := by
    have h1 := exp_sum_le (d := d) (A := A₀) (b := b) (m := K*b) (e := e) hd0 hb0 hT
    rwa [Nat.mul_div_cancel _ hb0, hlen, mul_assoc 25] at h1
  have hs2 : ∑ k ∈ G, Real.exp (-(|z k|/w)) ≤ 70*(A₀*l)/w := by
    have h1 : ∀ k ∈ G, Real.exp (-(|z k|/w)) ≤ Real.exp 1*Real.exp (-(|e (k*b)|/w)) :=
        fun k hk => by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h2 := hul k hk 0 (Nat.zero_le _)
      rw [add_zero] at h2
      have h3 : |e (k*b)| ≤ |z k| + w := by
        have h4 : e (k*b) = z k - (u (k*b) - v k) := by simp only [he, hz]; ring
        rw [h4]
        refine (abs_sub _ _).trans ?_
        have : 2*δ*w ≤ 1*w := by gcongr; linarith
        linarith
      have h5 : |e (k*b)|/w ≤ |z k|/w + 1 := by rw [div_add_one hw.ne']; gcongr
      linarith
    have h2 : ∑ k ∈ G, Real.exp (-(|e (k*b)|/w)) ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg hG fun _ _ _ => (Real.exp_pos _).le
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ Real.exp 1*(25*(A₀*l)/w) := by gcongr; exact h2.trans hs1
      _ = Real.exp 1*25*((A₀*l)/w) := by ring
      _ ≤ 70*((A₀*l)/w) := by gcongr; linarith [Real.exp_one_lt_d9]
      _ = _ := by ring
  have hs3 : w*∑ k ∈ G, Real.exp (-(|z k|/w)) ≤ 70*(A₀*l) := by
    calc _ ≤ w*(70*(A₀*l)/w) := by gcongr
      _ = _ := by field_simp
  -- the three functionals
  have sV : ∑ k ∈ G, XV d (2*δ*w) R n (gk k) (z k) ≤ (1960*A₀+t)*l := by
    have h1 := (abs_le.1 bV).2
    rw [Finset.sum_sub_distrib] at h1
    have h2 : ∑ k ∈ G, mV (z k) ≤ 28*(w*∑ k ∈ G, Real.exp (-(|z k|/w))) := by
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hmV (z k)
    linarith
  have sE : ∑ k ∈ G, XE w E (gk k) (z k) ≤ (1050*√ps*A₀+t)*l := by
    have h1 := (abs_le.1 bE).2
    rw [Finset.sum_sub_distrib] at h1
    have h2 : ∑ k ∈ G, mE (z k) ≤ 15*√ps*(w*∑ k ∈ G, Real.exp (-(|z k|/w))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hmE (z k)
    have h3 : 15*√ps*(w*∑ k ∈ G, Real.exp (-(|z k|/w))) ≤ 15*√ps*(70*(A₀*l)) := by gcongr
    linarith
  have sM : |∑ k ∈ G, (XM σ d R n j (gk k) (z k) - a*(w*hat (z k/w)))| ≤
      (t + 8610*ε*A₀)*l := by
    have h1 : ∑ k ∈ G, (XM σ d R n j (gk k) (z k) - a*(w*hat (z k/w))) =
        ∑ k ∈ G, (XM σ d R n j (gk k) (z k) - mM (z k)) +
          ∑ k ∈ G, (mM (z k) - a*(w*hat (z k/w))) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : |∑ k ∈ G, (mM (z k) - a*(w*hat (z k/w)))| ≤
        123*ε*(w*∑ k ∈ G, Real.exp (-(|z k|/w))) := by
      rw [← mul_assoc, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hmM (z k))
    have h3 : 123*ε*(w*∑ k ∈ G, Real.exp (-(|z k|/w))) ≤ 123*ε*(70*(A₀*l)) := by gcongr
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    linarith
  -- from the level to the curve
  have sH : |∑ k ∈ G, (a*(w*hat (z k/w)) - a*H k)| ≤ 7000*δ*A₀*l := by
    have h1 : ∀ k ∈ G, |a*(w*hat (z k/w)) - a*H k| ≤
        31*w*(2*δ*Real.exp (3/2))*Real.exp (-(|e (k*b)|/w)) := fun k hk => by
      have h2 := hul k hk 0 (Nat.zero_le _)
      rw [add_zero] at h2
      have h3 : |e (k*b)/w - z k/w| ≤ 2*δ := by
        rw [← sub_div, abs_div, abs_of_pos hw, div_le_iff₀ hw]
        have h4 : e (k*b) - z k = -(u (k*b) - v k) := by simp only [he, hz]; ring
        rwa [h4, abs_neg]
      have h5 := hat_lip (e (k*b)/w) (z k/w)
      rw [abs_div (e (k*b)), abs_of_pos hw] at h5
      rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_pos hw,
        abs_sub_comm (hat (z k/w))]
      calc _ ≤ 31*(w*(|e (k*b)/w - z k/w| * Real.exp (1/2 + |e (k*b)/w - z k/w|) *
            Real.exp (-(|e (k*b)|/w)))) := by gcongr
        _ ≤ 31*(w*(2*δ*Real.exp (3/2)*Real.exp (-(|e (k*b)|/w)))) := by gcongr; linarith
        _ = _ := by ring
    have h2 : ∑ k ∈ G, Real.exp (-(|e (k*b)|/w)) ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg hG fun _ _ _ => (Real.exp_pos _).le
    have h3 : Real.exp (3/2) ≤ 4.5 := by
      have h6 : Real.exp (3/2)^2 = Real.exp 1^3 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [h6]
      exact (pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_d9.le 3).trans (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [← Finset.mul_sum]
    calc _ ≤ 31*w*(2*δ*4.5)*(25*(A₀*l)/w) := by gcongr; exact h2.trans hs1
      _ = 6975*(δ*(A₀*l)) := by field_simp; ring
      _ ≤ 7000*(δ*(A₀*l)) := by gcongr; norm_num
      _ = _ := by ring
  -- fine and coarse contacts
  have sF : |∑ k ∈ G, (F k - XM σ d R n j (gk k) (z k))| ≤
      4*N^(5/2:ℝ)*η*((1960*A₀+t)*l) + c0*((1050*√ps*A₀+t)*l) := by
    have h1 : ∀ k ∈ G, |F k - XM σ d R n j (gk k) (z k)| ≤
        4*N^(5/2:ℝ)*η*XV d (2*δ*w) R n (gk k) (z k) + c0*XE w E (gk k) (z k) := fun k hk => by
      have h2 := hfc (gk k) (fun x => u (k*b+x) - v k) (z k) (hul k hk)
        fun h => hE _ _ _ h (hul k hk)
      simp only [hloc] at h2
      exact h2
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    gcongr
  -- visited blocks
  set P := Finset.range K \ G
  have hP : (P.card : ℝ) ≤ Λ/δ^2*l := hbad.trans (le_of_eq (by ring))
  have hsum (f : ℕ → ℝ) : ∑ k ∈ Finset.range K, f k = ∑ k ∈ P, f k + ∑ k ∈ G, f k :=
    (Finset.sum_sdiff hG).symm
  have sW : 2*√σ*∑ k ∈ Finset.range K, V k ≤ 2/√N*((1960*A₀+t)*l) + 2*√σ*R*(Λ/δ^2*l) := by
    have h1 : √(N*σ)*∑ k ∈ G, V k ≤ (1960*A₀+t)*l := by
      refine le_trans ?_ sV
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have h2 := hvn (gk k) (fun x => u (k*b+x) - v k) (z k) (hul k hk)
      simp only [hloc, hnd] at h2
      exact h2
    have h2 : ∑ k ∈ P, V k ≤ P.card*R := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun k _ => Nat.cast_le.2 (vis_le R n _)
    have h3 : √σ = √(N*σ)/√N := by
      rw [Real.sqrt_mul hN0.le]; field_simp
    rw [hsum, mul_add, add_comm]
    refine add_le_add ?_ ?_
    · calc 2*√σ*∑ k ∈ G, V k = 2/√N*(√(N*σ)*∑ k ∈ G, V k) := by rw [h3]; ring
        _ ≤ _ := by gcongr
    · calc _ ≤ 2*√σ*(P.card*R) := by gcongr
        _ ≤ 2*√σ*(Λ/δ^2*l*R) := by gcongr
        _ = _ := by ring
  -- bad blocks
  have sP : |∑ k ∈ P, (F k - a*H k)| ≤ (c0+31)*w*(Λ/δ^2*l) := by
    have h1 : ∀ k ∈ P, |F k - a*H k| ≤ (c0+31)*w := fun k _ => by
      have h2 : 0 ≤ F k := FM_nonneg hσ hd0 hn0 1 _
      have h3 : F k ≤ c0*w := hFl _
      have h4 : 0 ≤ a*H k := mul_nonneg ha (mul_nonneg hw.le (hat_nonneg _))
      have h5 : a*H k ≤ 31*(w*1) := by
        have := hat_le_one (e (k*b)/w)
        have h6 := hat_nonneg (e (k*b)/w)
        simp only [H]
        gcongr
      rw [abs_le]
      constructor <;> linarith [mul_nonneg hc0' hw.le]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
    rw [nsmul_eq_mul, mul_comm]
    gcongr
  -- together
  have hloc2 : locT d b (K*b) e = ∑ k ∈ Finset.range K, H k := by
    unfold locT
    rw [Nat.mul_div_cancel _ hb0, hlen]
  have hdec : ∑ k ∈ Finset.range K, F k - a*locT d b (K*b) e =
      ∑ k ∈ P, (F k - a*H k) + (∑ k ∈ G, (F k - XM σ d R n j (gk k) (z k)) +
        (∑ k ∈ G, (XM σ d R n j (gk k) (z k) - a*(w*hat (z k/w))) +
          ∑ k ∈ G, (a*(w*hat (z k/w)) - a*H k))) := by
    rw [hloc2, Finset.mul_sum, ← Finset.sum_sub_distrib, hsum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hfin : |∑ k ∈ Finset.range K, F k - a*locT d b (K*b) e| ≤ (c0+31)*w*(Λ/δ^2*l) +
      ((4*N^(5/2:ℝ)*η*((1960*A₀+t)*l) + c0*((1050*√ps*A₀+t)*l)) +
        ((t + 8610*ε*A₀)*l + 7000*δ*A₀*l)) := by
    rw [hdec]
    exact (abs_add_le _ _).trans (add_le_add sP ((abs_add_le _ _).trans (add_le_add sF
      ((abs_add_le _ _).trans (add_le_add sM sH)))))
  refine (abs_sub_le _ (∑ k ∈ Finset.range K, F k) _).trans
    ((add_le_add (hsp.trans (add_le_add_right sW _)) hfin).trans (le_of_eq ?_))
  unfold errF
  ring

end OracleCount.PriceLimit
