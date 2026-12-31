import Greedy.GrownRough

/-!
# The loss of the stopped tree, for one sample

`stop_loss`: stop the tree at width ρ, and at bins with a spike at an end. The loss is at most of order
ρ^2, plus the weights of the rough cells, plus the noise. `Scales` lists what the sizes must satisfy.
-/

open MeasureTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised GrownNoise

variable {X : List ℝ} {l c r d z : Cut X} {f : ℝ → ℝ} {s : Cut X → Cut X → ℝ} {b B K : ℝ}
  {T P : Tree X} {τ : ℕ → ℝ} {n u : ℕ}

/-- The sizes in the stopping argument. The tree stops at width ρ. Spikes in bins longer than H₁ are
rare without a peak. Bins longer than H are too few to matter. -/
structure Scales (n u J J' m : ℕ) (b B a β Λ w ρ H₁ H θ V₀ : ℝ) (V : ℕ → ℝ) : Prop where
  n0 : 0 < n
  u0 : 0 < u
  w0 : 0 < w
  H₁0 : 0 < H₁
  H0 : 0 < H
  uw : (u:ℝ) ≤ n*w
  u3 : 3 ≤ √(u:ℝ)
  wρ : 2*w ≤ β*ρ
  peak : 4*((2:ℝ)^J*u)+u ≤ n*b*(β*ρ/2)
  far : n*B*H₁+u+1 ≤ 2^J'*u
  θb : Λ*H ≤ θ*b
  θu : θ*√u ≤ 1
  Hb : Λ*H < b
  V₀1 : 1 ≤ V₀
  V₀a : (B+6)^2*V₀^2 ≤ a*ρ^3*n
  V1 : ∀ i, 1 ≤ V i
  Va : ∀ i, (B+6)^2*V i^2 ≤ a*(2^i*H₁)^3*n
  top : 1 < 2^m*H₁

open Classical in
/-- The weight of a cell. -/
def weight (n u J J' m : ℕ) (H₁ x θ V₀ : ℝ) (V : ℕ → ℝ) (τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (if RoughPeak n u J J' x θ V₀ τ (k*u) then H₁^3 else 0) +
    ∑ i ∈ Finset.range m, if Rough n u (V i) (2^(J'+(i+1))*u) τ (k*u) then (2^(i+1)*H₁)^3 else 0

variable {J J' m : ℕ} {a β Λ w ρ H₁ H θ V₀ x : ℝ} {V : ℕ → ℝ}

theorem weight_nonneg (hH : 0 ≤ H₁) (k : ℕ) : 0 ≤ weight n u J J' m H₁ x θ V₀ V τ k := by
  classical
  unfold weight
  refine add_nonneg ?_ (Finset.sum_nonneg fun i _ => ?_) <;> split_ifs <;> positivity

/-- A bin with a spike at one of its ends z. -/
theorem bad_end (h : Shape f b B K) (hR : Reads f X τ) (hn : X.length = n)
    (z' : Scales n u J J' m b B a β Λ w ρ H₁ H θ V₀ V) (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) (hρ : 0 < ρ)
    {q : ℝ} (hq : (2:ℝ)^J'*u+u ≤ n*b*q) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1) (hL : ρ < r.x-l.x)
    (hz : z.x = l.x ∨ z.x = r.x) (d1 : l.x ≤ d.x) (d2 : d.x ≤ r.x)
    (hs : NearSpike f a w (r.x-l.x) z d) :
    (r.x-l.x)^3 ≤ weight n u J J' m H₁ x θ V₀ V τ (idx n u f z) +
      H₁^2*(min r.x (q+H₁) - min l.x (q+H₁)) ∨
    (r.x-l.x)^3 ≤ H₁^3 ∧ ¬ Peaky f (Λ*H) (β*ρ/2) z := by
  classical
  have hn0 := z'.n0
  have hu := z'.u0
  have hH := z'.H₁0
  have hB := h.one_le
  have hbp := h.pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  set L := r.x-l.x with hLdef
  have hL0 : 0 < L := hρ.trans hL
  have hzm : z.x ∈ Icc (0:ℝ) 1 := by rcases hz with e | e <;> rw [e] <;> constructor <;> linarith
  have hdz : |d.x-z.x| ≤ L := by
    rcases hz with e | e <;> rw [e, abs_le] <;> constructor <;> linarith
  have hmin : 0 ≤ min r.x (q+H₁) - min l.x (q+H₁) :=
    sub_nonneg.mpr (min_le_min_right _ (by linarith))
  have spike {V' : ℝ} {t : ℕ} (hV : 1 ≤ V') (ht : n*B*L+u+1 ≤ t)
      (hVa : (B+6)^2*V'^2 ≤ a*L^3*n) : Rough n u V' t τ (idx n u f z*u) := by
    refine spike_rough h hR hn hn0 hu z'.uw hV hzm ⟨by linarith, by linarith⟩ (le_trans ?_ ht) hVa hs
    rw [mul_assoc]; gcongr
  rcases le_or_gt L H₁ with h5 | h5
  · by_cases hp : Peaky f (Λ*H) (β*ρ/2) z
    swap
    · exact .inr ⟨by gcongr, hp⟩
    left
    rcases lt_or_ge z.x q with h6 | h6
    · have e1 : l.x ≤ q := by rcases hz with e | e <;> linarith
      have e2 : r.x ≤ q+H₁ := by rcases hz with e | e <;> linarith
      rw [min_eq_left e2, min_eq_left (by linarith), ← hLdef]
      have : L^3 ≤ H₁^2*L := by
        calc L^3 = L^2*L := by ring
          _ ≤ _ := by gcongr
      linarith [weight_nonneg (n := n) (u := u) (J := J) (J' := J') (m := m) (x := x) (θ := θ)
        (V₀ := V₀) (V := V) (τ := τ) hH.le (idx n u f z)]
    have hRP : RoughPeak n u J J' x θ V₀ τ (idx n u f z*u) := by
      have k1 := idx_low (n := n) h hu hzm
      have k2 := idx_high (n := n) (f := f) (z := z) hu
      obtain ⟨F1, F2, -, -⟩ := h.prim_mem hzm
      have a1 : n*b*q ≤ n*prim f z.x := by
        rw [mul_assoc]; gcongr; exact (mul_le_mul_of_nonneg_left h6 hbp.le).trans F1
      have a2 : n*b*(β*ρ/2) ≤ n - n*prim f z.x := by
        have : b*(β*ρ/2) ≤ b*(1-z.x) := by gcongr; linarith [hp.2.1]
        have := mul_le_mul_of_nonneg_left (this.trans F2) hn'.le
        linarith
      have a3 := z'.peak
      have c1 : 2^J'*u ≤ idx n u f z*u := by
        have : ((2^J'*u : ℕ):ℝ) ≤ ((idx n u f z*u : ℕ):ℝ) := by push_cast at k2 ⊢; linarith
        exact_mod_cast this
      have c2 : idx n u f z*u + 4*(2^J*u) ≤ n := by
        have : ((idx n u f z*u + 4*(2^J*u) : ℕ):ℝ) ≤ n := by push_cast at k1 ⊢; linarith
        exact_mod_cast this
      refine ⟨c1, c2, ?_⟩
      by_cases ho : ∃ i ≤ u, (x+1)*√u < |τ (idx n u f z*u+i) - τ (idx n u f z*u)|
      · exact .inl ho
      push Not at ho
      refine .inr ⟨?_, spike z'.V₀1 ?_ ?_⟩
      · exact peaky_top h hR hn hn0 hu hzm hp z'.θb (mul_nonneg hΛ z'.H0.le) z'.θu z'.u3
          (by push_cast; exact z'.peak) ho
      · push_cast
        refine le_trans ?_ z'.far
        gcongr
      · refine z'.V₀a.trans ?_; gcongr
    have e1 : H₁^3 ≤ weight n u J J' m H₁ x θ V₀ V τ (idx n u f z) := by
      unfold weight
      rw [ite_eq_left hRP]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_)
      split_ifs <;> positivity
    have e2 : L^3 ≤ H₁^3 := by gcongr
    have e3 : 0 ≤ H₁^2*(min r.x (q+H₁) - min l.x (q+H₁)) := by positivity
    linarith
  · left
    obtain ⟨i, i1, i2⟩ : ∃ i : ℕ, (2:ℝ)^i*H₁ ≤ L ∧ L < 2^(i+1)*H₁ := by
      obtain ⟨i, i1, i2⟩ := exists_nat_pow_near (show 1 ≤ L/H₁ by rw [one_le_div hH]; exact h5.le)
        one_lt_two
      exact ⟨i, by rwa [← le_div_iff₀ hH], by rwa [← div_lt_iff₀ hH]⟩
    have him : i < m := by
      by_contra hneg
      have a1 : (2:ℝ)^m ≤ 2^i := pow_le_pow_right₀ one_le_two (not_lt.mp hneg)
      have a2 : (2:ℝ)^m*H₁ ≤ 2^i*H₁ := by gcongr
      have a3 := z'.top
      linarith
    have hRo : Rough n u (V i) (2^(J'+(i+1))*u) τ (idx n u f z*u) := by
      refine spike (z'.V1 i) ?_ ((z'.Va i).trans (by gcongr))
      push_cast
      have p1 : (1:ℝ) ≤ 2^(i+1) := one_le_pow₀ one_le_two
      calc n*B*L+u+1 ≤ n*B*(2^(i+1)*H₁)+2^(i+1)*u+2^(i+1)*1 := by
            gcongr
            · exact le_mul_of_one_le_left hu'.le p1
            · linarith
        _ = 2^(i+1)*(n*B*H₁+u+1) := by ring
        _ ≤ 2^(i+1)*(2^J'*u) := by gcongr; exact z'.far
        _ = _ := by rw [pow_add]; ring
    have e1 : (2^(i+1)*H₁)^3 ≤ weight n u J J' m H₁ x θ V₀ V τ (idx n u f z) := by
      unfold weight
      refine le_add_of_nonneg_of_le (by split_ifs <;> positivity) ?_
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i =>
        if Rough n u (V i) (2^(J'+(i+1))*u) τ (idx n u f z*u) then (2^(i+1)*H₁)^3 else 0)
        (fun j _ => ?_) (Finset.mem_range.mpr him))
      · simp only [ite_eq_left hRo]
      · split_ifs <;> positivity
    have e2 : L^3 ≤ (2^(i+1)*H₁)^3 := by gcongr
    have e3 : 0 ≤ H₁^2*(min r.x (q+H₁) - min l.x (q+H₁)) := by positivity
    linarith

/-- **The loss of the stopped tree.** -/
theorem stop_loss (h : Shape f b B K) {κ : ℝ} (hs : SlopeOn f 0 1 κ) :
    ∃ a β Λ : ℝ, 0 < a ∧ 0 < β ∧ β ≤ 1/2 ∧ 0 < Λ ∧ ∀ {X : List ℝ} {s : Cut X → Cut X → ℝ}
      {l r : Cut X} {T : Tree X} {τ : ℕ → ℝ} {n u J J' m : ℕ} {w ρ H₁ H θ V₀ x q : ℝ} {V : ℕ → ℝ},
      (s = lsScore ∨ s = logScore) → X.length = n → Reads f X τ → Root l r →
      Scales n u J J' m b B a β Λ w ρ H₁ H θ V₀ V → 0 < ρ → ρ ≤ 1 →
      (2:ℝ)^J'*u+u ≤ n*b*q → 0 ≤ q → Grown (realRule w) (scoreGain s) l T r →
        ∃ P, Prunes P T ∧ Leaves (fun l r => β*ρ ≤ r.x-l.x) l P r ∧ treeLoss f l P r ≤
          2*K^2*(ρ^2 + 2*(∑ k ∈ Finset.range (n/u+1), weight n u J J' m H₁ x θ V₀ V τ k) +
            H₁^2*(q+H₁) + H₁^3*(2+2/(β*H))) +
          2*P.sum (fun l r => err f l r^2/(r.x-l.x)) l r := by
  classical
  obtain ⟨a, β, Λ, ha, hβ, hβ1, hΛ, hnode⟩ := node_good h hs
  refine ⟨a, β, Λ, ha, hβ, hβ1, hΛ, fun {X s l r T τ n u J J' m w ρ H₁ H θ V₀ x q V} hsc hn hR hroot z
    hρ hρ1 hq hq0 hT => ?_⟩
  have hn0 := z.n0
  have hu := z.u0
  have hH1 := z.H₁0
  have hH := z.H0
  have hw := z.w0
  have hbp := h.pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hX : X ≠ [] := by rintro rfl; simp at hn; omega
  have hwρ : 2*w ≤ ρ := z.wρ.trans (by nlinarith)
  set W := weight n u J J' m H₁ x θ V₀ V τ with hW
  have hW0 (k : ℕ) : 0 ≤ W k := weight_nonneg hH1.le k
  let g : Cut X → ℝ := fun c => H₁^2*min c.x (q+H₁)
  let o : Cut X → ℝ := fun c => if Peaky f (Λ*H) (β*ρ/2) c then 0 else 1
  have ho (c : Cut X) : 0 ≤ o c ∧ o c ≤ 1 := by simp only [o]; split_ifs <;> norm_num
  have hlr : l.x ≤ r.x := by rw [hroot.left, hroot.right]; exact zero_le_one
  obtain ⟨P, hP, hPl, hPs⟩ := stop_tree (A := realRule w) (gain := scoreGain s) (β := β) (ρ := ρ)
    (H := H) (u := H₁^3) hβ hH (by positivity) (fun _ _ _ h => h.1) (Smooth f a w) o
    (fun c => W (idx n u f c)) g (fun c => (ho c).1) (fun c => (ho c).2) (fun c => hW0 _)
    (fun c d hcd => mul_le_mul_of_nonneg_left (min_le_min_right _ hcd) (sq_nonneg _))
    (fun l c r h0 h1 hL hsm hb => by
      obtain ⟨b1, b2, b3⟩ := hnode hX hsc hw h0 h1 (hwρ.trans hL.le) hb hsm
      refine ⟨b1, b2, fun hLH => ?_⟩
      have hL0 : 0 < r.x-l.x := hρ.trans hL
      have e1 : Λ*(r.x-l.x) ≤ Λ*H := by gcongr
      obtain ⟨p1, p2, σ, hσ, p3⟩ := b3 (e1.trans_lt z.Hb) (β*ρ/2) (by
        have : β*ρ ≤ β*(r.x-l.x) := by gcongr
        linarith [z.wρ])
      have : Peaky f (Λ*H) (β*ρ/2) c := ⟨p1, p2, σ, hσ, fun d hd => (p3 d hd).trans (by gcongr)⟩
      simp only [o, ite_eq_left this])
    (fun l r h0 h1 hL => ⟨cutAt X ((l.x+r.x)/2), ⟨by change _ < (l.x+r.x)/2; linarith,
      by change (l.x+r.x)/2 < _; linarith⟩, by change _ ≤ (l.x+r.x)/2-_; linarith,
      by change _ ≤ _-(l.x+r.x)/2; linarith⟩)
    (fun l r h0 h1 hL hns => by
      have hns : ∃ e d : Cut X, (e.x = l.x ∨ e.x = r.x) ∧ (e = l ∨ e = r) ∧ l.x ≤ d.x ∧ d.x ≤ r.x ∧
          NearSpike f a w (r.x-l.x) e d := by
        simp only [Smooth, not_forall] at hns
        obtain ⟨d, d1, d2, h3⟩ := hns
        rw [not_and_or, not_not, not_not] at h3
        rcases h3 with h3 | h3
        · exact ⟨l, d, .inl rfl, .inl rfl, d1, d2, h3⟩
        · exact ⟨r, d, .inr rfl, .inr rfl, d1, d2, h3⟩
      obtain ⟨e, d, he, he2, d1, d2, h3⟩ := hns
      have h4 := bad_end (x := x) h hR hn z ha.le hΛ.le hρ hq h0 h1 hL he d1 d2 h3
      rw [← hW] at h4
      have g1 : g r - g l = H₁^2*(min r.x (q+H₁) - min l.x (q+H₁)) := by simp only [g]; ring
      have g2 : 0 ≤ g r - g l := by
        rw [g1]
        exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (min_le_min_right _ (by linarith)))
      have o1 := mul_nonneg (pow_nonneg hH1.le 3) (ho l).1
      have o2 := mul_nonneg (pow_nonneg hH1.le 3) (ho r).1
      have w1 := hW0 (idx n u f l)
      have w2 := hW0 (idx n u f r)
      rw [mul_add]
      rcases h4 with h4 | ⟨h4, h5⟩
      · rw [← g1] at h4
        rcases he2 with rfl | rfl <;> linarith
      · have o3 : o e = 1 := by simp only [o, ite_eq_right h5]
        rcases he2 with rfl | rfl <;> rw [o3] <;> linarith)
    hT hroot.left.ge hroot.right.le hlr (by rw [hroot.left, hroot.right]; nlinarith)
  refine ⟨P, hP, hPl, ?_⟩
  have hlr' : l.x < r.x := by rw [hroot.left, hroot.right]; exact zero_lt_one
  have hβρ : 0 < β*ρ := by positivity
  rw [treeLoss_eq (hT.legal.prune hP) (fun _ _ _ h => h.1) hlr' (h.cont.intervalIntegrable _ _)
    ((h.cont.pow 2).intervalIntegrable _ _)]
  have hrange : Leaves (fun l r => 0 ≤ l.x ∧ r.x ≤ 1) l P r :=
    (hT.legal.prune hP).leaves (S := fun l r => 0 ≤ l.x ∧ r.x ≤ 1)
      (fun l c r hc h => by
        have := hc.1.1; have := hc.1.2
        exact ⟨⟨h.1, by linarith [h.2]⟩, by linarith [h.1], h.2⟩) ⟨hroot.left.ge, hroot.right.le⟩
  have a1 : P.sum (fun l r => loss f l [] r) l r ≤
      P.sum (fun l r => 2*K^2*(r.x-l.x)^3 + 2*(err f l r^2/(r.x-l.x))) l r :=
    sum_le ((hPl.and hrange).mono fun l r ⟨h1, h2, h3⟩ => leaf_loss h h2 h3 (by linarith))
  rw [sum_add, sum_mul, sum_mul] at a1
  refine a1.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hPs.trans ?_)
    (by positivity)) _)
  rw [sum_add, sum_mul, sum_tele (fun c => c.x), hroot.left, hroot.right]
  have a2 := sum_cells (n := n) h hu W hW0 (ρ := β*ρ) (by
    have a3 := z.peak
    have a4 : (0:ℝ) ≤ 4*((2:ℝ)^J*u) := by positivity
    have a5 : 0 ≤ n*(b*(β*ρ)) := by positivity
    have a6 : n*b*(β*ρ/2) = n*(b*(β*ρ))/2 := by ring
    linarith) hβρ hroot.left.ge hroot.right.le hPl
  have g1 : g r - g l ≤ H₁^2*(q+H₁) := by
    simp only [g]
    rw [hroot.left, min_eq_left (add_nonneg hq0 hH1.le), mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
  have o1 : H₁^3*(o l + o r) + H₁^3*max 0 (2/(β*H)*(1-0)-2) ≤ H₁^3*(2+2/(β*H)) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : max 0 (2/(β*H)*(1-0)-2) ≤ 2/(β*H) :=
      max_le (by positivity) (by rw [sub_zero, mul_one]; linarith)
    linarith [(ho l).2, (ho r).2]
  linarith

end GrownTree
