module

public import Tolerance.Local
import Mathlib.Tactic

/-! # Windows with the pattern lower the loss

Among the stopping windows with the pattern at most 2 |B| contain a knot, and in at most L T of them
the fitted curve moves by more than √λ, where L T is its energy. In all other windows three new
knots lower the loss (`pattern_gain`). -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk SharpCount Threshold

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T lo hi l r η s : ℝ} {m N : ℕ}
  {x : ℕ → ℝ}

/-- The path at the six points of the pattern. -/
theorem pattern_path {w : Batch} {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h)
    (hw : w ∈ patternSet n a h) (hs : s = √(n*h)) :
    8*s ≤ pathAt n (a+1*(h/8)) w - pathAt n a w ∧
    pathAt n (a+2*(h/8)) w - pathAt n a w ≤ -(8*s) ∧
    8*s ≤ pathAt n (a+3*(h/8)) w - pathAt n a w ∧
    pathAt n (a+4*(h/8)) w - pathAt n a w ≤ -(8*s) ∧
    8*s ≤ pathAt n (a+5*(h/8)) w - pathAt n a w ∧
    pathAt n (a+6*(h/8)) w - pathAt n a w ≤ -(8*s) := by
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have key (i : Fin 6) : |pathAt n (a+((i:ℕ)+1)*(h/8)) w - pathAt n (a+(i:ℕ)*(h/8)) w -
      step i*s| ≤ s := by
    have h1 := mem_iInter.mp hw i
    change |((countIn (eighth a h i) w : ℕ):ℝ) - n*h/8 - step i*√(n*h)| ≤ √(n*h) at h1
    have h2 := path_diff n w (a := a+(i:ℕ)*(h/8)) (b := a+((i:ℕ)+1)*(h/8)) (by positivity)
      (by nlinarith)
    unfold eighth at h1
    push_cast at h1
    rw [← hs] at h1
    rw [h2, show (n:ℝ)*(a+((i:ℕ)+1)*(h/8) - (a+(i:ℕ)*(h/8))) = n*h/8 by ring]
    exact h1
  have k0 := abs_le.mp (key 0)
  have k1 := abs_le.mp (key 1)
  have k2 := abs_le.mp (key 2)
  have k3 := abs_le.mp (key 3)
  have k4 := abs_le.mp (key 4)
  have k5 := abs_le.mp (key 5)
  norm_num [step] at k0 k1 k2 k3 k4 k5
  norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Few windows have a knot. -/
theorem knot_windows (hD : Dens f g) (sp : Spot f lo hi l r) (k : Threshold.Cuts f l r η N x)
    (hη : 0 < η) {M : ℕ} (A : Finset ℕ) (hA : ∀ j ∈ A, j + M ≤ N)
    (hd : ∀ i ∈ A, ∀ j ∈ A, i < j → i + M ≤ j) (E : Finset ℝ)
    (hE : ∀ j ∈ A, ∃ e ∈ E, e ∈ Ioo (x j) (x (j+M))) : A.card ≤ E.card := by
  choose! e h1 h2 using hE
  refine Finset.card_le_card_of_injOn e (fun j hj => h1 j hj) ?_
  have key {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i < j) : e i < e j := by
    have h3 := k.mono hD sp hη (hd i hi j hj hij) (by have := hA j hj; omega)
    linarith [(h2 i hi).2, (h2 j hj).1]
  intro i hi j hj hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (key hi hj h).ne
  · exact h
  · exact absurd hij (key hj hi h).ne'

/-- In few windows the fitted curve moves far. -/
theorem move_windows (hD : Dens f g) (hB : FreePartition B) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (sp : Spot f lo hi l r) (k : Threshold.Cuts f l r η N x) (hη : 0 < η) {M : ℕ} {E : ℝ}
    (hE : HasEnergyOn (timeCurve f X B T) (prim f l) (prim f r) E) (hs0 : 0 < s)
    (hs : s^2 = n*(M*η)) (A : Finset ℕ) (hA : ∀ j ∈ A, j + M ≤ N)
    (hd : ∀ i ∈ A, ∀ j ∈ A, i < j → i + M ≤ j)
    (hm : ∀ j ∈ A, ∃ i ≤ M, s < |fitAt f X B (x (j+i)) - fitAt f X B (x j)|) :
    (A.card:ℝ) ≤ E := by
  classical
  choose! i h1 h2 using hm
  have hi (j) (hj : j ∈ A) : 0 < i j := by
    rcases Nat.eq_zero_or_pos (i j) with h | h
    · have := h2 j hj
      rw [h, add_zero, sub_self, abs_zero] at this
      linarith
    · exact h
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have tm (j) (hj : j ≤ N) := k.time j hj
  have hdis : DisjointIntervals (prim f l) (prim f r) (fun j : A => prim f (x j))
      (fun j : A => prim f (x (j+i j))) := by
    have hle (j : A) : (j:ℕ) + i j ≤ N := (Nat.add_le_add_left (h1 j j.2) _).trans (hA j j.2)
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j j' hjj => ?_⟩
    · exact hD.mono (k.mem _ (by have := hle j; omega)).1
    · rw [tm _ (by have := hle j; omega), tm _ (hle j)]
      have : (0:ℝ) < i j := by exact_mod_cast hi j j.2
      push_cast; nlinarith
    · exact hD.mono (k.mem _ (hle j)).2
    · have hne : (j:ℕ) ≠ j' := fun h => hjj (Subtype.ext h)
      have key {a b : A} (hab : (a:ℕ) < b) : prim f (x (a+i a)) ≤ prim f (x b) := by
        have := hd a a.2 b b.2 hab
        have := h1 a a.2
        exact hD.mono (k.mono hD sp hη (by omega) (by have := hle b; omega))
      rcases lt_or_gt_of_ne hne with h | h
      · exact .inl (key h)
      · exact .inr (key h)
  have h3 := hE.bound hdis
  refine le_trans ?_ h3
  have h4 : ∀ j ∈ (Finset.univ : Finset A), (1:ℝ) ≤
      (timeCurve f X B T (prim f (x (j+i j))) - timeCurve f X B T (prim f (x j)))^2 /
        (prim f (x (j+i j)) - prim f (x j)) := by
    intro j _
    have hle : (j:ℕ) + i j ≤ N := (Nat.add_le_add_left (h1 j j.2) _).trans (hA j j.2)
    have m1 := k.mem (j+i j) hle
    have m0 := k.mem j (by omega)
    have f1 := fit_curve (X := X) hD hB hT hn (Icc_subset_Icc sp.left sp.right m1) (sp.fpos m1)
    have f0 := fit_curve (X := X) hD hB hT hn (Icc_subset_Icc sp.left sp.right m0) (sp.fpos m0)
    rw [one_le_div (sub_pos.mpr (hdis.lt j))]
    have h5 := h2 j j.2
    rw [← f1, ← f0, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h5
    have h6 := pow_le_pow_left₀ hs0.le h5.le 2
    rw [mul_pow, Real.sq_sqrt hn0.le, sq_abs, hs] at h6
    have h7 := le_of_mul_le_mul_left h6 hn0
    refine le_trans ?_ h7
    rw [tm _ hle, tm _ (by omega)]
    have : (i j:ℝ) ≤ M := by exact_mod_cast h1 j j.2
    push_cast; nlinarith
  have h5 := Finset.card_nsmul_le_sum _ _ _ h4
  simpa using h5

open scoped Classical in
/-- **The windows with the pattern lower the loss.** -/
theorem pattern_gain (hD : Dens f g) (hr : Reg f X) (hB : FreePartition B) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (sp : Spot f lo hi l r) (hhi : ∀ z, f z ≤ hi)
    (k : Threshold.Cuts f l r η N x) (hη : 0 < η) (hm : 0 < m) (hs : s = √(n*((8*m:ℕ)*η)))
    {c E K ℓ : ℝ} (hc : 0 < c) (hℓ : ℓ = m*η/hi) (hsm : n*(c*ℓ^2/4) ≤ s)
    {G : Finset (ℝ × ℝ)} {a : ℝ × ℝ → ℝ} {O : ℝ × ℝ → Set ℝ}
    (ha : ∀ p ∈ G, p.1 < p.2 ∧ c ≤ |a p|) (hO : ∀ p ∈ G, Calm g (a p) p.1 p.2 (O p))
    (hosc : ∀ j, j + 8*m ≤ N → ∀ y ∈ Icc (x j) (x (j+8*m)), ∀ z ∈ Icc (x j) (x (j+8*m)),
      f y ≤ 6/5*f z)
    (hE : HasEnergyOn (timeCurve f X B T) (prim f l) (prim f r) E)
    (hK : ∀ Q, FreePartition Q → K ≤ lossOf f X Q) {v : ℕ → ℝ}
    (hv : ∀ j < N, |fitAt f X B (x j) - v j| ≤ 3/2*s) :
    ((((winSet n (prim f l) η (3*s) (GoodCell G O x (8*m) N) (8*m) N v (times f X)).filter
      fun j => times f X ∈ patternSet n (meshPt (prim f l) η j) ((8*m:ℕ)*η)).card:ℝ) -
        2*B.card - E) * (c^2*ℓ^3/8) ≤ lossOf f X B - K := by
  classical
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hh : (0:ℝ) < (8*m:ℕ)*η := by push_cast; positivity
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr (by positivity)
  have hs2 : s^2 = n*((8*m:ℕ)*η) := by rw [hs, Real.sq_sqrt (by positivity)]
  have hhi0 := sp.hi_pos
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hl0 : 0 ≤ prim f l := by
    have := (hD.mono sp.left); rwa [prim_zero] at this
  obtain ⟨A, hAd⟩ : ∃ A, A = (winSet n (prim f l) η (3*s) (GoodCell G O x (8*m) N) (8*m) N v
    (times f X)).filter fun j => times f X ∈ patternSet n (meshPt (prim f l) η j)
      ((8*m:ℕ)*η) := ⟨_, rfl⟩
  have hA (j) (hj : j ∈ A) : GoodCell G O x (8*m) N j ∧
      |pathAt n (meshPt (prim f l) η j) (times f X) - v j| ≤ 3*s ∧
      times f X ∈ patternSet n (meshPt (prim f l) η j) ((8*m:ℕ)*η) := by
    rw [hAd] at hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
    obtain ⟨⟨h3, h4⟩, -⟩ := stops_mem h1
    exact ⟨h3, h4, h2⟩
  have hAN (j) (hj : j ∈ A) : j + 8*m ≤ N := (hA j hj).1.1
  have hAd' : ∀ i ∈ A, ∀ j ∈ A, i < j → i + 8*m ≤ j := by
    intro i hi j hj hij
    rw [hAd] at hi hj
    exact stops_sep (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij
  let Kn (j : ℕ) : Prop := ∃ e ∈ endsOf B, e ∈ Ioo (x j) (x (j+8*m))
  let Mo (j : ℕ) : Prop := ∃ i ≤ 8*m, s < |fitAt f X B (x (j+i)) - fitAt f X B (x j)|
  let F := A.filter fun j => ¬ Kn j ∧ ¬ Mo j
  have c1 : (A.filter Kn).card ≤ 2*B.card :=
    (knot_windows hD sp k hη _ (fun j hj => hAN j (Finset.mem_filter.mp hj).1)
      (fun i hi j hj => hAd' i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1) _
      fun j hj => (Finset.mem_filter.mp hj).2).trans (endsOf_card B)
  have c2 : ((A.filter Mo).card:ℝ) ≤ E :=
    move_windows hD hB hT hn sp k hη hE hs0 hs2 _ (fun j hj => hAN j (Finset.mem_filter.mp hj).1)
      (fun i hi j hj => hAd' i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
      fun j hj => (Finset.mem_filter.mp hj).2
  have c3 : A.card ≤ F.card + (A.filter Kn).card + (A.filter Mo).card := by
    have : A ⊆ F ∪ A.filter Kn ∪ A.filter Mo := by
      intro j hj
      simp only [F, Finset.mem_union, Finset.mem_filter]
      tauto
    refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
    exact Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hz (j) (hj : j ∈ F) : ∃ a₀, Zigzag g X B c ℓ a₀ fun i => x (j+(i+1)*m) := by
    obtain ⟨hjA, hkn, hmo⟩ := Finset.mem_filter.mp hj
    obtain ⟨g1, g2, g3⟩ := hA j hjA
    have hjN := hAN j hjA
    obtain ⟨a₀, a1, a2⟩ := good_near hD sp k hη a ha hO hm (hosc j hjN) g1
    have mono {i i' : ℕ} (hii : i ≤ i') (hi' : i' ≤ j+8*m) := k.mono hD sp hη hii (hi'.trans hjN)
    have hm0 : 0 ≤ meshPt (prim f l) η j := by unfold meshPt; positivity
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pattern_path hm0 hh g3 hs
    have hgap (i : ℕ) (hi : i ≤ 6) : |gap X B (x (j+i*m)) -
        (pathAt n (meshPt (prim f l) η j + i*((8*m:ℕ)*η/8)) (times f X) -
          pathAt n (meshPt (prim f l) η j) (times f X))| ≤ 11/2*s := by
      have hi8 : i*m ≤ 8*m := Nat.mul_le_mul_right m (by omega)
      have e1 := gap_path (X := X) (B := B) hD hr (sp.fpos (k.mem (j+i*m) (by omega)))
      have e2 : prim f (x (j+i*m)) = meshPt (prim f l) η j + i*((8*m:ℕ)*η/8) := by
        rw [k.time _ (by omega)]; unfold meshPt; push_cast; ring
      rw [e2] at e1
      have e3 : |fitAt f X B (x (j+i*m)) - fitAt f X B (x j)| ≤ s := by
        by_contra! h; exact hmo ⟨i*m, hi8, h⟩
      have e4 := abs_le.mp e3
      have e5 := abs_le.mp (hv j (by omega))
      have e6 := abs_le.mp g2
      rw [e1, abs_le]
      constructor <;> linarith
    have q1 := abs_le.mp (hgap 1 (by norm_num))
    have q2 := abs_le.mp (hgap 2 (by norm_num))
    have q3 := abs_le.mp (hgap 3 (by norm_num))
    have q4 := abs_le.mp (hgap 4 (by norm_num))
    have q5 := abs_le.mp (hgap 5 (by norm_num))
    have q6 := abs_le.mp (hgap 6 (by norm_num))
    push_cast at q1 q2 q3 q4 q5 q6
    push_cast at p1 p2 p3 p4 p5 p6
    refine ⟨a₀, ⟨?_, ?_, fun i hi => ?_, fun e he h => hkn ⟨e, he, ?_⟩, fun i hi => ?_,
      fun i hi => ?_, a1, ?_⟩⟩
    · exact sp.left.trans (k.mem _ (by omega)).1
    · exact (k.mem _ (by omega)).2.trans sp.right
    · have hi1 : (i+1)*m ≤ 8*m := Nat.mul_le_mul_right m (by omega)
      have hi2 : (i+1+1)*m ≤ 8*m := Nat.mul_le_mul_right m (by omega)
      have h1 := time_le hD hhi (mono (show j+(i+1)*m ≤ j+(i+1+1)*m by nlinarith) (by omega))
      rw [k.time _ (by omega), k.time _ (by omega)] at h1
      have h2 : ℓ ≤ x (j+(i+1+1)*m) - x (j+(i+1)*m) := by
        rw [hℓ, div_le_iff₀' hhi0]
        push_cast at h1; linarith
      linarith
    · have h1 := mono (show j ≤ j+(0+1)*m by omega) (by omega)
      have h2 := mono (show j+(5+1)*m ≤ j+8*m by omega) le_rfl
      exact ⟨h1.trans_lt h.1, h.2.trans_le h2⟩
    · interval_cases i <;> norm_num <;> [rw [show m = 1*m by ring]; skip; skip] <;> linarith
    · interval_cases i <;> norm_num <;> linarith
    · intro p hp q hq
      norm_num at hp hq
      exact a2 p hp q hq
  choose! a₀ ha₀ using hz
  have hfin := gain_windows hD hB (fun i => (hr.mem i).1.le) (by exact_mod_cast hn0) hc hℓ0 hK F a₀
    (fun j i => x (j+(i+1)*m)) ha₀ fun i hi j hj hij => by
      have hi' := (Finset.mem_filter.mp hi).1
      have hj' := (Finset.mem_filter.mp hj).1
      have key {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (h : i < j) :
          x (i+(5+1)*m) ≤ x (j+(0+1)*m) := by
        have h1 := hAd' i hi j hj h
        have h2 := hAN j hj
        exact k.mono hD sp hη (by omega) (by omega)
      rcases lt_or_gt_of_ne hij with h | h
      · exact .inl (key hi' hj' h)
      · exact .inr (key hj' hi' h)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hfin
  rw [← hAd]
  have c4 : (A.card:ℝ) ≤ F.card + (A.filter Kn).card + (A.filter Mo).card := by exact_mod_cast c3
  have c5 : ((A.filter Kn).card:ℝ) ≤ 2*B.card := by exact_mod_cast c1
  linarith

end OracleCount.Tolerance
