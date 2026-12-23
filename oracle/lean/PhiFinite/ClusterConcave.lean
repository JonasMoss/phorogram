module

public import PhiFinite.ClusterCount
public import PhiFinite.ClusterShift
public import PhiFinite.LongBin

/-! # The least cost as a function of the height

Stage 4 of `oracle/notes/phi-law-finite.md`, (7.1). `genCost` is `finCost` with any flags φ, and
`cutFlag` is the flag χ outside [A+1, C] and 0 inside.

* `opt_concave`: a least cost whose bins are semiconcave in θ is semiconcave.
* `cut_concave`: this for the path `lift θ g` and the cut flags, if [A+1, C] contains all points
  whose flag depends on θ.
* `gen_len`: no optimal bin at a point near which the event of `long_bin` fails is long.
* `fin_le_cut`: the cut flags change the least cost by at most K √δ. -/

open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {b φ : ℕ → ℝ} {g : ℕ → ℝ} {i j k m A w B C : ℕ}

/-- The cost with any flags. -/
def genCost (δ e : ℝ) (b φ : ℕ → ℝ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  baseCost (δ * √δ) g i j + e / ((j:ℝ) - i) +
    √e * (δ * √δ) * ((j:ℝ) - i) * (φ i + φ j) + b j

theorem finCost_gen (δ e : ℝ) (b g : ℕ → ℝ) : finCost δ e b g = genCost δ e b (flagF g) g := rfl

/-- The flags, without the points in [A+1, C]. -/
def cutFlag (A C : ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ := if A < k ∧ k ≤ C then 0 else flagF g k

theorem cutFlag_nonneg (A C : ℕ) (g : ℕ → ℝ) (k : ℕ) : 0 ≤ cutFlag A C g k := by
  unfold cutFlag; split_ifs
  · exact le_rfl
  · exact flagF_nonneg _ _

theorem cutFlag_le (A C : ℕ) (g : ℕ → ℝ) (k : ℕ) : cutFlag A C g k ≤ flagF g k := by
  unfold cutFlag; split_ifs
  · exact flagF_nonneg _ _
  · exact le_rfl

/-! ### Concavity -/

theorem quad_concave {a : ℝ} (ha : a ≤ 0) (β γ : ℝ) :
    ConcaveOn ℝ univ fun θ : ℝ => a*θ^2 + β*θ + γ := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have ht' : t = 1 - s := by linarith
  subst ht'
  simp only [smul_eq_mul]
  have h : 0 ≤ -a * (s*(1-s)*(x-y)^2) := by
    have := sq_nonneg (x-y)
    have : 0 ≤ -a := by linarith
    positivity
  nlinarith

theorem concave_inf {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, ConcaveOn ℝ univ (f i)) : ConcaveOn ℝ univ fun θ => s.inf' hs fun i => f i θ := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
  refine Finset.le_inf' _ _ fun i hi => le_trans ?_ ((h i hi).2 hx hy ha hb hab)
  simp only [smul_eq_mul]
  gcongr <;> exact Finset.inf'_le _ hi

theorem opt_concave {c : ℝ → ℕ → ℕ → ℝ} {Q : ℕ → ℝ} (h0 : Q 0 = 0)
    (hc : ∀ i j, i < j → ConcaveOn ℝ univ fun θ => c θ i j - (Q j - Q i)*θ^2) (m : ℕ) :
    ConcaveOn ℝ univ fun θ => opt (c θ) m - Q m * θ^2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp only [opt_zero, h0, zero_mul, sub_zero]; exact concaveOn_const _ convex_univ
    · have h1 := concave_inf (Finset.univ : Finset (Fin (m+1))) ⟨0, Finset.mem_univ _⟩
        (f := fun i θ => (opt (c θ) i - Q i * θ^2) + (c θ i (m+1) - (Q (m+1) - Q i)*θ^2))
        fun i _ => (ih i i.isLt).add (hc i (m+1) i.isLt)
      have e : (fun θ => opt (c θ) (m+1) - Q (m+1) * θ^2) = fun θ => Finset.univ.inf'
          ⟨(0 : Fin (m+1)), Finset.mem_univ _⟩ fun i : Fin (m+1) =>
            (opt (c θ) i - Q i * θ^2) + (c θ i (m+1) - (Q (m+1) - Q i)*θ^2) := by
        funext θ
        refine le_antisymm (Finset.le_inf' _ _ fun i _ => ?_) ?_
        · have := opt_le (c θ) (i := i) (j := m+1) i.isLt
          linarith
        · obtain ⟨i, hi, he⟩ := opt_eq (c θ) (Nat.succ_pos m)
          refine (Finset.inf'_le _ (Finset.mem_univ (⟨i, hi⟩ : Fin (m+1)))).trans ?_
          simp only [Nat.succ_eq_add_one] at he
          simp only [he]; linarith
      rw [e]; exact h1

/-- Energy of ψ up to m. -/
def ener (δ : ℝ) (A w B m : ℕ) : ℝ :=
  ∑ l ∈ Finset.range m, (hat δ A w B (l+1) - hat δ A w B l)^2

theorem ener_bin (δ : ℝ) (A w B : ℕ) (h : i < j) :
    (hat δ A w B j - hat δ A w B i)^2 / ((j:ℝ) - i) ≤ ener δ A w B j - ener δ A w B i := by
  have h1 : hat δ A w B j - hat δ A w B i =
      ∑ l ∈ Finset.Ico i j, (hat δ A w B (l+1) - hat δ A w B l) := (Finset.sum_Ico_sub _ h.le).symm
  have h2 : ener δ A w B j - ener δ A w B i =
      ∑ l ∈ Finset.Ico i j, (hat δ A w B (l+1) - hat δ A w B l)^2 :=
    (Finset.sum_Ico_eq_sub _ h.le).symm
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.Ico i j)
    (f := fun l => hat δ A w B (l+1) - hat δ A w B l)
  rw [Nat.card_Ico, Nat.cast_sub h.le] at h3
  rw [div_le_iff₀ (len_pos h), h1, h2]
  linarith

/-- The flags outside [A+1, C] do not depend on θ. -/
theorem cutFlag_lift (hC : B + w + 1 ≤ C) (hAB : A + w ≤ B) (θ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    cutFlag A C (lift δ A w B θ g) k = cutFlag A C g k := by
  unfold cutFlag
  split_ifs with h
  · rfl
  · have h1 : k ≤ A ∨ C < k := by omega
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [flagF]
    · apply flagF_congr <;> apply lift_off <;> rw [Finset.mem_Ico] <;> omega

theorem cut_concave (hδ : 0 < δ) (hw : 0 < w) (hAB : A + w ≤ B) (hC : B + w + 1 ≤ C) (e : ℝ)
    (b g : ℕ → ℝ) (m : ℕ) : ConcaveOn ℝ univ fun θ =>
      opt (genCost δ e b (cutFlag A C (lift δ A w B θ g)) (lift δ A w B θ g)) m -
        2/(δ*w) * θ^2 := by
  have h1 := opt_concave (Q := ener δ A w B)
    (c := fun θ => genCost δ e b (cutFlag A C (lift δ A w B θ g)) (lift δ A w B θ g))
    (by simp [ener]) (fun i j hij => ?_) m
  · have h2 := h1.add (quad_concave (a := ener δ A w B m - 2/(δ*w))
      (sub_nonpos.2 (hat_energy hδ hw hAB m)) 0 0)
    convert h2 using 2
    simp only [Pi.add_apply]; ring
  · set D := hat δ A w B j - hat δ A w B i with hD
    set x := psum g j - psum g i with hx
    have hL := len_pos hij
    have h3 := quad_concave (a := D^2/((j:ℝ)-i) - (ener δ A w B j - ener δ A w B i))
      (sub_nonpos.2 (ener_bin δ A w B hij)) (2*x*D/((j:ℝ)-i))
      ((δ*√δ)^2 * ((j:ℝ) - i)^3 / 12 + x^2/((j:ℝ)-i) + e / ((j:ℝ) - i) +
        √e * (δ * √δ) * ((j:ℝ) - i) * (cutFlag A C g i + cutFlag A C g j) + b j)
    convert h3 using 2 with θ
    have h4 : psum (lift δ A w B θ g) j - psum (lift δ A w B θ g) i = x + θ*D := by
      rw [psum_lift, psum_lift]; simp only [hx, hD]; ring
    unfold genCost baseCost
    rw [h4, cutFlag_lift hC hAB, cutFlag_lift hC hAB]
    ring

/-! ### Long bins -/

/-- An optimal bin is short, if no insertion of an even point saves more than 1 + L. -/
theorem gen_len {Λ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/16) (he : 0 < e) (he1 : e ≤ 1) (hb : Site b)
    (h0 : ∀ k, 0 ≤ φ k) (h1 : ∀ k, φ k ≤ 1) (hΛ : 2 ≤ Λ) (hj : 0 < j)
    (hi : i = prev (genCost δ e b φ g) j)
    (hq : Λ ≤ δ * ((j:ℝ) - i) → ∃ q, Even q ∧ i < q ∧ q < j ∧
      1 + δ * ((j:ℝ) - i) < saving δ (fun k => √δ * psum g k) i q j) :
    δ * ((j:ℝ) - i) < Λ := by
  by_contra hcon
  have hL := not_lt.1 hcon
  obtain ⟨q, hqe, h2, h3, h4⟩ := hq hL
  have h5 := opt_prev (genCost δ e b φ g) hj
  have h6 := opt_le (genCost δ e b φ g) h2
  have h7 := opt_le (genCost δ e b φ g) h3
  rw [← hi] at h5
  have ha := len_pos h2
  have hb' := len_pos h3
  have ha1 := one_le_len h2
  have hb1 := one_le_len h3
  have hL0 := len_pos (h2.trans h3)
  have hs : √δ^2 = δ := Real.sq_sqrt hδ.le
  have hs0 : 0 < √δ := Real.sqrt_pos.2 hδ
  -- the saving in cells
  have h8 {x y : ℕ} (hxy : x < y) : (δ * ((y:ℝ) - x))^3 / 12 +
      (√δ * psum g y - √δ * psum g x)^2 / (δ * ((y:ℝ) - x)) = baseCost (δ*√δ) g x y := by
    have := len_pos hxy
    have h9 : (√δ * psum g y - √δ * psum g x)^2 = δ * (psum g y - psum g x)^2 := by
      rw [← mul_sub, mul_pow, hs]
    have h10 : (δ*√δ)^2 = δ^3 := by rw [mul_pow, hs]; ring
    rw [baseCost, h9, h10, mul_div_mul_left _ _ hδ.ne', mul_pow]
  have h9 : saving δ (fun k => √δ * psum g k) i q j =
      baseCost (δ*√δ) g i j - baseCost (δ*√δ) g i q - baseCost (δ*√δ) g q j := by
    simp only [saving]; rw [h8 (h2.trans h3), h8 h2, h8 h3]
  rw [h9] at h4
  have hbq := hb.2 q hqe
  unfold genCost at h5 h6 h7
  -- penalty and tax
  have p1 : e/((q:ℝ)-i) ≤ 1 := by rw [div_le_one ha]; linarith
  have p2 : e/((j:ℝ)-q) ≤ 1 := by rw [div_le_one hb']; linarith
  have p3 : 0 < e/((j:ℝ)-i) := by positivity
  set t := √e * (δ*√δ) with ht
  have he2 : √e ≤ 1 := Real.sqrt_le_one.2 he1
  have hd2 : √δ ≤ 1/4 := by
    rw [show (1/4:ℝ) = √(1/16) by rw [show (1/16:ℝ) = (1/4)^2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hδ1
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ δ/4 := by
    calc t ≤ 1 * (δ*(1/4)) := by rw [ht]; gcongr
      _ = _ := by ring
  have e1 : t * ((q:ℝ)-i) * (φ i + φ q) + t * ((j:ℝ)-q) * (φ q + φ j) -
      t * ((j:ℝ)-i) * (φ i + φ j) =
      t * (((j:ℝ)-i) * φ q - ((j:ℝ)-q) * φ i - ((q:ℝ)-i) * φ j) := by ring
  have e2 : t * (((j:ℝ)-i) * φ q - ((j:ℝ)-q) * φ i - ((q:ℝ)-i) * φ j) ≤ δ/4 * ((j:ℝ)-i) := by
    have a1 : ((j:ℝ)-i) * φ q ≤ ((j:ℝ)-i) * 1 := by gcongr; exact h1 q
    have a2 := mul_nonneg hb'.le (h0 i)
    have a3 := mul_nonneg ha.le (h0 j)
    calc _ ≤ t * ((j:ℝ)-i) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      _ ≤ _ := by gcongr
  linarith

/-- The cut flags change the least cost by little. -/
theorem fin_le_cut {R : ℝ} (hδ : 0 < δ) (he1 : e ≤ 1) (hR : 0 ≤ R) (hAC : A ≤ C)
    (hl : ∀ j, 0 < j → j ≤ m → ∀ i, i = prev (genCost δ e b (cutFlag A C g) g) j →
      (A < i ∧ i ≤ C ∨ A < j ∧ j ≤ C) → (j:ℝ) - i ≤ R) :
    opt (finCost δ e b g) m ≤ opt (genCost δ e b (cutFlag A C g) g) m +
      2 * (δ*√δ) * (((C:ℝ) - A) + 2*R) := by
  set c := genCost δ e b (cutFlag A C g) g with hc
  set clip : ℕ → ℝ := fun k => max ((A:ℝ) - R) (min k ((C:ℝ) + R)) with hclip
  have hAC' : (A:ℝ) ≤ C := Nat.cast_le.2 hAC
  have hη : 0 ≤ δ*√δ := by positivity
  have he2 : √e ≤ 1 := Real.sqrt_le_one.2 he1
  have hmono {x y : ℕ} (h : x ≤ y) : clip x ≤ clip y := by
    have : (x:ℝ) ≤ y := Nat.cast_le.2 h
    simp only [hclip]; gcongr
  have h1 : binSum c (finCost δ e b g) m ≤
      binSum c (fun i j => c i j + 2*(δ*√δ) * (clip j - clip i)) m := by
    refine binSum_mono' fun j h1 h2 => ?_
    set i := prev c j with hi
    have hij : i < j := prev_lt c h1
    have hL := len_pos hij
    have hdiff : finCost δ e b g i j = c i j + √e * (δ*√δ) * ((j:ℝ) - i) *
        ((flagF g i - cutFlag A C g i) + (flagF g j - cutFlag A C g j)) := by
      rw [hc]; unfold finCost genCost; ring
    rw [hdiff]
    refine add_le_add le_rfl ?_
    have hf (k : ℕ) : flagF g k - cutFlag A C g k ≤ 1 := by
      linarith [flagF_le_one g k, cutFlag_nonneg A C g k]
    by_cases hr : A < i ∧ i ≤ C ∨ A < j ∧ j ≤ C
    · have hlen := hl j h1 h2 i hi hr
      have hcl : clip j - clip i = (j:ℝ) - i := by
        have hx (k : ℕ) (h3 : (A:ℝ) - R ≤ k) (h4 : (k:ℝ) ≤ C + R) : clip k = k := by
          simp only [hclip]; rw [min_eq_left h4, max_eq_right h3]
        have hij' : (i:ℝ) < j := Nat.cast_lt.2 hij
        rcases hr with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · have h3' : (A:ℝ) < i := Nat.cast_lt.2 h3
          have h4' : (i:ℝ) ≤ C := Nat.cast_le.2 h4
          rw [hx i (by linarith) (by linarith), hx j (by linarith) (by linarith)]
        · have h3' : (A:ℝ) < j := Nat.cast_lt.2 h3
          have h4' : (j:ℝ) ≤ C := Nat.cast_le.2 h4
          rw [hx i (by linarith) (by linarith), hx j (by linarith) (by linarith)]
      rw [hcl]
      calc _ ≤ 1 * (δ*√δ) * ((j:ℝ) - i) * (1 + 1) := by
            have := sub_nonneg.2 (cutFlag_le A C g i)
            have := sub_nonneg.2 (cutFlag_le A C g j)
            gcongr <;> exact hf _
        _ = _ := by ring
    · push Not at hr
      have hz (k : ℕ) (h3 : A < k → C < k) : flagF g k - cutFlag A C g k = 0 := by
        unfold cutFlag
        rw [ite_eq_right (by omega), sub_self]
      rw [hz i hr.1, hz j hr.2, add_zero, mul_zero]
      have := sub_nonneg.2 (hmono hij.le)
      positivity
  have h2 := opt_le_binSum c (finCost δ e b g) m
  rw [binSum_add, binSum_self, binSum_mul, binSum_telescope] at h1
  have h3 : clip m - clip 0 ≤ ((C:ℝ) - A) + 2*R := by
    have a1 : clip m ≤ (C:ℝ) + R := max_le (by linarith) (min_le_right _ _)
    have a2 : (A:ℝ) - R ≤ clip 0 := le_max_left _ _
    linarith
  calc _ ≤ _ := h2.trans h1
    _ ≤ _ := by gcongr

theorem cut_le_fin (hδ : 0 < δ) (A C : ℕ) (b g : ℕ → ℝ) (m : ℕ) :
    opt (genCost δ e b (cutFlag A C g) g) m ≤ opt (finCost δ e b g) m := by
  refine opt_mono fun i j h _ => ?_
  have hL := len_pos h
  unfold genCost finCost
  gcongr <;> exact cutFlag_le _ _ _ _

end OracleCount.PhiFinite
