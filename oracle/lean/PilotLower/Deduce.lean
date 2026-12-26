module

public import PilotLower.Sample
public import PilotLower.Charge
public import PilotFine.Upper

/-! # Marked bins are safe, and the family of conditions

The random part of the slope of the pilot is a step function a on blocks of length about n^(-1/3).
The union bound runs over the rounded step functions and over the sets S of blocks where a is small.
`Allowed` is the condition on a bin: it contains a marked point, and it meets blocks in S only. Then
the mean of the slope error over the bin is small, so the bin is safe. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotLower
open SharpRisk GridH1 PilotFine
variable {f g ψ r p : ℝ → ℝ} {n G b Q : ℕ} {X : Fin n → ℝ} {P : Bins}
  {a₀ A B T c D Λ κ θ : ℝ} {O : Set ℝ} {a : ℕ → ℝ} {S : Finset ℕ}

/-- The bin from u/G to v/G contains a marked point, Q cells away from its ends, and all its blocks
of depth b are in S. -/
def Allowed (A B : ℝ) (O : Set ℝ) (G Q b : ℕ) (S : Finset ℕ) (u v : ℕ) : Prop :=
  (∃ e, SpotAt A B O G e ∧ u+Q ≤ e ∧ e+Q ≤ v) ∧
    ∀ x ∈ Ioc ((u:ℝ)/G) ((v:ℝ)/G), cellOf b x ∈ S

theorem spot_point {e l v : ℕ} (h : SpotAt A B O G e) (hG : 0 < G) (hQ : 2 ≤ Q) (hl : l+Q ≤ e)
    (hr : e+Q ≤ v) : ∃ z ∈ Icc ((l:ℝ)/G) ((v:ℝ)/G), z ∉ O := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  obtain ⟨x, hx, z, hz, hO, h3, h4⟩ := h
  have b1 : (l:ℝ)/G + 2/G ≤ (e:ℝ)/G := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) hG'.le
  have b2 : (e:ℝ)/G + 2/G ≤ (v:ℝ)/G := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) hG'.le
  obtain ⟨h5, h6⟩ := abs_le.mp h4
  exact ⟨z, ⟨by linarith, by linarith⟩, hO⟩

/-- An allowed bin has a small mean of r + a. -/
theorem allowed_mean (hr : SqInt r) {u v : ℕ} (hG : 0 < G) (hQ : 2 ≤ Q)
    (hO : ∀ y ∉ O, ∀ l w, A ≤ l → l ≤ y → y ≤ w → w ≤ B → ∫ x in l..w, r x ≤ θ*(w-l))
    (hS : ∀ j ∈ S, a j ≤ θ) (h : Allowed A B O G Q b S u v) (hu : A ≤ (u:ℝ)/G)
    (hv : (v:ℝ)/G ≤ B) (huv : (u:ℝ)/G ≤ (v:ℝ)/G) :
    ∫ x in ((u:ℝ)/G)..((v:ℝ)/G), (r x + blockFun b a x) ≤ 2*θ*((v:ℝ)/G-(u:ℝ)/G) := by
  obtain ⟨⟨e, he, h1, h2⟩, h3⟩ := h
  obtain ⟨z, hz, hzO⟩ := spot_point he hG hQ h1 h2
  rw [intervalIntegral.integral_add (hr.int _ _) ((blockFun_sqInt b a).int _ _)]
  have h4 := hO z hzO _ _ hu hz.1 hz.2 hv
  have h5 : ∫ x in ((u:ℝ)/G)..((v:ℝ)/G), blockFun b a x ≤ θ*((v:ℝ)/G-(u:ℝ)/G) := by
    calc _ ≤ ∫ _ in ((u:ℝ)/G)..((v:ℝ)/G), θ := by
          rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
          exact setIntegral_mono_on ((blockFun_sqInt b a).int _ _).1 (by simp) measurableSet_Ioc
            fun x hx => hS _ (h3 x hx)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith

/-- The bins at the marked cells are allowed, for the set S of blocks where a is at most θ. -/
theorem Marks.allowed {m : ℕ → Prop} {I : Finset ℕ} {u v e : ℕ}
    (hM : Marks f g (fun x => r x + blockFun b a x) a₀ A B O X G P T c D Λ κ m I)
    (hr : SqInt r) (hr0 : ∀ x, 0 ≤ r x) (ha : ∀ i, 0 ≤ a i)
    (hT : 0 < T) (hb : T ≤ 2^b) (hb' : (2:ℝ)^b ≤ 2*T) (hθ : 0 ≤ θ) (hκ : 2*κ ≤ θ^2)
    (hP : ((u:ℝ)/G, (v:ℝ)/G) ∈ P) (hv : (v:ℝ)/G ≤ 1) (he : m e) (hQ : 2 ≤ Q) (h1 : u+Q ≤ e)
    (h2 : e+Q ≤ v) :
    Allowed A B O G Q b ((Finset.range (2^b)).filter fun j => a j ≤ θ) u v := by
  refine ⟨⟨e, hM.spot e he, h1, h2⟩, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx.1
  set j := cellOf b x
  have hj := cellOf_mem (N := b) hx0
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (cellOf_lt hx0 (hx.2.trans hv)), ?_⟩
  have hW : 0 < width b := width_pos b
  have h3 := width_mul b
  push_cast at h3
  have hw : right b j - left b j = width b := right_sub_left b j
  have hle := (left_lt_right b j).le
  have hwT : width b ≤ 1/T := by
    rw [le_div_iff₀ hT]
    nlinarith
  obtain ⟨-, -, -, -, -, h4⟩ := hM.bins u v e Q hP he hQ h1 h2
  have h5 := (h4 (left b j) (right b j) hle (hj.1.le.trans hx.2) (hx.1.le.trans hj.2)
    (by rw [hw]; exact hwT)).2.2
  have h6 : width b*a j ^ 2 ≤ ∫ x in left b j..right b j, (r x + blockFun b a x)^2 := by
    rw [← hw, ← blockFun_cell b a j le_rfl hle le_rfl]
    refine intervalIntegral.integral_mono_on hle ((blockFun_sqInt b a).sq _ _)
      ((hr.add (blockFun_sqInt b a)).sq _ _) fun x _ => ?_
    exact pow_le_pow_left₀ (ha _) (le_add_of_nonneg_left (hr0 x)) 2
  have h7 : 1/2 ≤ T*width b := by nlinarith
  have h8 : T*(width b*a j ^ 2) ≤ κ := (mul_le_mul_of_nonneg_left h6 hT.le).trans h5
  have h9 : 1/2*a j ^ 2 ≤ T*width b*a j ^ 2 := by gcongr
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hθ ?_
  linarith

/-- The index set of the union bound. -/
def family (b : ℕ) : Finset ((Fin (2^b) → ℕ) × Finset ℕ) :=
  profiles (Fin (2^b)) (5*2^b) ×ˢ (Finset.range (2^b)).powerset

theorem family_nonempty (b : ℕ) : (family b).Nonempty :=
  ⟨(fun _ => 0, ∅), Finset.mem_product.mpr ⟨mem_profiles.mpr (by simp), Finset.empty_mem_powerset _⟩⟩

theorem family_card (hb : (2:ℝ)^b ≤ 2*T) : log (family b).card ≤ 14*T := by
  have h1 := profiles_card (Fin (2^b)) (5*2^b)
  have h2 : ((family b).card:ℝ) ≤ 2^(7*2^b) := by
    unfold family
    rw [Finset.card_product, Finset.card_powerset, Finset.card_range]
    push_cast
    rw [Fintype.card_fin] at h1
    calc _ ≤ (2:ℝ)^(5*2^b+2^b)*2^2^b := by gcongr
      _ = _ := by rw [← pow_add]; congr 1; ring
  have h3 : (0:ℝ) < (family b).card := by exact_mod_cast (family_nonempty b).card_pos
  have h4 := log_le_log h3 h2
  rw [log_pow] at h4
  push_cast at h4
  have h5 := log_two_lt_d9
  have h6 : (7*(2:ℝ)^b)*log 2 ≤ 7*2^b := mul_le_of_le_one_right (by positivity) (by linarith)
  linarith

end OracleCount.PilotLower
