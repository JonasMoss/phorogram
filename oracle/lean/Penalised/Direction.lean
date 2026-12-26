module
public import Penalised.Tilt
import Mathlib.Tactic

/-! Positive rational hinges separate the true losses of finite fits.
Two rational thresholds inside the last gap suffice to isolate the last endpoint. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def response (W : Path) (θ : ℝ) (l : List Bin) (h : ℝ → ℝ) :=
  total (fun e => fitted W θ e * (h e.2 - h e.1)) l

variable {W : Path} {θ a b : ℝ} {l k : List Bin}

theorem response_adjust (W : Path) (θ : ℝ) (l : List Bin)
    (h f g : ℝ → ℝ) (z : ℝ) :
    response W θ l (fun x => h x + z * (f x - g x)) =
      response W θ l h + z * (response W θ l f - response W θ l g) := by
  induction l with
  | nil => simp [response,total]
  | cons e l ih =>
    simp only [response,total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring_nf

private theorem finite_support (W : Path) (θ : ℝ) (hl : Tiles a b l) (ha : 0 ≤ a) :
    ∃ s : Finset ℝ, ∀ f g : ℝ → ℝ, f 0 = g 0 →
      (∀ x ∈ s, 0 < x → f x = g x) → response W θ l f = response W θ l g := by
  induction hl with
  | nil => exact ⟨∅, fun _ _ _ _ => rfl⟩
  | @cons a b c l hab ht ih =>
    have hb : 0 < b := by linarith
    obtain ⟨s,hs⟩ := ih hb.le
    refine ⟨insert a (insert b s), ?_⟩
    intro f g h₀ h
    have h₁ : f a = g a := by
      rcases ha.eq_or_lt with rfl | h'
      · exact h₀
      exact h a (by simp) h'
    have h₂ := h b (by simp) hb
    have h₃ := hs f g h₀ (fun x hx => h x (by simp [hx]))
    simp only [response,total,List.map_cons,List.sum_cons] at h₃ ⊢
    rw [h₁,h₂,h₃]

theorem response_eq_of_hinges (hl : Tiles 0 b l) (hk : Tiles 0 b k)
    (he : ∀ r : ℚ, 0 < r →
      response W θ l (fun x => min x (r:ℝ)) = response W θ k (fun x => min x (r:ℝ)))
    (h : ℝ → ℝ) (hh : h 0 = 0) : response W θ l h = response W θ k h := by
  let F := fun f => response W θ l f - response W θ k f
  obtain ⟨s,hs⟩ := finite_support W θ hl le_rfl
  obtain ⟨t,ht⟩ := finite_support W θ hk le_rfl
  have hF : ∃ u : Finset ℝ, ∀ f g : ℝ → ℝ, f 0 = g 0 →
      (∀ x ∈ u, 0 < x → f x = g x) → F f = F g :=
    ⟨s ∪ t, fun f g h₀ hg => congrArg₂ (· - ·)
      (hs f g h₀ fun x hx => hg x (Finset.mem_union_left t hx))
      (ht f g h₀ fun x hx => hg x (Finset.mem_union_right s hx))⟩
  obtain ⟨u,hu⟩ := hF
  suffices F h = 0 from sub_eq_zero.mp this
  induction u using Finset.induction_on_max with
  | empty =>
    rw [hu h (fun _ => 0) hh (by simp)]
    simp [F,response,total]
  | insert a u ha ih =>
    apply ih
    intro f g h₀ hg
    by_cases hp : 0 < a
    · obtain ⟨b',hb',hba,hb⟩ : ∃ b' : ℝ, 0 ≤ b' ∧ b' < a ∧ ∀ x ∈ u, x ≤ b' := by
        by_cases hn : u.Nonempty
        · exact ⟨max 0 (u.max' hn), le_max_left _ _,
            max_lt hp (ha _ (u.max'_mem hn)),
            fun x hx => (u.le_max' x hx).trans (le_max_right _ _)⟩
        exact ⟨0, le_rfl, hp, by simp [Finset.not_nonempty_iff_eq_empty.mp hn]⟩
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hba
      obtain ⟨s,hs',hsa⟩ := exists_rat_btwn hr'
      have hr₀ := hb'.trans_lt hr
      have hs₀ := hr₀.trans hs'
      let z := (g a - f a) / ((s:ℝ)-r)
      let v := fun x : ℝ => f x + z * (min x (s:ℝ) - min x (r:ℝ))
      have hv : F v = F f := by
        unfold F v
        rw [response_adjust, response_adjust, he s (Rat.cast_pos.mp hs₀),
          he r (Rat.cast_pos.mp hr₀)]
        ring_nf
      rw [← hv]
      apply hu
      · simp [v,min_eq_left hs₀.le,min_eq_left hr₀.le,h₀]
      intro x hx hx'
      rcases Finset.mem_insert.mp hx with rfl|hx
      · simp only [v,min_eq_right hsa.le,min_eq_right hr'.le,z,
          div_mul_cancel₀ _ (sub_ne_zero.mpr hs'.ne')]
        ring_nf
      have hxr := (hb x hx).trans hr.le
      simp [v,min_eq_left hxr,min_eq_left (hxr.trans hs'.le),hg x hx hx']
    · apply hu f g h₀
      intro x hx hx'
      rcases Finset.mem_insert.mp hx with rfl|hx
      · contradiction
      exact hg x hx hx'

/-- The direction obtained by reversing the deterministic drift and anchoring at zero
recovers the integrated loss up to a fixed integral of the squared signal. -/
theorem Tiles.risk_response (hl : Tiles a b l) (W : Path) (θ : ℝ) :
    total (risk W θ) l =
      response W θ l (fun x => W x - W 0 - θ*x^2/2) + θ^2*(b^3-a^3)/3 := by
  induction hl with
  | nil => simp [total,response]
  | @cons a b c l hab ht ih =>
    simp only [response,total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    have h : 0 < b-a := by linarith
    simp only [risk,bias,noise,fitted,observation]
    field_simp
    ring_nf

theorem risk_eq_of_response (hl : Tiles 0 b l) (hk : Tiles 0 b k)
    (he : ∀ r : ℚ, 0 < r →
      response W θ l (fun x => min x (r:ℝ)) = response W θ k (fun x => min x (r:ℝ))) :
    total (risk W θ) l = total (risk W θ) k := by
  rw [hl.risk_response W θ, hk.risk_response W θ,
    response_eq_of_hinges hl hk he (fun x => W x - W 0 - θ*x^2/2) (by simp)]

end OracleCount.Penalised.Local
