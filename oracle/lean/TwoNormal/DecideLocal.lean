module

public import TwoNormal.DecideTouchOne
public import TwoNormal.DecideNoneOne
public import TwoNormal.DecideRow
public import TwoNormal.DecideProb
import Mathlib.Tactic

/-!
# The decision in one flat interval

`local_one`: for a sample with the good events, a best core and one flat interval, the two
inequalities of `Decision` hold up to `phiT` and `phiN`. We pad the core with knots at `0` and `1`
(they lie outside of the zone), check the fields of `Ctx` and use `touch_one` and `none_one`.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open TameBins
open FreeCuts (Knot below upto)
open FreeCuts.Notch (Rel)
open TameBins.Gap (IsCore IsBest knots)
open TameBins.FlatPiece (dv at' at_mem num' smp Err Padded)

variable {h : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {X : Fin n → ℝ} {s : List Knot}

/-- Padding a best core with knots at the ends of `[0, 1]`. -/
theorem pad_both (hs : IsBest (bumped h J n) (Icc 0 1) X s) :
    ∃ s₂, IsBest (bumped h J n) (Icc 0 1) X s₂ ∧ Padded (Icc 0 1) s₂ ∧ (∀ w ∈ s, w ∈ s₂) ∧
      ∀ w ∈ s₂, w ∈ s ∨ w.1 ≤ 0 ∨ 1 ≤ w.1 := by
  obtain ⟨d, hd, s', hs', hd', h1, h2, -⟩ := FlatPiece.pad_low isClosed_Icc hs bddBelow_Icc
  obtain ⟨e, he, s₂, hs₂, he', h3, h4, -⟩ := FlatPiece.pad_high isClosed_Icc hs' bddAbove_Icc
  refine ⟨s₂, hs₂, ⟨fun _ x hx => ⟨_, h3 _ hd', hd x hx⟩, fun _ x hx => ⟨_, he', he x hx⟩⟩,
    fun w hw => h3 _ (h1 _ hw), fun w hw => ?_⟩
  rcases h4 w hw with hw | rfl
  · rcases h2 w hw with hw | rfl
    · exact .inl hw
    · exact .inr (.inl (hd 0 ⟨le_rfl, zero_le_one⟩))
  · exact .inr (.inr (he 1 ⟨zero_le_one, le_rfl⟩))

/-- **The decision in one flat interval.** -/
theorem local_one (R : Bump.Ready h J n) (hh : Level h) (hJ : Flats h J) (k : Fin K)
    {Rc ε₁ g ε₀ δ : ℝ} (cR : 1 ≤ Rc) (c0 : 0 < ε₀) (c1 : ε₀ ≤ 1 / 10) (c2 : 0 < ε₁) (c3 : 0 < g)
    (c4 : 8 * g ≤ sSup (J k) - sInf (J k)) (c5 : 0 < δ) (c6 : 2 * δ ≤ g)
    (c7 : δ * (Rc + 1) ≤ ε₀ * g)
    (n1 : 8 * Lines.half h J n k ≤ sSup (J k) - sInf (J k))
    (n2 : √(n * θ n) ≤ ε₀ * √n * (Lines.half h J n k / 2)) (n3 : 1 ≤ ε₀ * √n)
    (n4 : 2 * Rc * Lines.half h J n k ≤ ε₀ * (sSup (J k) - sInf (J k)))
    (n5 : 72 * Rc ^ 2 * Lines.half h J n k ≤ ε₀ * (sSup (J k) - sInf (J k)) ^ 2)
    (n6 : 2 * Rc ^ 3 * √n ≤ ε₀ * n * (law h).real (J k))
    (n7 : θ n / h (mid (J k)) ≤ Lines.half h J n k / 2)
    (hX : Function.Injective X)
    (hglob : ∀ z ∈ knots (Icc (0 : ℝ) 1) X, ∀ z' ∈ knots (Icc (0 : ℝ) 1) X, z.1 < z'.1 →
      |dv (bumped h J n) n z z'| ≤ Rc * √n)
    (hG : Good h J n X ε₁ g ε₀ δ k) (hs : IsBest (bumped h J n) (Icc 0 1) X s) :
    (Touches (J k) n ((law h).real (J k)) s →
      4 * tilt n ((law h).real (J k)) (part (J k) X) ^ 2 ≤
        relief n ((law h).real (J k)) (part (J k) X) +
          phiT Rc ε₁ g ε₀ δ (sSup (J k) - sInf (J k)) ((law h).real (J k))) ∧
    (¬ Touches (J k) n ((law h).real (J k)) s →
      relief n ((law h).real (J k)) (part (J k) X) ≤
        4 * tilt n ((law h).real (J k)) (part (J k) X) ^ 2 +
          phiN Rc ε₁ g ε₀ δ (sSup (J k) - sInf (J k)) ((law h).real (J k))) := by
  obtain ⟨hlt, -, hshut⟩ := Bump.flat_level hh hJ k
  obtain ⟨hzL, hzR⟩ := Lines.zone_eq hh hJ n k
  set α := sInf (J k)
  set β := sSup (J k)
  set p := (law h).real (J k)
  set c := h (mid (J k))
  set hf := Lines.half h J n k
  set f := bumped h J n
  have hc := Bump.height hh hJ k
  have hα := (hshut α ⟨le_rfl, hlt.le⟩).1
  have hβ := (hshut β ⟨hlt.le, le_rfl⟩).1
  have hc2 : c ≤ 3 / 2 := hh.high _ (hshut _ ⟨by unfold mid; linarith, by unfold mid; linarith⟩).1
  have hθ := R.θ_pos
  have hf0 : 0 < hf := by simp only [hf, Lines.half]; positivity
  have hmid : mid (J k) = (α + β) / 2 := rfl
  have hz : α ≤ zoneL (J k) n p ∧ zoneR (J k) n p ≤ β := by
    rw [hzL, hzR, hmid]; constructor <;> linarith
  have hn : 0 < n := zero_lt_one.trans R.one
  obtain ⟨s₂, hs₂, hpad, hsub, hsup⟩ := pad_both hs
  have hp0 : 0 < p := by
    have e : p = c * (β - α) := Bump.mass hh hJ k
    rw [e]; exact mul_pos (by linarith) (sub_pos.2 hlt)
  have ht : 1 / 2 - reach n p ∈ Icc (0 : ℝ) 1 := by
    have r0 : 0 ≤ reach n p := by unfold reach; positivity
    have := hz.1
    simp only [zoneL] at this
    constructor
    · by_contra hc'; push_neg at hc'; nlinarith [sub_pos.2 hlt]
    · linarith
  have hm : (num' α β X : ℝ) - n * c * (β - α) = dv f n (at' X α) (at' X β) := by
    have e1 := FlatPiece.num_eq hlt X
    have e2 : ∫ t in α..β, f t = c * (β - α) :=
      Lines.mean_flat R hh hJ k ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
        (.inr (.inr ⟨by rw [hmid]; linarith, (R.room k).le⟩))
    simp only [dv, at', e2]
    have : (num' α β X : ℝ) + below X α = below X β := by exact_mod_cast e1
    linarith
  have hT : Touches (J k) n p s ↔ ∃ z ∈ s₂, z.1 ∈ Icc (zoneL (J k) n p) (zoneR (J k) n p) := by
    constructor
    · rintro ⟨z, hz', hz''⟩; exact ⟨z, hsub z hz', hz''⟩
    · rintro ⟨z, hz', hz''⟩
      rcases hsup z hz' with h1 | h1 | h1
      · exact ⟨z, h1, hz''⟩
      · exfalso; have := hz''.1; rw [hzL, hmid] at this; linarith [hα.1]
      · exfalso; have := hz''.2; rw [hzR, hmid] at this; linarith [hβ.2]
  have C : Ctx f n X s₂ c α β p (zoneL (J k) n p) (zoneR (J k) n p) hf
      (flow f n c α) √(n * θ n) (relief n p (part (J k) X)) (tilt n p (part (J k) X))
      (num' α β X) Rc ε₁ g ε₀ δ :=
    { hf := (R.twin hh hJ).density.integrable
      hn := hn
      hs := hs₂
      hX := hX
      α0 := hα.1
      β1 := hβ.2
      lt := hlt
      c_lo := hc
      c_hi := hc2
      p_eq := Bump.mass hh hJ k
      zL_eq := by rw [hzL, hmid]
      zR_eq := by rw [hzR, hmid]
      half_pos := hf0
      half_le := n1
      const := fun t ht ho => flow_const R hh hJ k ht (by
        rcases ho with ho | ho
        · left; rw [hzL] at ho; linarith
        · right; rw [hzR] at ho; linarith)
      flow_le := fun t ht => flow_le R hh hJ k ht
      Bm0 := Real.sqrt_nonneg _
      Bm_le := n2
      glob := hglob
      left₁ := hG.left₁
      right₁ := hG.right₁
      left₀ := hG.left₀
      right₀ := hG.right₀
      zone := hG.zone
      no := hG.no
      near := hG.near s₂ hs₂ hpad
      R1 := cR
      ε₀0 := c0
      ε₀1 := c1
      ε₁0 := c2
      g0 := c3
      g8 := c4
      δ0 := c5
      δg := c6
      δε := c7
      one := n3
      narrow := n4
      narrow₂ := n5
      many := n6
      zone_low := fun l hl hk => zone_low R hh hJ k hX
        (fun i => ⟨(hG.no i).2.1, (hG.no i).2.2.1, (hG.no i).2.2.2⟩) hz hl hk
      row := fun η' hη' => row_chain R hh hJ k hz hη'
      tilt_eq := tilt_sq hlt ht n p rfl
      m_eq := hm
      m_def := rfl }
  exact ⟨fun h1 => C.touch_one (hT.1 h1), fun h1 => none_one C (fun h2 => h1 (hT.2 h2))⟩

end TwoNormal.Decide
