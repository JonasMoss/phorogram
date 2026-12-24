module

public import HaarRisk.RoundWindow
public import HaarRisk.ExtendBias
public import AlmostSure.Regular
import Mathlib.Tactic

/-! Moving all endpoints to the grid. Noncollision gives two injections
of the cells into grid indices. Each enlarged interval lies in the union
of the original cell and its rounded image. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.HaarRisk.Round
open GeneralPilot SharpRisk AlmostSure
variable {f g : ℝ → ℝ} {n G : ℕ} {m τ : ℝ} {B : Bins}
set_option maxHeartbeats 700000

private def edge (G : ℕ) (e : ℝ × ℝ) := (down G e.1,down G e.2)

private theorem down_mono (G : ℕ) : Monotone (down G) := by
  intro x y h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg G)))) (Nat.cast_nonneg _)

private theorem geometry (hB : FreePartition B) (hg : 0 < G)
    (hp : ∀ e ∈ B, down G e.1 < down G e.2) :
    FreePartition (B.image (edge G)) ∧
    InjOn (fun e : ℝ × ℝ => index G e.1) (B : Set (ℝ × ℝ)) ∧ InjOn (fun e : ℝ × ℝ => index G e.2) (B : Set (ℝ × ℝ)) ∧
    InjOn (edge G) (B : Set (ℝ × ℝ)) := by
  have hsep (e) (he : e ∈ B) (d) (hd : d ∈ B) :
      e = d ∨ down G e.2 ≤ down G d.1 ∨ down G d.2 ≤ down G e.1 :=
    (hB.sep e he d hd).imp_right (Or.imp (fun h => down_mono G h) (fun h => down_mono G h))
  have hfst : InjOn (fun e : ℝ × ℝ => down G e.1) (B : Set (ℝ × ℝ)) := by
    intro e he d hd heq
    change down G e.1 = down G d.1 at heq
    rcases hsep e he d hd with h|h|h
    · exact h
    · exact ((hp e he).not_ge (h.trans_eq heq.symm)).elim
    · exact ((hp d hd).not_ge (h.trans_eq heq)).elim
  have heq (u v) (h : index G u = index G v) : down G u = down G v :=
    congrArg (fun i : ℕ => (i:ℝ)/G) h
  refine ⟨⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,
    fun _ he _ hd h => hfst he hd (heq _ _ h),?_,
    fun _ he _ hd h => hfst he hd (congrArg Prod.fst h)⟩
  · intro e he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    exact ⟨down_nonneg _ _,hp d hd, (down_mono G (hB.proper d hd).2.2).trans_eq (down_one hg)⟩
  · intro a ha b hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hb
    exact (hsep e he d hd).imp_left (congrArg (edge G))
  · intro t ht
    let S := B.filter fun e => down G e.1 ≤ t
    obtain ⟨a,ha,hat⟩ := hB.covers t ht
    have hS : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,
      (down_le hg (hB.proper a ha).1).trans hat.1⟩⟩
    obtain ⟨e,he,hmax⟩ := Finset.exists_max_image S (fun e => down G e.1) hS
    obtain ⟨heB,het⟩ := Finset.mem_filter.mp he
    refine ⟨_,Finset.mem_image_of_mem _ heB,het,?_⟩
    change t < down G e.2
    obtain ⟨hl,hlr,hr⟩ := hB.proper e heB
    rcases hr.eq_or_lt with hr|hr
    · rw [hr,down_one hg]; exact ht.2
    by_contra! hle
    obtain ⟨d,hd,hdt⟩ := hB.covers e.2 ⟨hl.trans hlr.le,hr⟩
    have hdm : d ∈ S := Finset.mem_filter.mpr ⟨hd,(down_mono G hdt.1).trans hle⟩
    have hed : e.2 ≤ d.1 := by
      rcases hB.sep e heB d hd with rfl | h' | h'
      · exact (lt_irrefl _ hdt.2).elim
      · exact h'
      · exact (hdt.2.not_ge (h'.trans hlr.le)).elim
    exact (hp e heB).not_ge ((down_mono G hed).trans (hmax d hdm))
  · intro e he d hd h
    have heq' : down G e.2 = down G d.2 := heq _ _ h
    rcases hsep e he d hd with h|h|h
    · exact h
    · exact ((hp d hd).not_ge (heq'.symm.trans_le h)).elim
    · exact ((hp e he).not_ge (heq'.trans_le h)).elim

private theorem sum_energy (hD : Dens f g) (hB : FreePartition B) (hg : 0 < G)
    (hp : ∀ e ∈ B, down G e.1 < down G e.2)
    (hw : ∀ e ∈ B, e.1 ≤ down G e.2) :
    ∑ e ∈ B, (∫ x in down G e.1..e.2, g x^2) ≤ 2 * energy g := by
  obtain ⟨hQ,-,-,hi⟩ := geometry hB hg hp
  have he (e) (he : e ∈ B) : (∫ x in down G e.1..e.2, g x^2) ≤
      (∫ x in (edge G e).1..(edge G e).2, g x^2) + ∫ x in e.1..e.2, g x^2 := by
    have h₁ := down_le hg (hB.proper e he).1
    have h₂ := down_le hg ((hB.proper e he).1.trans (hB.proper e he).2.1.le)
    have h₃ := hw e he
    simp only [edge]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hD.sq (down G e.1) (down G e.2)) (hD.sq _ e.2),
      ← intervalIntegral.integral_add_adjacent_intervals (hD.sq e.1 (down G e.2)) (hD.sq _ e.2)]
    linarith [intervalIntegral.integral_nonneg_of_forall (μ:=volume) h₃ (fun x => sq_nonneg (g x))]
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_image (f:=fun e : ℝ × ℝ => ∫ x in e.1..e.2, g x^2) hi,
    (PartOn.free.mpr hQ).sum_integral zero_le_one (hD.sq _ _),
    (PartOn.free.mpr hB).sum_integral zero_le_one (hD.sq _ _)]
  unfold energy
  linarith

private theorem noise_bin (f : ℝ → ℝ) (X : Fin n → ℝ) {l r l' r' h D ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hl : l' ≤ l) (hr : r' ≤ r) (_hlh : l - l' ≤ h) (hrh : r - r' ≤ h) (hD0 : 0 < D)
    (hlr : D ≤ r - l) (hh : h ≤ ε*D) :
    massErr f X l' r' ^ 2 / (r'-l') ≤ (1+3*ε)*(massErr f X l r ^ 2/(r-l)) +
      4/(ε*D) * (massErr f X l' l ^ 2 + massErr f X r' r ^ 2) := by
  have h1 : ε*D ≤ 1/3*D := mul_le_mul_of_nonneg_right hε1 hD0.le
  have hl0 : l < r := by linarith
  have hlr' : l < r' := by linarith
  have hw : (1-ε)*(r-l) ≤ r'-l' := by nlinarith
  have hw0 : 0 < (1-ε)*(r-l) := mul_pos (by linarith) (by linarith)
  have he : massErr f X l' r' = massErr f X l' l + massErr f X l r - massErr f X r' r := by
    have e1 := massErr_add f X hl hlr'.le
    have e2 := massErr_add f X hlr'.le hr
    linarith
  set a := massErr f X l r
  set u := massErr f X l' l
  set v := massErr f X r' r
  have hs := sq_three (a := a) (u := u) (v := v) hε
  rw [← he] at hs
  have hc : massErr f X l' r' ^ 2 / (r'-l') ≤
      ((1+ε)*a^2 + (1+1/ε)*(2*(u^2+v^2))) / ((1-ε)*(r-l)) :=
    div_le_div₀ (by positivity) hs hw0 hw
  have h2 : (1+ε)*a^2 / ((1-ε)*(r-l)) ≤ (1+3*ε)*(a^2/(r-l)) := by
    have : (1+ε)/(1-ε) ≤ 1+3*ε := by rw [div_le_iff₀ (by linarith)]; nlinarith
    calc (1+ε)*a^2 / ((1-ε)*(r-l)) = (1+ε)/(1-ε) * (a^2/(r-l)) := mul_div_mul_comm _ _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right this (div_nonneg (sq_nonneg _) (by linarith))
  have h3 : (1+1/ε)*(2*(u^2+v^2)) / ((1-ε)*(r-l)) ≤ 4/(ε*D)*(u^2+v^2) := by
    have h4 : (1+1/ε)*2/((1-ε)*(r-l)) ≤ 4/(ε*D) := by
      have h5 : (1+1/ε)*2 = 2*(1+ε)/ε := by field_simp; ring
      rw [h5, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : 2*(1+ε) ≤ 4*(1-ε) := by linarith
      have h7 : (1-ε)*D ≤ (1-ε)*(r-l) := mul_le_mul_of_nonneg_left hlr (by linarith)
      calc 2*(1+ε)*(ε*D) ≤ 4*(1-ε)*(ε*D) := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = 4*(ε*((1-ε)*D)) := by ring
        _ ≤ 4*(ε*((1-ε)*(r-l))) := by gcongr
    calc _ = (1+1/ε)*2/((1-ε)*(r-l)) * (u^2+v^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
  rw [add_div] at hc
  exact hc.trans (add_le_add h2 h3)

private theorem single (hD : Dens f g) (_hn : 0 < n) (hg : 0 < G)
    (hm : 0 < m) (hc : m^3 = n) (ht : 0 < τ) (ht' : τ ≤ 1/3)
    (hgrid : 1/(G:ℝ) ≤ τ*(τ/m))
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hw : τ ≤ m*(r-l)) (X : Fin n → ℝ) :
    m^2*binLossOf f X (down G l) (down G r) ≤
    (1+16*τ)*(m^2*binLossOf f X l r) + 16*τ*(∫ x in down G l..r, g x^2) +
    4/(τ^2*n)*((n*massErr f X (down G l) l)^2 + (n*massErr f X (down G r) r)^2) := by
  have h₁ := down_le hg hl
  have h₂ := down_le hg (hl.trans hlr.le)
  have h₃ := (down_gt hg l).trans hgrid
  have h₄ := (down_gt hg r).trans hgrid
  have h₅ : τ/m ≤ r-l := (div_le_iff₀' hm).mpr hw
  have h₆ : τ*(τ/m) < τ/m := mul_lt_of_lt_one_left (by positivity) (by linarith)
  have h₇ : down G l < down G r := by linarith
  have h₈ : m*(l-down G l) ≤ τ := (le_div_iff₀' hm).mp (h₃.trans h₆.le)
  have hb := extend_bias hD hm ht (by linarith) h₁ hlr le_rfl h₈ (by simpa using ht.le)
  have hb' := mul_le_mul_of_nonneg_left (bias_mono hD.cont h₇.le h₂) (sq_nonneg m)
  have he := noise_bin f X ht ht' h₁ h₂ (down_gt hg _) (down_gt hg _) (by positivity) h₅ hgrid
  have herr (u v : ℝ) : 4/(τ^2*n)*((n*u)^2 + (n*v)^2) =
      m^2*(4/(τ*(τ/m))*(u^2+v^2)) := by
    rw [← hc]
    field_simp
  rw [binLossOf_bias hD.cont X h₇,binLossOf_bias hD.cont X hlr,herr]
  have hp : 0 ≤ 13*τ*m^2*(massErr f X l r^2/(r-l)) :=
    mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hlr.le))
  linarith only [hb,hb',hp,mul_le_mul_of_nonneg_left he (sq_nonneg m)]

public theorem assemble (hD : Dens f g) (hn : 0 < n) (hg : 0 < G)
    (hm : 0 < m) (hc : m^3 = n) (ht : 0 < τ) (ht' : τ ≤ 1/3)
    (hgrid : 1/(G:ℝ) ≤ τ*(τ/m)) (hB : FreePartition B)
    (hw : ∀ e ∈ B, τ ≤ m*(e.2-e.1)) {Z : (Fin n → ℝ) → ℝ}
    (hz : ∀ X, ∀ k : ℝ × ℝ → ℝ, (∀ e ∈ B, k e ∈ Icc (0:ℝ) 1) →
        InjOn (fun e => index G (k e)) (B : Set _) →
        ∑ e ∈ B, (n * massErr f X (down G (k e)) (k e))^2 ≤ Z X) :
    ∃ Q : Bins, FreePartition Q ∧ Q.card ≤ B.card ∧
      (∀ e ∈ Q, e.1 ∈ (Finset.range (G+1)).image (fun i : ℕ => (i:ℝ)/G) ∧
        e.2 ∈ (Finset.range (G+1)).image (fun i : ℕ => (i:ℝ)/G)) ∧
      ∀ X, m^2 * lossOf f X Q ≤ (1+16*τ)*(m^2 * lossOf f X B) +
        (32*τ*energy g + 8/(τ^2*n)*Z X) := by
  have hw' (e) (he : e ∈ B) : e.1 ≤ down G e.2 := by
    have h₁ := (down_gt hg e.2).trans hgrid
    have h₂ : τ/m ≤ e.2-e.1 := (div_le_iff₀' hm).mpr (hw e he)
    have h₃ : τ*(τ/m) < τ/m := mul_lt_of_lt_one_left (by positivity) (by linarith)
    linarith
  have hp (e) (he : e ∈ B) : down G e.1 < down G e.2 := by
    refine down_strict hg (hB.proper e he).1 ?_
    have h₂ : τ/m ≤ e.2-e.1 := (div_le_iff₀' hm).mpr (hw e he)
    have h₃ : τ*(τ/m) < τ/m := mul_lt_of_lt_one_left (by positivity) (by linarith)
    linarith
  obtain ⟨hQ,hfst,hsnd,hi⟩ := geometry hB hg hp
  refine ⟨_,hQ,Finset.card_image_le,?_,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    have grid (x : ℝ) (hx : x ≤ 1) : down G x ∈ (Finset.range (G+1)).image (fun i : ℕ => (i:ℝ)/G) :=
      Finset.mem_image.mpr ⟨index G x,Finset.mem_range.mpr (Nat.lt_succ_of_le (index_le G hx)),rfl⟩
    obtain ⟨_,hlr,hr⟩ := hB.proper a ha
    exact ⟨grid _ (hlr.le.trans hr),grid _ hr⟩
  · intro X
    have h₁ := hz X Prod.fst (fun e he =>
      ⟨(hB.proper e he).1,(hB.proper e he).2.1.le.trans (hB.proper e he).2.2⟩) hfst
    have h₂ := hz X Prod.snd (fun e he =>
      ⟨(hB.proper e he).1.trans (hB.proper e he).2.1.le,(hB.proper e he).2.2⟩) hsnd
    have h₃ := sum_energy hD hB hg hp hw'
    unfold lossOf
    rw [Finset.sum_image hi,Finset.mul_sum]
    refine (Finset.sum_le_sum fun e he => single hD hn hg hm hc ht ht' hgrid
      (hB.proper e he).1 (hB.proper e he).2.1 (hw e he) X).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib]
    have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 16*τ by positivity)
    have h₅ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
      (show 0 ≤ 4/(τ^2*n) by positivity)
    rw [show (8:ℝ)/(τ^2*n)*Z X = 4/(τ^2*n)*(Z X+Z X) by ring]
    linarith only [h₄,h₅]

end OracleCount.HaarRisk.Round
