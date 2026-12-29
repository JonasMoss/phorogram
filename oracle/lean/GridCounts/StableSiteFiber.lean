module
public import GridCounts.StableSite
import Mathlib.Tactic

/-! # Varying a single height in the split shell

For oracle/notes/ratio-one-general.md §8, zero-price stability.
A path optimal at a shell height omits the site. Its cost does not
change with that height. If any optimum at a different height omits
the site, this same path is still optimal there.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r p D η : ℝ} {x y : ℕ → ℝ} {j m i : ℕ}

/-- Splitting an edge is profitable exactly inside the open band. -/
theorem split_fee_identity (W : ℝ → ℝ) {a b : ℝ} (hl : a < p) (hr : p < b) :
    fee W id 0 a p + fee W id 0 p b - fee W id 0 a b =
      (b-a)/((p-a)*(b-p)) * ((W p - splitChord W p a b)^2 - (splitRadius p a b)^2) := by
  simp only [fee,energy,add_zero,targetBias_id hl,targetBias_id hr,
    targetBias_id (hl.trans hr),splitChord,splitRadius]
  have h₁ := sub_pos.mpr hl
  have h₂ := sub_pos.mpr hr
  have h₃ := sub_pos.mpr (hl.trans hr)
  field_simp
  ring

theorem BestPath.split_exterior {W : ℝ → ℝ} (hx : BestPath S (fee W id 0) x j)
    (hi : i < j) (hp : p ∈ S) (hl : x i < p) (hr : p < x (i+1)) :
    splitRadius p (x i) (x (i+1)) ≤ |W p - splitChord W p (x i) (x (i+1))| := by
  have hc := hx.two (Nat.lt_succ_self i) hi hp hl hr
  rw [pathCost_single] at hc
  have h := sub_nonneg.mpr hc
  rw [split_fee_identity W hl hr] at h
  have hq := nonneg_of_mul_nonneg_right h
    (div_pos (sub_pos.mpr (hl.trans hr)) (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)))
  by_contra! hn
  have hh := pow_lt_pow_left₀ hn (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at hh
  exact hh.not_ge (sub_nonneg.mp hq)

theorem Route.skips_site (hx : Route S l r x j) (hi : i < j) (hl : x i < p) (hr : p < x (i+1)) :
    ¬ UsesSite x j p := by
  rintro ⟨a,ha,he⟩
  rcases le_or_gt a i with h|h
  · exact hl.not_ge (he ▸ hx.mono.monotoneOn ha hi.le h)
  · exact hr.not_ge (he ▸ hx.mono.monotoneOn (show i+1 ≤ j from hi) ha h)

private theorem cost_skip {N M : ℝ → ℝ}
    (h : ∀ a ∈ S ∩ Icc l r, a ≠ p → N a = M a)
    (hx : Route S l r x j) (hskip : ¬ UsesSite x j p) :
    pathCost (fee N id 0) x 0 j = pathCost (fee M id 0) x 0 j := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij := (Finset.mem_Ico.mp hi).2
  simp only [fee,energy,h _ (hx.site hij.le) (fun he => hskip ⟨i,hij.le,he⟩),
    h _ (hx.site hij) (fun he => hskip ⟨i+1,hij,he⟩)]

theorem BestPath.transfer_skip {N M : ℝ → ℝ}
    (h : ∀ a ∈ S ∩ Icc l r, a ≠ p → N a = M a)
    (hx : Route S l r x j) (hxo : BestPath S (fee M id 0) x j) (hxs : ¬ UsesSite x j p)
    (hy : Route S l r y m) (hyo : BestPath S (fee N id 0) y m) (hys : ¬ UsesSite y m p) :
    BestPath S (fee N id 0) x j := by
  refine ⟨hx.mem,hx.inc,?_⟩
  intro v n h₀ hn hm hi
  refine le_trans ?_ (hyo.best v n (h₀.trans (hx.left.trans hy.left.symm))
    (hn.trans (hx.right.trans hy.right.symm)) hm hi)
  rw [cost_skip h hx hxs,cost_skip h hy hys]
  exact hxo.best y m (hy.left.trans hx.left.symm) (hy.right.trans hx.right.symm) hy.mem hy.inc

theorem splitShell_fiber (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S) (hr : r ∈ S)
    (hD : 0 < D) (N : ℝ → ℝ → ℝ) (M : ℝ → ℝ)
    (hN : ∀ z a, a ∈ S ∩ Icc l r → N z a = M a + if a=p then z else 0) :
    ∃ c ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ D ∧
      (∀ z, splitShell S l r p D η (N z) → ρ ≤ |z-c| ∧ |z-c| ≤ (1+η)*ρ) ∧
      (∀ z, |z-c| < ρ → splitUsed S l r p (N z)) := by
  by_cases h : ∃ z, splitShell S l r p D η (N z)
  · obtain ⟨v,hv⟩ := h
    obtain ⟨x,j,h₀,hj,hx⟩ := finite_best_path (fee (N v) id 0) hl hr
      (hv.1.2.1.trans hv.1.2.2) hs
    have ha := hx.route h₀ hj
    obtain ⟨i,hi,h₁,h₂,hd,_⟩ := hv.2 ha hx
    have hskip := Route.skips_site ha hi h₁ h₂
    have ho {z : ℝ} {y : ℕ → ℝ} {m : ℕ} (hy : Route S l r y m)
        (hyo : BestPath S (fee (N z) id 0) y m) (hys : ¬ UsesSite y m p) :
        BestPath S (fee (N z) id 0) x j := by
      refine BestPath.transfer_skip ?_ ha hx hskip hy hyo hys
      intro a ha' hap
      rw [hN _ _ ha',hN _ _ ha',ite_eq_right hap,ite_eq_right hap]
    let c := splitChord M p (x i) (x (i+1)) - M p
    have he (z : ℝ) : N z p - splitChord (N z) p (x i) (x (i+1)) = z-c := by
      have hp : p ∈ S ∩ Icc l r := ⟨hv.1.1,Ioo_subset_Icc_self hv.1.2⟩
      unfold c splitChord
      rw [hN _ _ hp,ite_eq_left rfl,hN _ _ (ha.site hi.le),ite_eq_right h₁.ne,
        hN _ _ (ha.site hi),ite_eq_right h₂.ne']
      ring
    refine ⟨c,splitRadius p (x i) (x (i+1)),
      div_nonneg (mul_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr h₂.le)) (by norm_num),hd,?_,?_⟩
    · intro z hz
      obtain ⟨y,m,hy₀,hym,hy⟩ := finite_best_path (fee (N z) id 0) hl hr
        (hv.1.2.1.trans hv.1.2.2) hs
      have hb := hy.route hy₀ hym
      obtain ⟨b,hb',hb₁,hb₂,_⟩ := hz.2 hb hy
      obtain ⟨a,ha',ha₁,ha₂,_,hg⟩ := hz.2 ha (ho hb hy (Route.skips_site hb hb' hb₁ hb₂))
      have hia : i = a := by
        rcases lt_trichotomy i a with h|h|h
        · exact ((ha₁.trans h₂).not_ge (ha.mono.monotoneOn (show i+1 ≤ j from hi) ha'.le h)).elim
        · exact h
        · exact ((h₁.trans ha₂).not_ge (ha.mono.monotoneOn (show a+1 ≤ j from ha') hi.le h)).elim
      subst a
      rw [← he]
      exact hg
    · intro z hz y m hy hyo
      by_contra hys
      rw [← he] at hz
      exact hz.not_ge ((ho hy hyo hys).split_exterior hi hv.1.1 h₁ h₂)
  · refine ⟨0,0,le_rfl,hD.le,fun z hz => (h ⟨z,hz⟩).elim,fun z hz => ?_⟩
    exact (hz.not_ge (abs_nonneg _)).elim

end OracleCount.GridCone
