module
public import HaarRisk.PrefixMenu
public import HaarRisk.Localization
import Mathlib.Tactic

/-! Sandwich the optimum over a restricted menu between free and forced
layouts. The unrestricted continuation below each coarse bin is essential. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
variable {T : Tree} {D E : ℝ → ℝ → Finset ℝ} {S : Finset ℝ}

theorem sub_menu_band (hne : S.Nonempty) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1)
    (hsub : ∀ x y, E x y ⊆ fractionCuts S x y)
    (hfull : ∀ x y, E x y = fractionCuts S x y ∨ (E x y).Nonempty) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ d b, 0 < d → η*d ≤ 1 → d ≤ b → BandData E η d b := by
  obtain ⟨η,hη,hv⟩ := fraction_balance S hs
  have split (x y : ℝ) (h : x < y) : ∃ t ∈ E x y,
      x < t ∧ t < y ∧ η*(y-x) ≤ t-x ∧ η*(y-x) ≤ y-t := by
    have ht : (E x y).Nonempty := by
      rcases hfull x y with he|he
      · rw [he]
        exact hne.image _
      exact he
    obtain ⟨t,ht⟩ := ht
    have hh := hv (.split t .leaf .leaf) x y h ⟨hsub x y ht,trivial,trivial⟩
    rw [Tree.Valid] at hh
    exact ⟨t,ht,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1⟩
  obtain ⟨t,_,_,ht,hl,_⟩ := split 0 1 zero_lt_one
  exact ⟨η,hη,by linarith,fun _ _ hd hw hb =>
    ⟨hη,hd,hw,hb,fun U ha => hv U 0 1 zero_lt_one (ha.mono hsub),
      fun x y _ h _ => split x y h⟩⟩

theorem menu_le_layout {Ω : Type*} (f : ℝ → ℝ) (X : ℝ → ℝ → Ω → ℝ)
    (hv : T.Valid 0 0 1) (ht : T.Allowed E 0 1)
    (hfree : ∀ e ∈ T.bins 0 1, ∀ x y, e.1 ≤ x → x < y → y ≤ e.2 → E x y = D x y)
    (m : ℝ) (ω : Ω) :
    oracleValue E f (fun x => X m x ω) m ≤ layout D f X T m ω := by
  have h := blockValue_graft f (fun x => X m x ω) m hv ht
  rw [hv.fold_bins] at h
  refine h.trans (Finset.sum_le_sum fun e he => ?_)
  have hne : Nonempty {U : Tree // U.Valid 0 e.1 e.2 ∧ U.Allowed D e.1 e.2} :=
    ⟨⟨.leaf,(hv.bins_free.proper e he).2.1,trivial⟩⟩
  unfold cellOpt blockValue
  apply le_ciInf
  rintro ⟨U,hu,ha⟩
  exact blockValue_le f (fun x => X m x ω) m hu ((hu.allowed_congr (hfree e he)).mpr ha)

end OracleCount.HaarRisk
