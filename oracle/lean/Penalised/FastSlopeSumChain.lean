module
public import Penalised.FastSlopeSumResponse
import Mathlib.Tactic

/-! Contiguous comparison blocks up to both endpoints of a tile. See
oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumChain
open ShapeReplace

variable {x y h R : ℝ} {m : ℕ} {B : Bins} {e : ℝ × ℝ}

/-- A prefix includes the specified initial bin, also for a one-bin request. -/
theorem initial {t : ℝ} (hB : Piece x y B) (he : (x,t) ∈ B)
    (hm : 1 ≤ m) (hc : m ≤ B.card) :
    ∃ b D, b ≤ y ∧ x < b ∧ D ⊆ B ∧ Piece x b D ∧ D.card = m ∧ (x,t) ∈ D := by
  induction m generalizing x t B with
  | zero => omega
  | succ m ih =>
    obtain ⟨_,ht,hu⟩ := hB.proper _ he
    change x < t at ht
    change t ≤ y at hu
    have hp : Piece x t {(x,t)} := Patch.singleton ht trivial trivial
    by_cases hm' : m = 0
    · subst m
      exact ⟨t,{(x,t)},hu,ht,Finset.singleton_subset_iff.mpr he,hp,
        Finset.card_singleton _,Finset.mem_singleton_self _⟩
    obtain ⟨a,ha,ha',_,hF⟩ := ShapePatch.peel hB (ht.trans_le hu)
    have heq : (x,t) = (x,a) := by
      rcases hB.sep _ he _ ha with h|h|h
      · exact h
      · exact (ht.not_ge h).elim
      exact (ha'.not_ge h).elim
    obtain rfl := congrArg Prod.snd heq
    have hsize : m ≤ (B.erase (x,t)).card := by rw [Finset.card_erase_of_mem he]; omega
    have hty : t < y := by
      obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < (B.erase (x,t)).card by omega)
      obtain ⟨h₁,h₂,h₃⟩ := hF.proper d hd
      exact h₁.trans_lt (h₂.trans_le h₃)
    obtain ⟨u,hu',_⟩ := ShapePatch.peel hF hty
    obtain ⟨b,D,hb,htb,hD,hp',hc',_⟩ := ih hF hu' (by omega) hsize
    refine ⟨b,{(x,t)} ∪ D,hb,ht.trans htb,Finset.union_subset
      (Finset.singleton_subset_iff.mpr he) (hD.trans (Finset.erase_subset _ _)),
      hp.append hp' ht.le htb.le,?_,Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
    rw [Finset.card_union_of_disjoint (hp.disjoint hp'),Finset.card_singleton,hc',Nat.add_comm]

/-- Any bin belongs to a contiguous block of the requested size. There is
no buffer requirement on the bin's position relative to either endpoint. -/
theorem block (hB : Piece x y B) (he : e ∈ B) (hm : 1 ≤ m) (hc : m ≤ B.card) :
    ∃ a b D, x ≤ a ∧ b ≤ y ∧ a < b ∧ D ⊆ B ∧ Piece a b D ∧ D.card = m ∧ e ∈ D := by
  induction B using Finset.strongInductionOn generalizing x with
  | _ B ih =>
    obtain ⟨hl,ht,hr⟩ := hB.proper _ he
    have hxy := hl.trans_lt (ht.trans_le hr)
    rcases hc.eq_or_lt with h|h
    · exact ⟨x,y,B,le_rfl,le_rfl,hxy,Finset.Subset.refl _,hB,h.symm,he⟩
    obtain ⟨t,h₁,h₂,_,hF⟩ := ShapePatch.peel hB hxy
    by_cases h₃ : e = (x,t)
    · subst e
      obtain ⟨b,D,hb,hb',hD,hp,hd,he'⟩ := initial hB h₁ hm h.le
      exact ⟨x,b,D,le_rfl,hb,hb',hD,hp,hd,he'⟩
    have hsize : m ≤ (B.erase (x,t)).card := by rw [Finset.card_erase_of_mem h₁]; omega
    obtain ⟨a,b,D,ha,hb,ht',hD,hp,hd,he'⟩ := ih _ (Finset.erase_ssubset h₁)
      hF (Finset.mem_erase.mpr ⟨h₃,he⟩) hsize
    exact ⟨a,b,D,h₂.le.trans ha,hb,ht',hD.trans (Finset.erase_subset _ _),hp,hd,he'⟩

/-- An upper bound on every bin width gives an upper bound on the span. -/
theorem span (hB : Piece x y B) (hxy : x < y)
    (hw : ∀ d ∈ B, d.2-d.1 ≤ R*h) : y-x ≤ B.card*(R*h) := by
  have hu := Finset.sum_le_sum hw
  rwa [ShapePatch.sum_length hB hxy,Finset.sum_const,nsmul_eq_mul] at hu

theorem bounded (hB : Piece x y B) (he : e ∈ B) (hm : 1 ≤ m)
    (hh : 0 < h) (hR : 1 ≤ R) (hw : ∀ d ∈ B, d.2-d.1 ≤ R*h)
    (hlen : (m:ℝ)*(R*h) ≤ y-x) :
    ∃ a b D, x ≤ a ∧ b ≤ y ∧ a < b ∧ D ⊆ B ∧ Piece a b D ∧ D.card = m ∧ e ∈ D ∧
      b-a ≤ (m:ℝ)*(R*h) := by
  obtain ⟨hl,ht,hr⟩ := hB.proper _ he
  have hxy := hl.trans_lt (ht.trans_le hr)
  have hsize := (mul_le_mul_iff_left₀ (mul_pos (zero_lt_one.trans_le hR) hh)).mp
    (hlen.trans (span hB hxy hw))
  obtain ⟨a,b,D,ha,hb,hab,hD,hp,hd,he'⟩ := block hB he hm (by exact_mod_cast hsize)
  refine ⟨a,b,D,ha,hb,hab,hD,hp,hd,he',?_⟩
  rw [← hd]
  exact span hp hab (fun d h => hw d (hD h))

end OracleCount.Penalised.Extreme.Fast.SlopeSumChain
