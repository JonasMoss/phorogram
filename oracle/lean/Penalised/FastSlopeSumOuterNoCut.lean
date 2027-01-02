module
public import Penalised.FastSlopeSumOuterSkip
import Mathlib.Tactic

/-! If a microinterval has no collapsed cut, one merge suffices to leave
its interior free of knots. See oracle/notes/response-profile.md, Count tests
and the all-long comparison, and oracle/notes/rare-exterior.md, A proxy for
all exterior choices. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOuterNoCut
open Real Set ShapeReplace ShapeInterface SlopeSumMarked SlopeSumBounds SlopeSumFit
  SlopeSumOffer SlopeSumOuterSkip SlopeSumRunScale
open scoped Classical

variable {n k : ℕ} {f : ℝ → ℝ} {Y : Fin n → ℝ} {D : Bins} {g : ℝ × ℝ → ℝ}
  {w x r y b α γ p v h L K s q δ R T C A t u B : ℝ}

/-- One extra bin width of room on the right is enough to complete a cut. -/
theorem of_long (hd : Piece x r D) (hs : Separated f Y D h L p δ R T)
    (hcut : h/L^6 < δ*h) (he : (A,t) ∈ D) (hl : h/L^6 < t-A) (ht : t+R*h ≤ r) :
    ∃ u B, Cut D (h/L^6) A t u B := by
  have hw : t-A < R*h := hs.1 _ he
  have ht' : A < t := (hd.proper _ he).2.1
  obtain ⟨u,hu⟩ := SlopeSumRuns.after hd he (by linarith only [hw,ht',ht])
  rcases lt_or_ge (h/L^6) (u-t) with h|hsmall
  · exact ⟨t,u,he,hu,hl,h,.inl rfl⟩
  have hu' : u-t < R*h := hs.1 _ hu
  obtain ⟨B,hB⟩ := SlopeSumRuns.after hd hu (by linarith only [hu',ht])
  have hwide := le_of_not_gt (hs.2.1 _ _ _ hu hB (hsmall.trans_lt hcut))
  exact ⟨u,B,he,hB,hl,hcut.trans_le hwide,.inr ⟨hu,hsmall⟩⟩

theorem merge (hd : Feasible w x r D) (hw : 0 < w)
    (ht : (t,u) ∈ D) (hu : (u,B) ∈ D) (hg : g (t,u) + g (u,B) ≤ g (t,B) + C) :
    ∃ F, Feasible w x r F ∧ (t,B) ∈ F ∧ (∑ e ∈ D, g e) ≤ (∑ e ∈ F, g e) + C := by
  have h₁ : w ≤ u-t := hd.2 _ ht
  have h₂ : w ≤ B-u := hd.2 _ hu
  have htu := sub_pos.mp (hw.trans_le h₁)
  have hub := sub_pos.mp (hw.trans_le h₂)
  have hs : {(t,u),(u,B)} ⊆ D :=
    Finset.insert_subset_iff.mpr ⟨ht,Finset.singleton_subset_iff.mpr hu⟩
  have hp : Piece t B {(t,u),(u,B)} := by
    rw [← Finset.singleton_union]
    exact (Feasible.singleton hw h₁).1.append (Feasible.singleton hw h₂).1 htu.le hub.le
  have hn := Feasible.singleton hw (show w ≤ B-t by linarith only [h₂,htu])
  obtain ⟨hf,heq⟩ := SlopeSumOuterFrame.change hd hs hp hn
    (hd.1.proper _ ht).1 (hd.1.proper _ hu).2.2 g
  refine ⟨_,hf,Finset.mem_union_right _ (Finset.mem_singleton_self _),?_⟩
  have hne : (t,u) ∉ ({(u,B)} : Bins) := by simp [htu.ne]
  rw [Finset.sum_singleton,Finset.sum_insert hne,Finset.sum_singleton] at heq
  linarith only [heq,hg]

/-- The covering bin at y is either already long enough or is the one
short bin to be absorbed by its right neighbour. -/
theorem no_cut (hd : Feasible w x r D) (hw : 0 < w) (hs : Separated f Y D h L p δ R T)
    (hcut : h/L^6 < δ*h) (hRh : 0 < R*h) (hy : y ≤ b) (hx : x ≤ y)
    (hb : b+R*h ≤ r) (hnone : ∀ A t u B, t ∈ Ioo y b → ¬ Cut D (h/L^6) A t u B)
    (hC : 0 ≤ C)
    (hm : ∀ t u B, (t,u) ∈ D → (u,B) ∈ D → u-t ≤ h/L^6 → g (t,u)+g (u,B) ≤ g (t,B)+C) :
    ∃ F, Fits w x r y b F ∧ (∑ e ∈ D, g e) ≤ (∑ e ∈ F, g e) + C := by
  have hlong {A t : ℝ} (he : (A,t) ∈ D) (hl : h/L^6 < t-A) (ht : y < t) : b ≤ t := by
    by_contra! h
    obtain ⟨u,B,hc⟩ := of_long hd.1 hs hcut he hl (by linarith only [h,hb])
    exact hnone A t u B ⟨ht,h⟩ hc
  obtain ⟨⟨t,u⟩,ht,htu⟩ := hd.1.covers y ⟨hx,by linarith only [hy,hb,hRh]⟩
  change y ∈ Ico t u at htu
  rcases lt_or_ge (h/L^6) (u-t) with h|hsmall
  · exact ⟨D,⟨hd,(t,u),ht,htu.1,hlong ht h htu.2⟩,le_add_of_nonneg_right hC⟩
  have hu : u-t < R*h := hs.1 _ ht
  obtain ⟨B,hB⟩ := SlopeSumRuns.after hd.1 ht (by linarith only [htu.1,hu,hy,hb])
  have hl := le_of_not_gt (hs.2.1 _ _ _ ht hB (hsmall.trans_lt hcut))
  have hB' := hlong hB (hcut.trans_le hl) (htu.2.trans (hd.1.proper _ hB).2.1)
  obtain ⟨F,hF,he,hg⟩ := merge hd hw ht hB (hm _ _ _ ht hB hsmall)
  exact ⟨F,⟨hF,(t,B),he,htu.1,hB'⟩,hg⟩

theorem no_cut_best_open (J : Site n k f α γ w h L p s x)
    (hd : Feasible w x (x+tileWidth h L) D) (hs : Separated f Y D h L p δ R T)
    (hcut : h/L^6 < δ*h) (hR : 0 < R) (hy : y ≤ b)
    (hx : x ≤ y-3*(R*h)) (hb : b+3*(R*h) ≤ x+tileWidth h L)
    (hnone : ∀ A t u B, t ∈ Ioo y b → ¬ Cut D (h/L^6) A t u B)
    (hv : 0 < v) (hk : 0 ≤ K) (hC : 0 ≤ C)
    (hm : ∀ t u B, (t,u) ∈ D → (u,B) ∈ D → u-t ≤ h/L^6 →
      marked α p Y (reward γ f h L K s q Y) (t,u) +
        marked α p Y (reward γ f h L K s q Y) (u,B) ≤
      marked α p Y (reward γ f h L K s q Y) (t,B) + C) :
    (∑ e ∈ D, marked α p Y (reward γ f h L K s q Y) e) / v^α ≤
      best w x (x+tileWidth h L) y b α p v Y (reward γ f h L K s q Y) + C/v^α := by
  have hRh := mul_pos hR J.safe.small.1
  obtain ⟨F,hF,hg⟩ := no_cut hd J.safe.width hs hcut hRh hy (by linarith only [hx,hRh])
    (by linarith only [hb,hRh]) hnone hC hm
  have hu := div_le_div_of_nonneg_right hg (rpow_pos_of_pos hv α).le
  rw [add_div] at hu
  exact hu.trans (add_le_add (le_best J hk hv hF) le_rfl)

end OracleCount.Penalised.Extreme.Fast.SlopeSumOuterNoCut
