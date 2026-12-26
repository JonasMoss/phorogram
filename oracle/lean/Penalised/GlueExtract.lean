module
public import Penalised.ErrorGrid
public import Penalised.BoundaryBlocks
import Mathlib.Tactic

/-! Extract the ordered local tiling of a block from a global partition.
Its additive statistics agree with those of the physical bins in the block. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem extract_tiles {J : ℕ} {s w : ℝ} {D : Bins}
    (hw : 0 < w) (hd : Valid w D) (hs : 0 ≤ s) (ht : s+w*J ≤ 1)
    (hl : ∀ e ∈ D, e.2 ≤ s ∨ s ≤ e.1)
    (hr : ∀ e ∈ D, e.2 ≤ s+w*J ∨ s+w*J ≤ e.1) :
    ∃ l, Tiles 0 J l ∧ ∀ F : Bin → ℝ,
      total (fun e => F (s+w*e.1,s+w*e.2)) l =
        ∑ e ∈ D.filter (fun e => s ≤ e.1 ∧ e.2 ≤ s+w*J), F e := by
  -- Each step consumes at least one unit of remaining scaled length.
  suffices aux : ∀ r : ℕ, ∀ a : ℝ, 0 ≤ a → a ≤ J → (J:ℝ) ≤ a+r →
      (∀ e ∈ D, e.2 ≤ s+w*a ∨ s+w*a ≤ e.1) →
      ∃ l, Tiles a J l ∧ ∀ F : Bin → ℝ,
        total (fun e => F (s+w*e.1,s+w*e.2)) l =
          ∑ e ∈ D.filter (fun e => s+w*a ≤ e.1 ∧ e.2 ≤ s+w*J), F e by
    simpa using aux J 0 le_rfl (by positivity) (by simp) (by simpa using hl)
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro a ha haj hlen hcut
    rcases haj.eq_or_lt with rfl | hlt
    · refine ⟨[], Tiles.nil _, fun F => ?_⟩
      have hem : D.filter (fun e => s+w*J ≤ e.1 ∧ e.2 ≤ s+w*J) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he,h₁,h₂⟩ := Finset.mem_filter.mp he
        exact ((hd.1.proper e he).2.1).not_ge (h₂.trans h₁)
      simp [hem,total]
    cases r with
    | zero => simp only [Nat.cast_zero,add_zero] at hlen; exact (hlt.not_ge hlen).elim
    | succ r =>
      have hlt' : s+w*a < s+w*J := by gcongr
      obtain ⟨e,he,h₁,h₂⟩ := hd.1.covers (s+w*a)
        ⟨by positivity, hlt'.trans_le ht⟩
      have hel : s+w*a = e.1 := le_antisymm ((hcut e he).resolve_left h₂.not_ge) h₁
      have her : e.2 ≤ s+w*J := (hr e he).resolve_right (fun h => hlt'.not_ge (h.trans h₁))
      let b := (e.2-s)/w
      have hb : s+w*b = e.2 := by unfold b; field_simp; ring
      have hab : a+1 ≤ b := by
        apply (mul_le_mul_iff_right₀ hw).mp
        linarith [hd.2 e he]
      have hbj : b ≤ J := by
        apply (mul_le_mul_iff_right₀ hw).mp
        linarith
      have hsep : ∀ d ∈ D, d.2 ≤ s+w*b ∨ s+w*b ≤ d.1 := by
        intro d hd'
        rw [hb]
        rcases hd.1.sep e he d hd' with rfl | h | h
        · exact Or.inl le_rfl
        · exact Or.inr h
        · exact Or.inl (h.trans (hd.1.proper e he).2.1.le)
      obtain ⟨l,hl',hsum⟩ := ih r (Nat.lt_succ_self r) b (by linarith) hbj
        (by push_cast at hlen; linarith) hsep
      refine ⟨(a,b)::l, Tiles.cons hab hl', fun F => ?_⟩
      have hset : D.filter (fun d => s+w*a ≤ d.1 ∧ d.2 ≤ s+w*J) =
          insert e (D.filter (fun d => s+w*b ≤ d.1 ∧ d.2 ≤ s+w*J)) := by
        ext d
        simp only [Finset.mem_insert, Finset.mem_filter, hel, hb]
        constructor
        · rintro ⟨hd',hle,hre⟩
          rcases hd.1.sep e he d hd' with h | h | h
          · exact Or.inl h.symm
          · exact Or.inr ⟨hd',h,hre⟩
          · exact ((hd.1.proper d hd').2.1.not_ge (h.trans hle)).elim
        · rintro (rfl | ⟨hd',hle,hre⟩)
          · exact ⟨he,le_rfl,her⟩
          · exact ⟨hd',(hd.1.proper e he).2.1.le.trans hle,hre⟩
      have hne : e ∉ D.filter (fun d => s+w*b ≤ d.1 ∧ d.2 ≤ s+w*J) := by
        simp [hb, (hd.1.proper e he).2.1.not_ge]
      rw [hset, Finset.sum_insert hne, ← hsum F]
      simp [total,hel,hb]

end OracleCount.Penalised.Local
