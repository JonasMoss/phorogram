import CountCurve.Sweep
import CountCurve.Riemann
import Penalised.Glue
import BinNumber.Cuts

/-! # Partitions as lists of blocks and a strip at the right end -/

open Set
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local

variable {w : ℝ} {g J : ℕ}

/-- A bin in the units of the blocks, placed at s. -/
def place (s w : ℝ) (e : Bin) : Bin := (s+w*e.1, s+w*e.2)

/-- The additive functional E is the sum over the blocks and the strip. -/
structure Splits (E : (Bin → ℝ) → ℝ) (w : ℝ) (J g : ℕ) (l : Fin g → List Bin) (S : List Bin) :
    Prop where
  tiles : ∀ i, Tiles 0 J (l i)
  strip : Tiles 0 ((1 - node w J g)/w) S
  sum : ∀ F, E F = ∑ i : Fin g, total (F ∘ place (node w J i) w) (l i) +
    total (F ∘ place (node w J g) w) S

theorem extract_end {s w : ℝ} {D : Bins} (hw : 0 < w) (hd : Valid w D) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hl : ∀ e ∈ D, e.2 ≤ s ∨ s ≤ e.1) :
    ∃ l, Tiles 0 ((1-s)/w) l ∧ ∀ F : Bin → ℝ,
      total (F ∘ place s w) l = ∑ e ∈ D.filter (fun e => s ≤ e.1), F e := by
  set R := (1-s)/w with hR
  have hR1 : s+w*R = 1 := by rw [hR]; field_simp; ring
  have hR0 : 0 ≤ R := div_nonneg (by linarith) hw.le
  suffices aux : ∀ r : ℕ, ∀ a : ℝ, 0 ≤ a → a ≤ R → R ≤ a+r →
      (∀ e ∈ D, e.2 ≤ s+w*a ∨ s+w*a ≤ e.1) →
      ∃ l, Tiles a R l ∧ ∀ F : Bin → ℝ,
        total (F ∘ place s w) l = ∑ e ∈ D.filter (fun e => s+w*a ≤ e.1), F e by
    simpa using aux ⌈R⌉₊ 0 le_rfl hR0 (by simpa using Nat.le_ceil R) (by simpa using hl)
  intro r
  induction r with
  | zero =>
    intro a ha haj hlen hcut
    have e : a = R := le_antisymm haj (by simpa using hlen)
    rw [e]
    refine ⟨[], Tiles.nil _, fun F => ?_⟩
    have hem : D.filter (fun e => s+w*R ≤ e.1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,h₁⟩ := Finset.mem_filter.mp he
      have := hd.1.proper e he
      linarith [this.2.1, this.2.2]
    rw [hem]; simp [total]
  | succ r ih =>
    intro a ha haj hlen hcut
    rcases haj.eq_or_lt with e | hlt
    · exact ih a ha haj (by rw [e]; linarith [show (0:ℝ) ≤ r from Nat.cast_nonneg r]) hcut
    have hlt' : s+w*a < 1 := by rw [← hR1]; gcongr
    obtain ⟨e,he,h₁,h₂⟩ := hd.1.covers (s+w*a) ⟨by positivity, hlt'⟩
    have hel : s+w*a = e.1 := le_antisymm ((hcut e he).resolve_left h₂.not_ge) h₁
    have her : e.2 ≤ 1 := (hd.1.proper e he).2.2
    let b := (e.2-s)/w
    have hb : s+w*b = e.2 := by unfold b; field_simp; ring
    have hab : a+1 ≤ b := by
      apply (mul_le_mul_iff_right₀ hw).mp
      linarith [hd.2 e he]
    have hbj : b ≤ R := by
      apply (mul_le_mul_iff_right₀ hw).mp
      linarith
    have hsep : ∀ d ∈ D, d.2 ≤ s+w*b ∨ s+w*b ≤ d.1 := by
      intro d hd'
      rw [hb]
      rcases hd.1.sep e he d hd' with rfl | h | h
      · exact Or.inl le_rfl
      · exact Or.inr h
      · exact Or.inl (h.trans (hd.1.proper e he).2.1.le)
    obtain ⟨l,hl',hsum⟩ := ih b (by linarith) hbj (by push_cast at hlen; linarith) hsep
    refine ⟨(a,b)::l, Tiles.cons hab hl', fun F => ?_⟩
    have hset : D.filter (fun d => s+w*a ≤ d.1) =
        insert e (D.filter (fun d => s+w*b ≤ d.1)) := by
      ext d
      simp only [Finset.mem_insert, Finset.mem_filter, hel, hb]
      constructor
      · rintro ⟨hd',hle⟩
        rcases hd.1.sep e he d hd' with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨hd',h⟩
        · exact ((hd.1.proper d hd').2.1.not_ge (h.trans hle)).elim
      · rintro (rfl | ⟨hd',hle⟩)
        · exact ⟨he,le_rfl⟩
        · exact ⟨hd',(hd.1.proper e he).2.1.le.trans hle⟩
    have hne : e ∉ D.filter (fun d => s+w*b ≤ d.1) := by
      simp [hb, (hd.1.proper e he).2.1.not_ge]
    rw [hset, Finset.sum_insert hne, ← hsum F]
    simp [total,place,hel,hb]

/-- A partition with cuts at all nodes. -/
theorem split_of_cuts {D : Bins} (hw : 0 < w) (hd : Valid w D) (hg : node w J g ≤ 1)
    (hc : ∀ i ≤ g, ∀ e ∈ D, e.2 ≤ node w J i ∨ node w J i ≤ e.1) :
    ∃ l S, Splits (fun F => ∑ e ∈ D, F e) w J g l S := by
  have h0 : ∀ i, 0 ≤ node w J i := fun i => by unfold node; positivity
  have hn : ∀ i ≤ g, node w J i ≤ 1 := fun i hi => (node_le hw hi).trans hg
  choose l hl hls using fun i : Fin g => extract_tiles (J := J) hw hd (h0 i)
    (by rw [← node_succ]; exact hn _ i.2) (hc i i.2.le)
    (by rw [← node_succ]; exact hc _ i.2)
  obtain ⟨S, hS, hSs⟩ := extract_end hw hd (h0 g) hg (hc g le_rfl)
  refine ⟨l, S, hl, hS, fun F => ?_⟩
  have key : ∀ j ≤ g, ∑ e ∈ D, F e =
      ∑ i ∈ Finset.range j, ∑ e ∈ D.filter (fun e => node w J i ≤ e.1 ∧ e.2 ≤ node w J i + w*J),
        F e + ∑ e ∈ D.filter (fun e => node w J j ≤ e.1), F e := by
    intro j
    induction j with
    | zero =>
      intro _
      have : D.filter (fun e => node w J 0 ≤ e.1) = D := by
        refine Finset.filter_true_of_mem fun e he => ?_
        simpa [node] using (hd.1.proper e he).1
      simp [this]
    | succ j ih =>
      intro hj
      rw [ih (by omega), Finset.sum_range_succ, add_assoc]
      congr 1
      rw [← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e
        simp only [Finset.mem_filter, Finset.mem_union, ← node_succ]
        have hle : node w J j ≤ node w J (j+1) := node_le hw (Nat.le_succ j)
        constructor
        · rintro ⟨he, h1⟩
          rcases hc (j+1) hj e he with h | h
          · exact Or.inl ⟨he, h1, h⟩
          · exact Or.inr ⟨he, h⟩
        · rintro (⟨he, h1, -⟩ | ⟨he, h1⟩)
          · exact ⟨he, h1⟩
          · exact ⟨he, hle.trans h1⟩
      · refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        simp only [Finset.mem_filter, node_succ] at h1 h2
        linarith [(hd.1.proper e h1.1).2.1, h1.2.2, h2.2]
  change ∑ e ∈ D, F e = _
  rw [key g le_rfl, hSs F, Finset.sum_range]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (hls i F).symm

/-- A tiling in units of w gives cuts. -/
theorem cuts_of_tiles {a b : ℝ} {l : List Bin} (h : Tiles a b l) :
    ∃ u : Fin (l.length+1) → ℝ, u 0 = a ∧ u (Fin.last _) = b ∧
      (∀ j : Fin l.length, u j.castSucc + 1 ≤ u j.succ) ∧
      ∀ F : Bin → ℝ, total F l = ∑ j : Fin l.length, F (u j.castSucc, u j.succ) := by
  induction h with
  | nil a => exact ⟨fun _ => a, rfl, rfl, fun j => j.elim0, fun F => by simp [total]⟩
  | @cons a b c l hab _ ih =>
    obtain ⟨u, u0, u1, u2, u3⟩ := ih
    refine ⟨Fin.cons a u, rfl, ?_, ?_, fun F => ?_⟩
    · rw [← u1]; rfl
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa [u0] using hab
      · exact u2 i
    · rw [show total F ((a,b)::l) = F (a,b) + total F l by simp [total], u3 F]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      congr 1
      simp [u0]

theorem tiles_move {a b : ℝ} {l : List Bin} (h : Tiles a b l) (s : ℝ) :
    Tiles (s+a) (s+b) (l.map (place s 1)) := by
  induction h with
  | nil => exact Tiles.nil _
  | @cons a b c l hab _ ih =>
    have : place s 1 (a,b) = (s+a, s+b) := by simp [place]
    rw [List.map_cons, this]
    exact Tiles.cons (by linarith) ih

theorem tiles_append {a b c : ℝ} {l m : List Bin} (h : Tiles a b l) (h' : Tiles b c m) :
    Tiles a c (l ++ m) := by
  induction h with
  | nil => exact h'
  | cons hab _ ih => exact Tiles.cons hab (ih h')

/-- m equal bins on [0,R]. -/
theorem equal_tiles {R : ℝ} {m : ℕ} (hm : 1 ≤ m) (hR : m ≤ R) : ∃ S : List Bin,
    Tiles 0 R S ∧ S.length = m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have key : ∀ (k a : ℕ), ∃ S : List Bin, Tiles ((a:ℝ)*(R/m)) (((a+k:ℕ):ℝ)*(R/m)) S ∧
      S.length = k := by
    intro k
    induction k with
    | zero => intro a; exact ⟨[], by simpa using Tiles.nil _, rfl⟩
    | succ k ih =>
      intro a
      obtain ⟨S, hS, hl⟩ := ih (a+1)
      refine ⟨((a:ℝ)*(R/m), ((a+1:ℕ):ℝ)*(R/m)) :: S, Tiles.cons ?_ ?_, by simp [hl]⟩
      · have : 1 ≤ R/m := by rw [le_div_iff₀ hm']; linarith
        push_cast; linarith
      · rwa [show a+(k+1) = a+1+k by ring]
  obtain ⟨S, hS, hl⟩ := key m 0
  refine ⟨S, ?_, hl⟩
  have e : ((0+m:ℕ):ℝ)*(R/m) = R := by push_cast; field_simp; ring
  rw [e] at hS
  simpa using hS

/-- Cuts from tilings of the blocks and of the strip. -/
theorem build (hw : 0 < w) {l : Fin g → List Bin} {S : List Bin} (hl : ∀ i, Tiles 0 J (l i))
    (hS : Tiles 0 ((1 - node w J g)/w) S) :
    ∃ u : Fin ((∑ i, (l i).length + S.length) + 1) → ℝ, BinNumber.WideCuts w u ∧
      Splits (fun F => ∑ e ∈ BinNumber.cutBins u, F e) w J g l S := by
  have key : ∀ j (hj : j ≤ g), ∃ L : List Bin, Tiles 0 ((j:ℝ)*J) L ∧
      L.length = ∑ i : Fin j, (l (Fin.castLE hj i)).length ∧ ∀ F : Bin → ℝ,
        total (F ∘ place 0 w) L = ∑ i : Fin j, total (F ∘ place (node w J i) w) (l (Fin.castLE hj i)) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨[], by simpa using Tiles.nil 0, by simp, fun F => by simp [total]⟩
    | succ j ih =>
      intro hj
      obtain ⟨L, hL, hlen, hs⟩ := ih (by omega)
      have h1 := tiles_move (hl ⟨j, hj⟩) ((j:ℝ)*J)
      rw [add_zero] at h1
      refine ⟨L ++ (l ⟨j,hj⟩).map (place ((j:ℝ)*J) 1), ?_, ?_, fun F => ?_⟩
      · convert tiles_append hL h1 using 1; push_cast; ring
      · rw [List.length_append, hlen, List.length_map, Fin.sum_univ_castSucc]; rfl
      · rw [total_append, hs, Fin.sum_univ_castSucc]
        congr 1
        simp only [total, List.map_map]
        congr 1
        refine List.map_congr_left fun e _ => ?_
        simp only [Function.comp, place, node, Fin.val_last]
        congr 2 <;> ring
  obtain ⟨L, hL, hlen, hs⟩ := key g le_rfl
  have h1 := tiles_move hS ((g:ℝ)*J)
  rw [add_zero] at h1
  have hT := tiles_append hL h1
  have hlast : (g:ℝ)*J + (1 - node w J g)/w = 1/w := by unfold node; field_simp; ring
  rw [hlast] at hT
  have hcount : (L ++ S.map (place ((g:ℝ)*J) 1)).length = ∑ i, (l i).length + S.length := by
    rw [List.length_append, hlen, List.length_map]; rfl
  obtain ⟨u, u0, u1, u2, u3⟩ := cuts_of_tiles hT
  rw [← hcount]
  have hwide : BinNumber.WideCuts w (fun j => w * u j) := by
    refine ⟨by simp [u0], by simp only [u1]; field_simp, fun j => ?_⟩
    have := mul_le_mul_of_nonneg_left (u2 j) hw.le
    linarith
  refine ⟨fun j => w * u j, hwide, hl, hS, fun F => ?_⟩
  change ∑ e ∈ BinNumber.cutBins (fun j => w * u j), F e = _
  rw [(hwide.cuts hw).sum F]
  have h2 := u3 (F ∘ place 0 w)
  simp only [Function.comp, place, zero_add] at h2
  rw [← h2]
  have h3 := total_append (F ∘ place 0 w) L (S.map (place ((g:ℝ)*J) 1))
  simp only [Function.comp_def, place, zero_add] at h3 hs ⊢
  rw [h3, hs]
  congr 1
  simp only [total, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp, node, place]
  congr 2 <;> ring

end OracleCount.CountCurve
