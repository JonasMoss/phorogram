module
public import BestCount.Many
import Mathlib.Tactic

/-! Partitions that use only the cuts of a given one: more bins fit at least as well, and few bins have much bias.
The proof on paper is in oracle/notes/drop-cuts.md, Theorems 2 and 3. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.SecondSample
open Penalised.Local BestWidth DropCuts BestCount

variable {W : Path} {S : Set ℝ} {a b x L : ℝ} {l k : List Bin}

/-- l' has the best least squares fit to x²/2+W(x) among the partitions of [0,L) with m bins that use only
cuts of l. -/
def IsBestSub (L : ℝ) (l : List Bin) (m : ℕ) (W : Path) (l' : List Bin) : Prop :=
  Drops L l l' ∧ l'.length = m ∧
    ∀ k, Drops L l k → k.length = m → total (cost W 1 0 0) l' ≤ total (cost W 1 0 0) k

theorem on_wide (h : On S a b l) : ∃ d > 0, BestWidth.Wide d a b l := by
  induction h with
  | nil a => exact ⟨1,one_pos,.nil a⟩
  | @cons a b c l hab _ _ ih =>
    obtain ⟨d,hd,h⟩ := ih
    exact ⟨min d (b-a),lt_min hd (by linarith),.cons (by linarith [min_le_right d (b-a)]) (h.mono (min_le_left _ _))⟩

/-- Jensen's inequality in the form of tangents. -/
theorem jensen (h : On S a b l) (hx : 0 ≤ x) :
    x^2/4*(b-a)-x^3/6*l.length ≤ total (Penalised.Local.bias 1) l := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab _ _ ih =>
    simp only [total,List.map_cons,List.sum_cons,Penalised.Local.bias,one_pow,one_mul,List.length_cons] at ih ⊢
    have h0 : 0 < b-a := by linarith
    have : 0 ≤ (b-a-x)^2*(b-a+2*x) := by positivity
    push_cast; nlinarith

theorem on_bias (h : On S a b l) : 0 ≤ total (Penalised.Local.bias 1) l := by
  simpa using jensen h le_rfl

theorem on_noise (h : On S a b l) : 0 ≤ total (noise W) l := by
  obtain ⟨d,hd,h⟩ := on_wide h
  exact BestCount.Wide.noise_nonneg hd h

/-- One more cut. -/
theorem on_insert (W : Path) (h : On S a b l) (hx : x ∈ S) (h1 : a < x) (h2 : x < b) (h3 : x ∉ ends l) :
    ∃ k, On S a b k ∧ k.length = l.length+1 ∧ total (cost W 1 0 0) k ≤ total (cost W 1 0 0) l := by
  induction h with
  | nil => linarith
  | @cons a b c l hab hb ht ih =>
    have hne : x ≠ b := fun e => h3 ⟨(a,b),by simp,e.symm⟩
    rcases lt_or_gt_of_ne hne with g|g
    · refine ⟨(a,x)::(x,b)::l,.cons h1 hx (.cons g hb ht),rfl,?_⟩
      have := cut_fits W h1 g
      simp only [total,List.map_cons,List.sum_cons]; linarith
    · obtain ⟨k,g1,g2,g3⟩ := ih g h2 fun ⟨e,he,hx⟩ => h3 ⟨e,by simp [he],hx⟩
      refine ⟨(a,b)::k,.cons hab hb g1,by simp [g2],?_⟩
      simp only [total,List.map_cons,List.sum_cons] at g3 ⊢; linarith

theorem on_ends (h : On S a b l) : (∀ x ∈ ends l, a < x ∧ x ≤ b ∧ x ∈ S) ∧ (l.map Prod.snd).Nodup := by
  induction h with
  | nil => simp [ends]
  | @cons a b c l hab hb ht ih =>
    have hbc := ht.le
    refine ⟨?_,?_⟩
    · rintro x ⟨e,he,rfl⟩
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨hab,hbc,hb⟩
      · obtain ⟨g1,g2,g3⟩ := ih.1 _ ⟨e,he,rfl⟩
        exact ⟨hab.trans g1,g2,g3⟩
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨fun hm => ?_,ih.2⟩
      obtain ⟨e,he,h⟩ := List.mem_map.mp hm
      exact (ih.1 _ ⟨e,he,h⟩).1.false

theorem on_last (h : On S a b l) (hab : a < b) : b ∈ ends l := by
  induction h with
  | nil => exact absurd hab (lt_irrefl _)
  | @cons a b c l h1 hb ht ih =>
    rcases ht.le.eq_or_lt with g|g
    · exact ⟨(a,b),by simp,g⟩
    · obtain ⟨e,he,hx⟩ := ih g
      exact ⟨e,by simp [he],hx⟩

/-- **More bins fit at least as well.** -/
theorem on_refine (W : Path) (hab : a < b) (hk : On S a b k) (n : ℕ) (hl : On S a b l) (hn : l.length+n = k.length) :
    ∃ l', On S a b l' ∧ l'.length = k.length ∧ total (cost W 1 0 0) l' ≤ total (cost W 1 0 0) l := by
  classical
  induction n generalizing l with
  | zero => exact ⟨l,hl,hn,le_rfl⟩
  | succ n ih =>
    have hc : (l.map Prod.snd).toFinset.card < (k.map Prod.snd).toFinset.card := by
      rw [List.toFinset_card_of_nodup (on_ends hl).2,List.toFinset_card_of_nodup (on_ends hk).2]
      simp; omega
    obtain ⟨x,h1,h2⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    have h1 : x ∈ ends k := by simpa [ends] using h1
    have h2 : x ∉ ends l := by simpa [ends] using h2
    obtain ⟨g1,g2,g3⟩ := (on_ends hk).1 x h1
    have g4 : x < b := lt_of_le_of_ne g2 fun e => h2 (e ▸ on_last hl hab)
    obtain ⟨l1,p1,p2,p3⟩ := on_insert W hl g3 g1 g4 h2
    obtain ⟨l2,q1,q2,q3⟩ := ih p1 (by omega)
    exact ⟨l2,q1,q2,q3.trans p3⟩

/-- There are only finitely many partitions with given cuts. -/
theorem on_finite (hS : S.Finite) (a b : ℝ) : {l | On S a b l}.Finite := by
  have hT : (insert a S).Finite := hS.insert a
  have key (a' : ℝ) (l : List Bin) (h : On S a' b l) (ha : a' ∈ insert a S) : ∀ e ∈ l, e ∈ insert a S ×ˢ S := by
    induction h with
    | nil => simp
    | @cons a1 b1 c l h1 hb ht ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨ha,hb⟩
      · exact ih (mem_insert_of_mem _ hb) e he
  have hf := (hT.prod hS)
  let F := hf.toFinset
  refine (List.finite_toSet (F.powerset.toList.flatMap fun s => s.toList.permutations)).subset fun l hl => ?_
  have hn : l.Nodup := List.Nodup.of_map _ (on_ends hl).2
  classical
  simp only [List.mem_flatMap,Finset.mem_toList,Finset.mem_powerset,List.mem_permutations,mem_ofPred_eq]
  refine ⟨l.toFinset,fun e he => ?_,(List.toFinset_toList hn).symm⟩
  exact hf.mem_toFinset.mpr (key a l hl (mem_insert _ _) e (by simpa using he))

theorem ends_finite (l : List Bin) : (ends l).Finite := by
  classical
  refine ((l.map Prod.snd).toFinset.finite_toSet).subset ?_
  rintro x ⟨e,he,rfl⟩
  simp only [Finset.mem_coe,List.mem_toFinset]
  exact List.mem_map_of_mem he

/-- A best fit exists for every number of bins that is possible. -/
theorem exists_bestSub (W : Path) (hk : Drops L l k) : ∃ l', IsBestSub L l k.length W l' := by
  have hf : {l' | Drops L l l' ∧ l'.length = k.length}.Finite := (on_finite (ends_finite l) 0 L).subset fun _ h => h.1
  obtain ⟨l',h1,h2⟩ := hf.exists_minimalFor (total (cost W 1 0 0)) _ ⟨k,hk,rfl⟩
  refine ⟨l',h1.1,h1.2,fun j hj hn => ?_⟩
  rcases le_total (total (cost W 1 0 0) l') (total (cost W 1 0 0) j) with g|g
  · exact g
  · exact h2 ⟨hj,hn⟩ g
end OracleCount.SecondSample
