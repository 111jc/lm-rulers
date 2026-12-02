import Rulers.Symmetry

namespace LMRuler

def GreedyFixed (g : List Nat) : Prop :=
  LM g ∧ g.reverse=g ∧ ∃ q, 2 ≤ q ∧ capacity q ≤ g.length ∧
  g.length < capacity (q+1) ∧ q*g.length = g.sum + allowance q

def fixedWords : List (List Nat) :=
  [[], [2], [3,2,3], [4,3,2,3,4], [3,4,2,4,3]]

private def words : Nat → Nat → List (List Nat)
  | 0, D => if D=0 then [[]] else []
  | m+1, D => (List.range (D-1)).flatMap (fun i =>
      (words m (D-(i+2))).map (fun t => (i+2)::t))

private theorem words_complete (g : List Nat) (h : ∀ a ∈ g, 2 ≤ a) :
    g ∈ words g.length g.sum := by
  induction g with
  | nil => decide
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (.tail _ hb))
    simp only [List.length_cons, List.sum_cons, words, List.mem_flatMap, List.mem_range,
      List.mem_map]
    refine ⟨a-2,by omega,t,?_,?_⟩
    · simpa only [show a+t.sum-(a-2+2)=t.sum by omega] using ht
    · rw [show a-2+2=a by omega]

private def smallOK (m D : Nat) : Bool :=
  (words m D).all (fun g => !(g.reverse == g &&
    (List.range 6).all (fun i => decide (reps g (i+1) < i+1))) || fixedWords.contains g)

private theorem small_sound {g : List Nat} (hl : LM g) (hs : g.reverse=g)
    (h : smallOK g.length g.sum = true) : g ∈ fixedWords := by
  have hw := words_complete g (fun _ hm => gap_ge_two hl hm)
  have hh := List.all_eq_true.mp h g hw
  have hrep : (List.range 6).all (fun i => decide (reps g (i+1)<i+1)) = true :=
    List.all_eq_true.mpr (fun i _ => decide_eq_true (hl.2 _ (by omega)))
  simpa [hs,hrep] using hh

private theorem small_bounds (g : List Nat) (hg : GreedyFixed g) :
    (g.length=0 ∧ g.sum=0) ∨ (g.length=1 ∧ g.sum=2) ∨
    (g.length=3 ∧ g.sum=8) ∨ (g.length=5 ∧ g.sum=16) := by
  obtain ⟨hl,hs,q,hq,hc,hc',he⟩ := hg
  have hn := (symmetry_at_greedy_bound (g.length+1)).mp
    ⟨g,q,hl,hs,rfl,hq,hc,hc',he⟩
  have hmono : ∀ {a b}, a ≤ b → capacity a ≤ capacity b := by
    intro a b h
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [capacity]; omega
  have hq' : q ≤ 4 := by
    by_cases hh : q ≤ 4
    · exact hh
    have hm := hmono (a:=5) (b:=q) (by omega)
    have hc5 : capacity 5=6 := by decide
    omega
  rcases (show q=2 ∨ q=3 ∨ q=4 by omega) with rfl | rfl | rfl <;>
    simp only [capacity, allowance, Nat.reduceSub, Nat.reduceAdd] at hc hc' he <;> omega

theorem fixed_word_classification (g : List Nat) : GreedyFixed g ↔ g ∈ fixedWords := by
  constructor
  · intro hg
    apply small_sound hg.1 hg.2.1
    rcases small_bounds g hg with ⟨hm,hd⟩ | ⟨hm,hd⟩ | ⟨hm,hd⟩ | ⟨hm,hd⟩ <;>
      rw [hm,hd] <;> decide +kernel
  · intro h
    simp [fixedWords] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> refine ⟨isLM_sound (by decide), by decide, ?_⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    all_goals exact ⟨4, by decide⟩

/-- The published unrestricted construction is isolated as an explicit hypothesis
    for the interpretation in terms of *unrestricted* minimizers. -/
def OrdinaryAttainment (n : Nat) : Prop :=
  ∃ (s : List Nat) (q : Nat), LM s ∧ s.length+1=n ∧ 2 ≤ q ∧
    capacity q ≤ s.length ∧ s.length < capacity (q+1) ∧
    q*s.length = s.sum + allowance q

theorem fixed_optima_of_attainment (g : List Nat) (ha : OrdinaryAttainment (g.length+1)) :
    (LM g ∧ g.reverse=g ∧ Minimum (g.length+1) g.sum) ↔ g ∈ fixedWords := by
  rw [← fixed_word_classification]
  constructor
  · rintro ⟨hl,hs,hm⟩
    obtain ⟨s,q,hl',hn,hq,hc,hc',he⟩ := ha
    have heq : s.length=g.length := by omega
    have hlow := lower_bound hl q
    have hhigh := hm.2 s hl' hn
    rw [heq] at he hc hc'
    exact ⟨hl,hs,q,hq,hc,hc',by omega⟩
  · rintro ⟨hl,hs,q,_,_,_,he⟩
    refine ⟨hl,hs,⟨g,hl,rfl,rfl⟩,?_⟩
    intro s hh hn
    have hlow := lower_bound hh q
    rw [show s.length=g.length by omega] at hlow
    omega

end LMRuler
