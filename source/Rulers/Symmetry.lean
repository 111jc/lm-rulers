import Rulers.Checker

namespace LMRuler

@[simp] theorem sum_append_nat (s t : List Nat) : (s++t).sum = s.sum+t.sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih, Nat.add_assoc]

@[simp] theorem sum_reverse_nat (s : List Nat) : s.reverse.sum = s.sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [ih, Nat.add_comm]

/-- A symmetric ruler has a palindromic gap word. -/
def SymMinimum (n D : Nat) : Prop :=
  (∃ g : List Nat, LM g ∧ g.reverse = g ∧ g.length+1 = n ∧ g.sum = D) ∧
  ∀ g : List Nat, LM g → g.reverse = g → g.length+1 = n → D ≤ g.sum

def reflectWord (middle half : List Nat) : List Nat :=
  half.reverse ++ middle ++ half

theorem split_palindrome {g : List Nat} (h : g.reverse = g) :
    ∃ half middle, g = reflectWord middle half ∧
      half.length = g.length/2 ∧ middle.length = g.length%2 := by
  let k := g.length/2
  let e := g.length%2
  have hk : k ≤ g.length := by dsimp [k]; omega
  have hu : g.length-k = k+e := by dsimp [k,e]; omega
  have hd : (g.take k).reverse = g.drop (k+e) := by rw [List.reverse_take, h, hu]
  refine ⟨(g.take k).reverse, (g.drop k).take e, ?_, ?_, ?_⟩
  · unfold reflectWord
    rw [List.reverse_reverse, hd, List.append_assoc, ← List.drop_drop,
      List.take_append_drop, List.take_append_drop]
  · simp [List.length_take, Nat.min_eq_left hk, k]
  · simp only [List.length_take, List.length_drop]
    dsimp [k,e]
    omega

theorem lm_suffix {s t : List Nat} (h : LM (s++t)) : LM t := by
  induction s with
  | nil => simpa using h
  | cons a s ih =>
    apply ih
    refine ⟨fun b hb => h.1 b (.tail _ hb), fun d hd => ?_⟩
    have := h.2 d hd
    simp only [List.cons_append, reps] at this
    omega

theorem gap_ge_two {g : List Nat} (h : LM g) {a : Nat} (ha : a ∈ g) : 2 ≤ a := by
  have hp := h.1 a ha
  have hc := h.2 1 (by decide)
  have hn := count_le_reps g 1
  have hz : g.count 1 = 0 := by omega
  have hn' := List.count_eq_zero.mp hz
  by_cases he : a=1
  · exact False.elim (hn' (he ▸ ha))
  · omega

/-- Number of half-word slots available at distances strictly below t. -/
def halfCap : Nat → Nat
  | 0 => 0
  | t+1 => halfCap t + (t-1)/2

def halfAllowance : Nat → Nat
  | 0 => 0
  | t+1 => halfAllowance t + halfCap (t+1)

theorem half_lower {s mid : List Nat} (h : LM (reflectWord mid s)) (q : Nat) :
    q*s.length ≤ s.sum + halfAllowance q := by
  have hcount (d : Nat) : s.count d ≤ (d-1)/2 := by
    have hn := count_le_reps (reflectWord mid s) d
    simp only [reflectWord, List.count_append, List.count_reverse] at hn
    cases d with
    | zero =>
      have hpos (hm : 0 ∈ s) := h.1 0 (by simp [reflectWord,hm])
      have hnone : 0 ∉ s := fun hm => Nat.lt_irrefl _ (hpos hm)
      simp [List.count_eq_zero.mpr hnone]
    | succ d =>
      have hd := h.2 (d+1) (by omega)
      unfold reflectWord at hd
      omega
  have hs (t : Nat) : small t s ≤ halfCap t := by
    induction t with
    | zero => simp [small, halfCap]
    | succ t ih => rw [small_succ, halfCap]; exact Nat.add_le_add ih (hcount t)
  have hl : loss q s ≤ halfAllowance q := by
    induction q with
    | zero =>
      have hz (l : List Nat) : loss 0 l = 0 := by
        induction l with
        | nil => rfl
        | cons a t ih => simpa [loss] using ih
      simp [halfAllowance, hz]
    | succ t ih => rw [loss_succ, halfAllowance]; exact Nat.add_le_add ih (hs _)
  have hg (l : List Nat) : q*l.length ≤ l.sum + loss q l := by
    induction l with
    | nil => simp [loss]
    | cons a t ih =>
      simp only [List.length_cons, Nat.mul_succ, List.sum_cons, loss, List.map_cons] at *
      omega
  have := hg s
  omega

theorem symmetric_lower {g : List Nat} (h : LM g) (hs : g.reverse = g) (q : Nat) :
    2*(q*(g.length/2)) + 2*(g.length%2) ≤ g.sum + 2*halfAllowance q := by
  obtain ⟨s, mid, he, hk, hm⟩ := split_palindrome hs
  have hl := half_lower (he ▸ h) q
  have hmid : 2*mid.length ≤ mid.sum := by
    have hh : ∀ a ∈ mid, 2 ≤ a := fun a ha => gap_ge_two h (he ▸ by simp [reflectWord,ha])
    clear he hk hm hl
    induction mid with
    | nil => simp
    | cons a t ih =>
      have ha := hh a (by simp)
      have ht := ih (fun b hb => hh b (.tail _ hb))
      simp only [List.length_cons, List.sum_cons]
      omega
  have he' : g.sum = s.sum + mid.sum + s.sum := by rw [he]; simp [reflectWord, Nat.add_assoc]
  rw [← hk, ← hm]
  omega

theorem cap_parity_gap (q : Nat) : 2*halfCap q ≤ capacity q := by
  induction q with
  | zero => decide
  | succ t ih =>
    rw [halfCap, capacity]
    omega

theorem cap_parity_gap_two {q : Nat} (hq : 5 ≤ q) :
    2*halfCap q + 2 ≤ capacity q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases he : q+1=5
    · rw [he]; decide
    · have := ih (by omega)
      rw [halfCap, capacity]; omega

/-- At every ordinary supporting slope at least 5, two distinct odd gap capacities
    already force a strict loss, even after the centre is allocated optimally. -/
theorem parity_slack {q : Nat} (hq : 5 ≤ q) :
    2*halfAllowance q + (q-2) < allowance q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases he : q+1=5
    · rw [he]; decide
    · have := ih (by omega)
      have := cap_parity_gap_two (q:=q+1) hq
      rw [halfAllowance, allowance]; omega

def SymGreedyAt (n : Nat) : Prop :=
  ∃ (g : List Nat) (q : Nat), LM g ∧ g.reverse = g ∧ g.length+1 = n ∧
    2 ≤ q ∧ capacity q ≤ g.length ∧ g.length < capacity (q+1) ∧
    q*g.length = g.sum + allowance q

theorem symmetry_at_greedy_bound (n : Nat) :
    SymGreedyAt n ↔ n=1 ∨ n=2 ∨ n=4 ∨ n=6 := by
  constructor
  · rintro ⟨g,q,hl,hs,hn,hq,hc,hc',he⟩
    have h := symmetric_lower hl hs q
    have hdiv : g.length = 2*(g.length/2)+g.length%2 := by omega
    have hm : q*g.length = 2*(q*(g.length/2))+q*(g.length%2) := by
      conv => lhs; rw [hdiv, Nat.mul_add]; rw [Nat.mul_left_comm]
    by_cases hbig : 5 ≤ q
    · have hh := parity_slack hbig
      rcases (show g.length%2=0 ∨ g.length%2=1 by omega) with hp | hp <;>
        simp only [hp, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h hm <;> omega
    · rcases (show q=2 ∨ q=3 ∨ q=4 by omega) with rfl | rfl | rfl <;>
        simp only [capacity,halfCap,halfAllowance,allowance, Nat.reduceSub,
          Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hc hc' h he <;> omega
  · intro hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨[], 2, isLM_sound (by decide), by decide, by decide, by decide,
        by decide, by decide, by decide⟩
    · exact ⟨[2], 3, isLM_sound (by decide), by decide, by decide, by decide,
        by decide, by decide, by decide⟩
    · exact ⟨[3,2,3], 4, isLM_sound (by decide), by decide, by decide, by decide,
        by decide, by decide, by decide⟩
    · exact ⟨[4,3,2,3,4], 4, isLM_sound (by decide), by decide, by decide, by decide,
        by decide, by decide, by decide⟩

end LMRuler
