import Std

/-! Positive gap words describe finite increasing integer rulers up to translation. -/
namespace LMRuler

def Positive (g : List Nat) : Prop := ∀ a ∈ g, 0 < a

def marks (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: t => x :: marks (x + a) t

/-- Includes the empty prefix. -/
def hit : List Nat → Nat → Bool
  | [], d => d == 0
  | a :: t, d => d == 0 || (decide (a ≤ d) && hit t (d - a))

def start (a : Nat) (t : List Nat) (d : Nat) : Nat :=
  if a ≤ d ∧ hit t (d-a) then 1 else 0

/-- One occurrence for each left endpoint admitting the indicated right endpoint. -/
def reps : List Nat → Nat → Nat
  | [], _ => 0
  | a :: t, d => start a t d + reps t d

def LM (g : List Nat) : Prop :=
  Positive g ∧ ∀ d, 0 < d → reps g d < d

def Minimum (n diameter : Nat) : Prop :=
  (∃ g, LM g ∧ g.length + 1 = n ∧ g.sum = diameter) ∧
  ∀ g, LM g → g.length + 1 = n → diameter ≤ g.sum

theorem marks_ge (g : List Nat) (x y : Nat) (hy : y ∈ marks x g) : x ≤ y := by
  induction g generalizing x with
  | nil => simp [marks] at hy; omega
  | cons a t ih =>
    simp only [marks, List.mem_cons] at hy
    rcases hy with rfl | h
    · omega
    · have := ih (x+a) h
      omega

theorem marks_strict (g : List Nat) (x : Nat) (hp : Positive g) :
    (marks x g).Pairwise (· < ·) := by
  induction g generalizing x with
  | nil => simp [marks]
  | cons a t ih =>
    have ha := hp a (by simp)
    refine List.pairwise_cons.mpr ⟨?_, ih _ (fun b hb => hp b (.tail _ hb))⟩
    intro y hy
    have := marks_ge t (x+a) y hy
    omega

theorem marks_complete (x : Nat) (xs : List Nat) (hs : (x::xs).Pairwise (· < ·)) :
    ∃ g, Positive g ∧ marks x g = x::xs := by
  induction xs generalizing x with
  | nil => exact ⟨[], by simp [Positive], rfl⟩
  | cons y ys ih =>
    obtain ⟨hxy, ht⟩ := List.pairwise_cons.mp hs
    have h := hxy y (by simp)
    obtain ⟨g, hp, hg⟩ := ih y ht
    refine ⟨(y-x)::g, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · exact hp b hb
    · simp [marks, show x+(y-x)=y by omega, hg]

theorem hit_iff (g : List Nat) (x d : Nat) :
    hit g d = true ↔ x+d ∈ marks x g := by
  induction g generalizing x d with
  | nil => simp [hit, marks]
  | cons a t ih =>
    simp only [hit, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      decide_eq_true_eq, marks, List.mem_cons]
    by_cases h : a ≤ d
    · rw [ih (x+a) (d-a), show x+a+(d-a)=x+d by omega]
      simp [h]
    · have hn : x+d ∉ marks (x+a) t := fun hm => by
        have := marks_ge t (x+a) (x+d) hm
        omega
      simp [h, hn]

def pairCount : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, d => (if x+d ∈ xs then 1 else 0) + pairCount xs d

theorem pairCount_marks (g : List Nat) (x d : Nat) :
    pairCount (marks x g) d = reps g d := by
  induction g generalizing x with
  | nil => simp [marks, pairCount, reps]
  | cons a t ih =>
    simp only [marks, pairCount, reps, ih, start]
    by_cases h : a ≤ d
    · have he : x + a + (d - a) = x + d := by omega
      have hh := hit_iff t (x+a) (d-a)
      simp only [he] at hh
      simp [h, hh]
    · have hn : x+d ∉ marks (x+a) t := fun hm => by
        have := marks_ge t (x+a) (x+d) hm
        omega
      simp [hn, h]

theorem hit_zero (g : List Nat) : hit g 0 = true := by cases g <;> simp [hit]

theorem reps_le_length (g : List Nat) (d : Nat) : reps g d ≤ g.length := by
  induction g with
  | nil => simp [reps]
  | cons a t ih =>
    simp only [reps, List.length_cons, start]
    split <;> omega

theorem count_le_reps (g : List Nat) (d : Nat) : g.count d ≤ reps g d := by
  induction g with
  | nil => simp [reps]
  | cons a t ih =>
    by_cases he : a=d
    · subst a
      simp [reps, start, hit_zero, List.count_cons, Nat.add_comm, ih]
    · simp [List.count_cons, he, reps]
      omega

theorem hit_mono (s t : List Nat) (d : Nat) (h : hit s d = true) :
    hit (s ++ t) d = true := by
  induction s generalizing d with
  | nil =>
    simp [hit] at h
    subst d
    exact hit_zero t
  | cons a s ih =>
    simp only [List.cons_append, hit, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    exact h.elim Or.inl (fun ⟨ha,hb⟩ => Or.inr ⟨ha,ih _ hb⟩)

theorem reps_mono (s t : List Nat) (d : Nat) : reps s d ≤ reps (s ++ t) d := by
  induction s with
  | nil => simp [reps]
  | cons a s ih =>
    simp only [List.cons_append, reps, start]
    by_cases h : a ≤ d ∧ hit s (d-a)
    · have hh := hit_mono s t _ h.2
      simp [h, h.1, hh, ih]
    · simp [h]; omega

theorem lm_prefix {s t : List Nat} (h : LM (s ++ t)) : LM s :=
  ⟨fun a ha => h.1 a (List.mem_append_left _ ha),
   fun d hd => Nat.lt_of_le_of_lt (reps_mono s t d) (h.2 d hd)⟩

def small (t : Nat) (g : List Nat) : Nat := g.countP (fun a => decide (a < t))
def loss (t : Nat) (g : List Nat) : Nat := (g.map (fun a => t-a)).sum

def capacity : Nat → Nat
  | 0 => 0
  | t+1 => capacity t + (t-1)

def allowance : Nat → Nat
  | 0 => 0
  | t+1 => allowance t + capacity (t+1)

theorem small_succ (t : Nat) (g : List Nat) :
    small (t+1) g = small t g + g.count t := by
  induction g with
  | nil => simp [small]
  | cons a s ih =>
    simp only [small, List.countP_cons, List.count_cons, decide_eq_true_eq,
      beq_iff_eq] at ih ⊢
    split <;> split <;> split <;> omega

theorem small_bound {g : List Nat} (h : LM g) (t : Nat) : small t g ≤ capacity t := by
  induction t with
  | zero => simp [small, capacity]
  | succ t ih =>
    rw [small_succ, capacity]
    have hc : g.count t ≤ t-1 := by
      cases t with
      | zero =>
        have hn : 0 ∉ g := fun hm => Nat.lt_irrefl _ (h.1 _ hm)
        simp [List.count_eq_zero.mpr hn]
      | succ t => have := h.2 (t+1) (by omega); have := count_le_reps g (t+1); omega
    omega

theorem loss_succ (t : Nat) (g : List Nat) :
    loss (t+1) g = loss t g + small (t+1) g := by
  induction g with
  | nil => simp [loss,small]
  | cons a s ih =>
    simp only [loss, small, List.map_cons, List.sum_cons, List.countP_cons,
      decide_eq_true_eq] at ih ⊢
    split <;> omega

theorem lower_bound {g : List Nat} (h : LM g) (q : Nat) :
    q * g.length ≤ g.sum + allowance q := by
  have hz (s : List Nat) : loss 0 s = 0 := by
    induction s with
    | nil => rfl
    | cons a s ih => simpa [loss] using ih
  have h₁ : loss q g ≤ allowance q := by
    induction q with
    | zero => simp [hz, allowance]
    | succ t ih =>
      rw [loss_succ, allowance]
      exact Nat.add_le_add ih (small_bound h (t+1))
  have h₂ (s : List Nat) : q*s.length ≤ s.sum + loss q s := by
    induction s with
    | nil => simp [loss]
    | cons a s ih =>
      simp only [List.length_cons, Nat.mul_succ, List.sum_cons, loss, List.map_cons] at *
      omega
  have := h₂ g
  omega

end LMRuler
