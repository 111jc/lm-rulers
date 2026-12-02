import Rulers.Symmetry

namespace LMRuler

theorem marks_length (x : Nat) (s : List Nat) : (marks x s).length=s.length+1 := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih => simp [marks, ih]

theorem marks_head (x : Nat) (s : List Nat) : (marks x s).head? = some x := by
  cases s <;> rfl

theorem marks_last (x : Nat) (s : List Nat) :
    (marks x s).getLast? = some (x+s.sum) := by
  induction s generalizing x with
  | nil => simp [marks]
  | cons a s ih =>
    simp [marks, List.getLast?_cons, ih, Nat.add_assoc]

theorem marks_snoc (x : Nat) (s : List Nat) (a : Nat) :
    marks x (s++[a]) = marks x s ++ [x+s.sum+a] := by
  induction s generalizing x with
  | nil => simp [marks]
  | cons b s ih => simp [marks, ih, Nat.add_assoc]

theorem marks_injective (x : Nat) (s t : List Nat) (h : marks x s = marks x t) : s=t := by
  have hn := congrArg List.length h
  simp only [marks_length] at hn
  induction s generalizing t x with
  | nil => cases t <;> simp_all
  | cons a s ih =>
    cases t with
    | nil => simp at hn
    | cons b t =>
      have ht := (List.cons.inj h).2
      have he := congrArg List.head? ht
      simp only [marks_head, Option.some.injEq, Nat.add_left_cancel_iff] at he
      subst b
      have eq := ih (x+a) t ht (by simp_all)
      rw [eq]

theorem reflect_marks (x y : Nat) (s : List Nat) :
    (marks x s).reverse.map (fun z => x+y+s.sum-z) = marks y s.reverse := by
  induction s generalizing x y with
  | nil => simp [marks]; omega
  | cons a s ih =>
    simp only [marks, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.sum_cons, marks_snoc, sum_reverse_nat]
    have h : x+y+(a+s.sum) = (x+a)+y+s.sum := by omega
    rw [h, ih]
    congr 2 <;> omega

/-- On normalized marks, reflection is the actual map x ↦ diameter − x. -/
theorem geometric_symmetry_iff (s : List Nat) :
    (marks 0 s).reverse.map (fun z => s.sum-z) = marks 0 s ↔ s.reverse = s := by
  have h := reflect_marks 0 0 s
  simp only [Nat.zero_add] at h
  rw [h]
  exact ⟨marks_injective _ _ _, fun he => congrArg (marks 0) he⟩

end LMRuler
