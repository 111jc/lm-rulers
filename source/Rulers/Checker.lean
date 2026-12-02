import Rulers.Theory

/-! Exact base-B arithmetic checks all small difference multiplicities in one pass. -/
namespace LMRuler

def encode (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m+1, f => f 0 + B * encode B m (fun d => f (d+1))

private theorem encode_top (B m : Nat) (f : Nat → Nat) :
    encode B (m+1) f = encode B m f + B^m * f m := by
  induction m generalizing f with
  | zero => simp [encode]
  | succ m ih =>
    change f 0 + B * encode B (m+1) (fun d => f (d+1)) =
      (f 0 + B * encode B m (fun d => f (d+1))) + B^(m+1) * f (m+1)
    rw [ih, Nat.mul_add, Nat.pow_succ]
    ac_rfl

private theorem encode_lt (B m : Nat) (f : Nat → Nat) (hf : ∀ d, f d < B) :
    encode B m f < B^m := by
  induction m with
  | zero => simp [encode]
  | succ m ih =>
    rw [encode_top, Nat.pow_succ]
    calc encode B m f + B^m*f m < B^m + B^m*f m := Nat.add_lt_add_right ih _
         _ = B^m*(f m+1) := by rw [Nat.mul_succ, Nat.add_comm]
         _ ≤ B^m*B := Nat.mul_le_mul_left _ (hf m)

private theorem encode_add (B m : Nat) (f g : Nat → Nat) :
    encode B m (fun d => f d + g d) = encode B m f + encode B m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [encode]
    rw [ih (fun d => f (d+1)) (fun d => g (d+1)), Nat.mul_add]
    omega

def shifted (a : Nat) (f : Nat → Nat) (d : Nat) : Nat :=
  if a ≤ d then f (d-a) else 0

private theorem encode_shift (B m a : Nat) (f : Nat → Nat) (hf : ∀ d, f d < B) :
    encode B m (shifted a f) = (B^a * encode B m f) % B^m := by
  induction a generalizing m with
  | zero =>
    have he : shifted 0 f = f := by funext d; simp [shifted]
    simp [he, Nat.mod_eq_of_lt (encode_lt B m f hf)]
  | succ a ih =>
    cases m with
    | zero => simp [encode]
    | succ m =>
      have hs : (fun d => shifted (a+1) f (d+1)) = shifted a f := by
        funext d; simp [shifted]
      change shifted (a+1) f 0 + B * encode B m (fun d => shifted (a+1) f (d+1)) = _
      rw [hs, ih]
      simp only [shifted, Nat.not_succ_le_zero, if_false, Nat.zero_add]
      rw [encode_top, Nat.pow_succ B a, Nat.pow_succ B m, Nat.mul_comm (B^a) B,
        Nat.mul_comm (B^m) B, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_add]
      have he : B^a * (B^m * f m) = B^m * (B^a * f m) := by ac_rfl
      rw [he, Nat.add_mul_mod_self_left]
      simp

def unitDigit (d : Nat) : Nat := if d = 0 then 1 else 0

private theorem encode_zero (B m : Nat) : encode B m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [encode, ih]

private theorem encode_unit (B m : Nat) : encode B (m+1) unitDigit = 1 := by
  simp [encode, unitDigit, encode_zero]

def indicator (g : List Nat) (d : Nat) : Nat := if hit g d then 1 else 0

private theorem start_shift (a : Nat) (t : List Nat) :
    start a t = shifted a (indicator t) := by
  funext d
  by_cases h : a ≤ d <;> simp [start, shifted, indicator, h]

private theorem indicator_cons (a : Nat) (t : List Nat) (ha : 0 < a) :
    indicator (a::t) = fun d => unitDigit d + start a t d := by
  funext d
  cases d with
  | zero => simp [indicator, hit_zero, unitDigit, start, Nat.not_le.mpr ha]
  | succ d => simp [indicator, hit, unitDigit, start]

/-- The first register counts prefixes (including the empty one). The second counts
    all nonempty contiguous blocks. Both are truncated to the first m digits. -/
def packed (B M : Nat) : List Nat → Nat × Nat
  | [] => (1, 0)
  | a::t =>
    let p := packed B M t
    let row := (B^a * p.1) % M
    (1 + row, p.2 + row)

theorem packed_correct (B m : Nat) (hb : 1 < B) (g : List Nat) (hp : Positive g) :
    packed B (B^(m+1)) g =
    (encode B (m+1) (indicator g), encode B (m+1) (reps g)) := by
  induction g with
  | nil =>
    have h : indicator [] = unitDigit := by funext d; simp [indicator, hit, unitDigit]
    rw [h, encode_unit]
    change (1,0) = (1, encode B (m+1) (fun _ => 0))
    rw [encode_zero]
  | cons a t ih =>
    have ha := hp a (by simp)
    have ht : Positive t := fun b h => hp b (.tail _ h)
    have hf (d : Nat) : indicator t d < B := by unfold indicator; split <;> omega
    have hr : encode B (m+1) (start a t) =
        B^a * encode B (m+1) (indicator t) % B^(m+1) := by
      rw [start_shift]; apply encode_shift _ _ _ _ hf
    have he : reps (a::t) = fun d => start a t d + reps t d := rfl
    rw [packed, ih ht, indicator_cons _ _ ha, he, encode_add, encode_add,
      encode_unit, hr]
    simp [Nat.add_comm]

def digitsOK (B : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | m+1, d, z => decide (z % B ≤ d-1) && digitsOK B m (d+1) (z/B)

theorem digits_sound (B m d : Nat) (f : Nat → Nat) (hf : ∀ i, f i < B)
    (h : digitsOK B m d (encode B m f) = true) :
    ∀ i, i < m → f i ≤ d+i-1 := by
  induction m generalizing d f with
  | zero => intro i hi; omega
  | succ m ih =>
    have hb : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    simp only [digitsOK, encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0),
      Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0), Nat.zero_add,
      Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have hh := ih (d+1) (fun j => f (j+1)) (fun j => hf _) h.2 i (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

def isLM (g : List Nat) : Bool :=
  let B := 8192
  let m := g.length+1
  decide (m ≤ B) && g.all (fun a => decide (0<a)) &&
    digitsOK B m 0 (packed B (B^m) g).2

theorem isLM_sound {g : List Nat} (h : isLM g = true) : LM g := by
  simp only [isLM, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hb,hp⟩,hc⟩ := h
  have hg : Positive g := hp
  rw [packed_correct _ _ (by decide) _ hg] at hc
  refine ⟨hg, ?_⟩
  intro d hd
  have hf (i : Nat) : reps g i < 8192 := by have := reps_le_length g i; omega
  by_cases hs : d < g.length+1
  · have := digits_sound 8192 _ 0 (reps g) hf hc d hs
    omega
  · have := reps_le_length g d
    omega

end LMRuler
