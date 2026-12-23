/-! Counterexample search by compiled evaluation, run by Plausible.

`Score p` is positive exactly when `p` is false, and otherwise measures how
near `p` is to failing, as in search-based testing. `Space α` enumerates the
small elements of `α` and moves between neighbors. A point that the search
returns proves nothing until Lean checks it. -/

namespace Refute

class Score (p : Prop) where
  /-- The number of hypotheses satisfied in order, then the violation. -/
  score : ℕ × ℤ

instance (priority := low) {p : Prop} [Decidable p] : Score p := ⟨0, if p then 0 else 1⟩
instance (a b : ℕ) : Score (a ≤ b) := ⟨0, a - b⟩
instance (a b : ℕ) : Score (a < b) := ⟨0, a - b + 1⟩
instance (a b : ℕ) : Score (a = b) := ⟨0, |(a - b : ℤ)|⟩
instance (a b : ℤ) : Score (a ≤ b) := ⟨0, a - b⟩
instance (a b : ℤ) : Score (a < b) := ⟨0, a - b + 1⟩
instance (a b : ℤ) : Score (a = b) := ⟨0, |a - b|⟩
instance {w : ℕ} (a b : BitVec w) : Score (a ≤ b) := ⟨0, a.toNat - b.toNat⟩
instance {w : ℕ} (a b : BitVec w) : Score (a < b) := ⟨0, a.toNat - b.toNat + 1⟩
instance (p q : Prop) [Score p] [Score q] : Score (p ∧ q) :=
  ⟨0, max (Score.score p).2 (Score.score q).2⟩
instance {p : Prop} {q : p → Prop} [Decidable p] [Score p] [∀ h, Score (q h)] :
    Score (∀ h : p, q h) :=
  ⟨if h : p then ((Score.score (q h)).1 + 1, (Score.score (q h)).2)
    else (0, -(Score.score p).2)⟩

def next (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
/-- A number below `n` from the high bits of the state `s`. -/
def pick (s n : ℕ) : ℕ := s / 2 ^ 24 % n

class Space (α : Type) where
  /-- At most `n` elements, the smallest first. -/
  box : ℕ → List α
  random : ℕ → α
  move : ℕ → α → α
  /-- A Lean term for the element. -/
  term : α → String

instance : Space Unit := ⟨fun _ => [()], fun _ => (), fun _ => id, fun _ => "()"⟩

/-- Numbers stay small, since recursion on a large one exhausts the stack. -/
instance : Space ℕ where
  box := List.range
  random s := pick s (2 ^ pick (next s) 12)
  move s x := match pick s 6 with
    | 0 => x + 1 | 1 => x - 1 | 2 => if x < 2048 then 2 * x else x | 3 => x / 2
    | 4 => x + pick (next s) 16 | _ => x - pick (next s) 16
  term := toString

instance : Space ℤ where
  box n := (List.range n).map fun i => if i % 2 = 0 then -(i / 2 : ℤ) else (i + 1) / 2
  random s := (Space.random s : ℕ) * (if pick (next (next s)) 2 = 0 then 1 else -1)
  move s x := match pick s 5 with
    | 0 => x + 1 | 1 => x - 1 | 2 => if |x| < 2048 then 2 * x else x | 3 => x / 2 | _ => -x
  term x := s!"({x})"

instance {w : ℕ} : Space (BitVec w) where
  box n := if 2 ^ w ≤ n then (List.range (2 ^ w)).map (BitVec.ofNat w) else
    (List.range (n / 4)).flatMap fun i =>
      [.ofNat w i, -1 - .ofNat w i, .ofNat w (2 ^ (w - 1) + i), .ofNat w (2 ^ (w - 1) - 1 - i)]
  random s := .ofNat w (pick s (2 ^ pick (next s) (w + 1)))
  move s x := match pick s 4 with
    | 0 => x + 1 | 1 => x - 1 | 2 => x ^^^ .ofNat w (2 ^ pick (next s) (w + 1)) | _ => -x
  term x := s!"({x.toNat}#{w})"

instance (priority := low) {α : Type} [FinEnum α] [Repr α] [Inhabited α] : Space α :=
  let all := (FinEnum.toList α).toArray
  { box := fun n => (all.toList).take n
    random := fun s => all.getD (pick s all.size) default
    move := fun s _ => all.getD (pick s all.size) default
    term := fun x => s!"({(repr x).pretty 100000})" }

instance : FinEnum Bool := .ofList [false, true] (by decide)
instance (n : ℕ) : FinEnum (ZMod (n + 1)) := inferInstanceAs (FinEnum (Fin (n + 1)))

instance {α β : Type} [Space α] [Space β] : Space (α × β) where
  box n := ((Space.box n : List α).product (Space.box n : List β))
  random s := (Space.random s, Space.random (next (next s)))
  move s x := if pick s 2 = 0 then (Space.move (next s) x.1, x.2)
    else (x.1, Space.move (next s) x.2)
  term x := s!"({Space.term x.1}, {Space.term x.2})"

/-- The lists of length at most `k` over `letters`. -/
def words {α : Type} (letters : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => [] :: (words letters k).flatMap fun l => letters.map (· :: l)

instance {α : Type} [Space α] : Space (List α) where
  box n := ((words (Space.box 4 : List α) (Nat.log 4 (n + 1))).take n)
  random s := (List.range (pick s 8)).map fun i => Space.random (next^[i + 1] s)
  move s l :=
    let i := pick (next s) (l.length + 1)
    match pick s 4 with
    | 0 => l.insertIdx i (Space.random (next (next s)))
    | 1 => l.eraseIdx i
    | 2 => l.modify i (Space.move (next (next s)))
    | _ => l.drop i ++ l.take i
  term l := "[" ++ ", ".intercalate (l.map Space.term) ++ "]"

instance {α : Type} [Space α] : Space (Array α) where
  box n := (Space.box n : List (List α)).map List.toArray
  random s := (Space.random s : List α).toArray
  move s x := (Space.move s x.toList).toArray
  term x := "#" ++ Space.term x.toList

instance {n : ℕ} {α : Type} [Space α] [Inhabited α] : Space (Fin n → α) where
  box m := ((List.replicate n (Space.box 3 : List α)).sections.take m).map
    fun l i => l.getD i default
  random s i := Space.random (next^[i + 1] s)
  move s f := let i := pick s n
    fun j => if j.val = i then Space.move (next s) (f j) else f j
  term f := "![" ++ ", ".intercalate ((List.ofFn f).map Space.term) ++ "]"

instance {α : Type} [FinEnum α] [Space α] [Inhabited α] : Space (Finset α) :=
  let all := FinEnum.toList α
  let points := all.toArray
  let point := fun s => points.getD (pick s points.size) default
  let toggle := fun (X : Finset α) x => if x ∈ X then X.erase x else insert x X
  { box := fun n => (FinEnum.Finset.enum (all.take (Nat.log 2 n)))
    random := fun s => (all.zipIdx.filter fun x =>
      pick (next^[x.2 + 2] s) points.size < pick s (points.size + 1)).map (·.1) |>.toFinset
    move := fun s X =>
      let x := point (next s)
      let y := point (next (next s))
      if pick s 4 = 0 ∨ (x ∈ X ↔ y ∈ X) then toggle X x else toggle (toggle X x) y
    term := fun X =>
      "{" ++ ", ".intercalate ((all.filter (· ∈ X)).map Space.term) ++ "}" }

/-- The first violating point of the box, and the default point otherwise. -/
def scan {α : Type} [Space α] (f : α → ℕ × ℤ) (n seed : ℕ) : α :=
  ((Space.box n).find? fun x => 0 < (f x).2).getD (Space.random seed)

/-- The point of the box with the largest violation. -/
def best {α : Type} [Space α] (f : α → ℕ × ℤ) (n seed : ℕ) : α :=
  let scored := (Space.box n).map fun x => ((f x).2, x)
  (scored.foldl (fun a b => if a.1 < b.1 then b else a)
    ((f (Space.random seed)).2, Space.random seed)).2

/-- Local search that accepts every move that does not lower the score, and
ends once the violation exceeds `enough`. -/
def climb {α : Type} [Space α] (f : α → ℕ × ℤ) (steps : ℕ) (enough : ℤ) (seed : ℕ) : α :=
  let start := Space.random seed
  go steps (next seed) start (f start)
where
  go : ℕ → ℕ → α → ℕ × ℤ → α
  | 0, _, x, _ => x
  | k + 1, s, x, v =>
    if enough < v.2 then x else
      let y := Space.move s x
      let w := f y
      if v.1 < w.1 ∨ (v.1 = w.1 ∧ v.2 ≤ w.2) then go k (next (next (next s))) y w
      else go k (next (next (next s))) x v

/-- A point that Plausible obtains from a search rather than at random. -/
structure Found {α : Type} [Space α] (search : ℕ → α) where
  point : α

instance {α : Type} [Space α] (search : ℕ → α) : Repr (Found search) :=
  ⟨fun x _ => Space.term x.point⟩
instance {α : Type} [Space α] (search : ℕ → α) : Plausible.Shrinkable (Found search) := {}
set_option linter.deprecated false in
instance {α : Type} [Space α] (search : ℕ → α) : Plausible.SampleableExt (Found search) :=
  Plausible.SampleableExt.mkSelfContained do
    let a ← Plausible.SampleableExt.interpSample ℕ
    let b ← Plausible.SampleableExt.interpSample ℕ
    return ⟨search (next (101 * a + b))⟩

end Refute
