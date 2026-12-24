import Mathlib

/-!
# YangMills.Grading

The combinatorial content of the grading in the representation label
(`j` for `SU(2)`, the number of columns `d = ∑ pᵢ` for `SU(n)`):

* `Step a b`  -- one application of the plaquette operator carries a link
  from level `a` to level `b`, and by at most one column;
* `Reach N a b` -- `b` is reached from `a` in `N` steps;
* `reach_le` -- `Reach N a b → b ≤ a + N`;
* `reach_zero_le` -- `Reach N 0 b → b ≤ N`.

The consequence for the cut is the order statement of the note: after `N`
applications of the plaquette operator every link carries level at most `N`,
so a state of the level-`L` cut is all that an order-`L` computation visits.
-/

namespace YangMills

/-- One step of the ladder: the level moves by one column, up or down. -/
def Step (a b : ℕ) : Prop := b + 1 = a ∨ b = a + 1

/-- `Reach N a b`: `b` is reached from `a` in `N` steps. -/
inductive Reach : ℕ → ℕ → ℕ → Prop
  | refl (a : ℕ) : Reach 0 a a
  | step {N a b c : ℕ} : Reach N a b → Step b c → Reach (N + 1) a c

@[simp] theorem step_iff (a b : ℕ) : Step a b ↔ b + 1 = a ∨ b = a + 1 := Iff.rfl

theorem reach_zero_zero : Reach 0 0 0 := Reach.refl 0

/-- A step changes the level by at most one: the reachability bound. -/
theorem reach_le {N a b : ℕ} (h : Reach N a b) : b ≤ a + N := by
  induction h with
  | refl a => simp
  | @step N a b c _ hstep ih =>
      rcases hstep with h1 | h2
      · omega
      · omega

/-- Starting from the vacuum (`a = 0`), `N` steps reach level at most `N`. -/
theorem reach_zero_le {N b : ℕ} (h : Reach N 0 b) : b ≤ N := by
  have := reach_le h
  simpa using this

/-- `N` steps reach level `b` only if `b ≤ N`; the level-`L` cut therefore
contains every state visited by an order-`L` computation. -/
theorem reach_zero_le_of_le {N L b : ℕ} (h : Reach N 0 b) (hL : N ≤ L) : b ≤ L :=
  le_trans (reach_zero_le h) hL

theorem reach_trans {N M a b c : ℕ} (h1 : Reach N a b) (h2 : Reach M b c) :
    Reach (N + M) a c := by
  induction h2 with
  | refl _ => simpa using h1
  | @step M' b' d e hrec hstep ih =>
      exact Reach.step (N := N + M') (ih h1) hstep

end YangMills
