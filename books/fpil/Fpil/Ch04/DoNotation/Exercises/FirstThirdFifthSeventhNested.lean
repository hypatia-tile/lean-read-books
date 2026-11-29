import Fpil.Ch04.DoNotation.Basic
open «4.1. One API, Many Applications»
open «4.2. The Monad Type Class»
open «4.3. Example: Arithmetic in Monads»
open «4.4. do-Notation for Monads»
/-!
# 4.4. `do`-Notation for Monads — Exercise 4.4.1 (2)

<https://lean-lang.org/functional_programming_in_lean/Monads/do--Notation-for-Monads/>

Rewrite `firstThirdFifthSeventh` using nested actions.
-/
namespace «4.4. do-Notation for Monads».Exercises.FirstThirdFifthSeventhNested

def firstThirdFifthSeventh {m : Type → Type } {α : Type} [Monad m] (lookup : List α → Nat → m α)
    (xs : List α) : m (α × α × α × α) := do
  pure ((← lookup xs 0), (← lookup xs 2), (← lookup xs 4), (← lookup xs 6))

end «4.4. do-Notation for Monads».Exercises.FirstThirdFifthSeventhNested
