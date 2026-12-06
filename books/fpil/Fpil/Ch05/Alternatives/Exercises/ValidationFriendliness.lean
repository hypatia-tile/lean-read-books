import Fpil.Ch05.Alternatives.Basic
open «5.1. Structures and Inheritance»
open «5.2. Applicative Functors»
open «5.3. The Applicative Contract»
open «5.4. Alternatives»
/-!
# 5.4. Alternatives — Exercise 5.4.3.1: Improve Validation Friendliness

<https://lean-lang.org/functional_programming_in_lean/Functors___-Applicative-Functors___-and-Monads/Alternatives/>

The errors returned from `Validate` programs that use `<|>` can be difficult
to read, because inclusion in the list of errors simply means that the error
can be reached through *some* code path. A more structured error report can be
used to guide the user through the process more accurately:

- Replace the `NonEmptyList` in `Validate.errors` with a bare type variable,
  and then update the definitions of the `Applicative (Validate ε)` and
  `OrElse (Validate ε α)` instances to require only that there be an
  `Append ε` instance available.
- Define a function `Validate.mapErrors : Validate ε α → (ε → ε') → Validate ε' α`
  that transforms all the errors in a validation run.
- Using the datatype `TreeError` to represent errors, rewrite the legacy
  validation system to track its path through the three alternatives.
- Write a function `report : TreeError → String` that outputs a user-friendly
  view of the `TreeError`'s accumulated warnings and errors.

```
inductive TreeError where
  | field : Field → String → TreeError
  | path : String → TreeError → TreeError
  | both : TreeError → TreeError → TreeError

instance : Append TreeError where
  append := .both
```
-/
namespace «5.4. Alternatives».Exercises.ValidationFriendliness

end «5.4. Alternatives».Exercises.ValidationFriendliness
