import Fpil.Ch04.IOMonad.Basic
open «4.1. One API, Many Applications»
open «4.2. The Monad Type Class»
open «4.3. Example: Arithmetic in Monads»
open «4.4. do-Notation for Monads»
/-!
# 4.5. The IO Monad — Examples

Examples and experiments around the definitions in `Basic`.
-/
namespace «4.5. The IO Monad».Example

/--
info: inductive Nat : Type
number of parameters: 0
constructors:
Nat.zero : Nat
Nat.succ : Nat → Nat
-/
#guard_msgs in
#print Nat

/--
info: def String.toLower : String → String :=
fun s => String.map Char.toLower s
-/
#guard_msgs in
#print String.toLower

end «4.5. The IO Monad».Example
