import Fpil.Ch05.StructuresAndInheritance.Basic
/-!
# 5.1. Structures and Inheritance — Examples

Examples and experiments around the definitions in `Basic`.
-/
namespace «5.1. Structures and Inheritance».Example

structure MythicalCreature where
  large : Bool
deriving Repr

/--
info: «5.1. Structures and Inheritance».Example.MythicalCreature.mk (large : Bool) : MythicalCreature
-/
#guard_msgs in
#check MythicalCreature.mk

/--
info: «5.1. Structures and Inheritance».Example.MythicalCreature.large (self : MythicalCreature) : Bool
-/
#guard_msgs in
#check MythicalCreature.large

structure Monster extends MythicalCreature where
  vulnerability : String
deriving Repr

def troll : Monster where
  large := true
  vulnerability := "sunlight"

/--
info: «5.1. Structures and Inheritance».Example.Monster.mk (toMythicalCreature : MythicalCreature) (vulnerability : String) :
  Monster
-/
#guard_msgs in
#check Monster.mk

/-- info: { large := true } -/
#guard_msgs in
#eval troll.toMythicalCreature

def MythicalCreature.small (c : MythicalCreature) : Bool := !c.large

structure Helper extends MythicalCreature where
  assistance : String
  payment : String
deriving Repr

def nisse : Helper where
  large := false
  assistance := "household tasks"
  payment := "porridge"

structure MonstrousAssistant extends Monster, Helper where
deriving Repr

def domesticatedTroll : MonstrousAssistant where
  large := true
  assistance := "heavy labor"
  payment := "toy goats"
  vulnerability := "sunlight"

/--
info: «5.1. Structures and Inheritance».Example.MonstrousAssistant.mk (toMonster : Monster) (assistance payment : String) :
  MonstrousAssistant
-/
#guard_msgs in
#check MonstrousAssistant.mk

/--
info: @[reducible] def «5.1. Structures and Inheritance».Example.MonstrousAssistant.toHelper : MonstrousAssistant → Helper :=
fun self => { toMythicalCreature := self.toMythicalCreature, assistance := self.assistance, payment := self.payment }
-/
#guard_msgs in
#print MonstrousAssistant.toHelper

inductive Size where
  | small
  | medium
  | large
deriving BEq

structure SizedCreature extends MythicalCreature where
  size : Size
  large := size == Size.large

abbrev SizesMatch (sc : SizedCreature) : Prop :=
  sc.large = (sc.size == Size.large)

def huldre : SizedCreature where
  size := .medium

example : SizesMatch huldre := by
  decide

def nonsenseCreature : SizedCreature where
  large := false
  size := .large

end «5.1. Structures and Inheritance».Example
