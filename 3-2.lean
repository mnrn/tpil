set_option linter.unusedVariables false
---

theorem t1 (p q : Prop) (hp : p) (hq : q) : p := hp

#print t1

variable (p q r s : Prop)

#check t1 p q
#check t1 r s
#check t1 (r → s) (s → r)

variable (h : r → s)
#check t1 (r → s) (s → r) h

theorem t2 (h₁ : q → r) (h₂ : p → q) : p → r :=
  fun h₃ : p =>
  show r from h₁ (h₂ h₃)

axiom hp : p

axiom unsound : False
-- Everything follows from false
theorem ex : 1 = 0 :=
  False.elim unsound
