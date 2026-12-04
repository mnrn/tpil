#check Nat
#check Bool
#check Nat → Bool
#check Nat × Bool
#check Nat → Nat
#check Nat × Nat → Nat
#check Nat → Nat → Nat
#check Nat → (Nat → Nat)
#check Nat → Nat → Bool
#check (Nat → Nat) → Nat

---

def α : Type := Nat
def β : Type := Bool
def F : Type → Type := List
def G : Type → Type → Type := Prod

#check α
#check F α
#check F Nat
#check G α
#check G α β
#check G α Nat

---

def α' : Type := Nat
def β' : Type := Bool

#check Prod α' β'
#check α' × β'
#check Prod Nat Nat
#check Nat × Nat

---

#check List α
#check List Nat

---

#check Type
#check Type 1
#check Type 2
#check Type 3
#check Type 4

----

#check List
#check Prod

universe u

def F' (α : Type u) : Type u := Prod α α
#check F'

def F''.{u'} (α : Type u') : Type u' := Prod α α
#check F''
