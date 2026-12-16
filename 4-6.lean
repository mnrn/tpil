namespace Exercise1
  variable (α : Type) (p q : α → Prop)

  example : (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) :=
    Iff.intro
      (λ h : ∀ x, p x ∧ q x ↦ And.intro (λ x : α ↦ show p x from (h x).left) (λ x : α ↦ show q x from (h x).right))
      (λ h : ((∀ x, p x) ∧ (∀ x, q x)) ↦ (λ x : α ↦ And.intro (h.left x) (h.right x)))

  example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) :=
    λ (h₁ : ∀ x, p x → q x) (h₂ : ∀ x, p x) ↦
      λ x : α ↦ show q x from (h₁ x) (h₂ x)

  example : (∀ x, p x) ∨ (∀ x, q x) → ∀ x, p x ∨ q x :=
    λ h : (∀ x, p x) ∨ (∀ x, q x) ↦
      Or.elim h
        (λ h₁ : ∀ x, p x ↦ λ x : α ↦ Or.inl $ h₁ x)
        (λ h₂ : ∀ x, q x ↦ λ x : α ↦ Or.inr $ h₂ x)
end Exercise1

namespace Exercise2
open Classical

variable (α : Type) (p q : α → Prop)
variable (r : Prop)

example : α → ((∀_x : α, r) ↔ r) :=
  λ y : α ↦ Iff.intro
    (λ h : ∀ _x : α, r ↦ h y)
    (λ h : r ↦ λ _x : α ↦ h)

example : (∀ x, p x ∨ r) ↔ (∀ x, p x) ∨ r :=
  Iff.intro
    (λ h : ∀ x, p x ∨ r ↦
      Or.elim (em r)
        (λ hr : r ↦ Or.inr $ show r from hr)
        (λ hnr : ¬r ↦ Or.inl $ λ x : α ↦
          show p x from Or.elim (h x)
            (λ hp : p x ↦ hp)
            (λ hr : r ↦ absurd hr hnr)))
    (λ h : (∀ x, p x) ∨ r ↦
      λ x : α ↦
        Or.elim h
          (λ h₁ : ∀ x, p x ↦ Or.inl $ h₁ x)
          (λ h₂ : r ↦ Or.inr $ h₂))

example : (∀ x, r → p x) ↔ (r → ∀ x, p x) :=
  Iff.intro
    (λ h : ∀ x, r → p x ↦ show r → ∀x, p x from
      λ hr : r ↦ show ∀x, p x from
        λ x : α ↦ show p x from h x hr)
    (λ h : r → ∀ x, p x ↦ show ∀x, r → p x from
      λ x : α ↦ show r → p x from
        λ hr : r ↦ show p x from h hr x)
end Exercise2

namespace Exercise3
  variable (men : Type) (barber : men)
  variable (shaves : men → men → Prop)

  example (h : ∀ x : men, shaves barber x ↔ ¬ shaves x x) : False :=
    have hb : shaves barber barber ↔ ¬ shaves barber barber := h barber
    have h₁ : shaves barber barber → ¬ shaves barber barber := Iff.mp hb
    have h₂ : ¬ shaves barber barber → shaves barber barber := Iff.mpr hb
    have hn : ¬ shaves barber barber := λ hp : shaves barber barber ↦ show False from h₁ hp hp
    show False from hn (h₂ hn)
end Exercise3

namespace Exercise4
  def even (n : Nat) : Prop :=
    ∃ k : Nat, n = 2 * k

  def prime (n : Nat) : Prop :=
    n ≥ 2 ∧ ¬∃ a b : Nat, n = a * b ∧ a ≠ 1 ∧ b ≠ 1

  def infinitely_many_primes : Prop :=
    ∀ n : Nat, ∃ p : Nat, p > n ∧ prime p

  def Fermat_prime (n : Nat) : Prop :=
    ∃ k : Nat, n = 2 ^ (2 ^ k) + 1

  def infinitely_many_Fermat_primes : Prop :=
    ∀ n : Nat, ∃ p : Nat, p > n ∧ Fermat_prime p

  def goldbach_conjecture : Prop :=
    ∀ n : Nat, n > 2 → even n → ∃ a b : Nat, prime a ∧ prime b ∧ n = a + b

  def Goldbach's_weak_conjecture : Prop :=
    ∀ n : Nat, n > 5 → ¬ even n → ∃ a b c : Nat, prime a ∧ prime b ∧ prime c ∧ n = a + b + c

  def Fermat's_last_theorem : Prop :=
    ∀ n : Nat, n > 2 → ¬ ∃ a b c : Nat, a > 0 ∧ b > 0 ∧ c > 0 ∧ a ^ n + b ^ n = c ^ n
end Exercise4

namespace Exercise5
  open Classical

  variable (α : Type) (p q : α → Prop)
  variable (r : Prop)

  example : (∃ _x : α, r) → r :=
    λ h : ∃ _x : α, r ↦ Exists.elim h
      λ _x : α ↦ λ hr : r ↦ hr

  example (a : α) : r → (∃ _x : α, r) :=
    λ hr : r ↦ Exists.intro a hr

  example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r :=
    Iff.intro
      (λ h : ∃ x, p x ∧ r ↦
        let ⟨x, hpx⟩ := h
        And.intro
          (Exists.intro x (And.left hpx))
          (And.right hpx))
      (λ h : (∃ x, p x) ∧ r ↦
        let ⟨x, hpx⟩ := h.left
        have hpxr : p x ∧ r := ⟨hpx, h.right⟩
        Exists.intro x hpxr)

  example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) :=
    Iff.intro
      (λ h : ∃ x, p x ∨ q x ↦
        match h with
        | ⟨x, Or.inl hpx⟩ => Or.inl $ Exists.intro x hpx
        | ⟨x, Or.inr hqx⟩ => Or.inr $ Exists.intro x hqx)
      (λ h : (∃ x, p x) ∨ (∃ x, q x) ↦
        match h with
        | Or.inl ⟨x, hpx⟩ => ⟨x, Or.inl hpx⟩
        | Or.inr ⟨x, hqx⟩ => ⟨x, Or.inr hqx⟩)

  example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) :=
    Iff.intro
      (λ h : ∀ x, p x ↦
        λ hn : ∃ x, ¬ p x ↦
        let ⟨x, hnpx⟩ := hn
        have hpx : p x := h x
        show False from hnpx hpx)
      (λ h : ¬ (∃ x, ¬ p x) ↦
        λ x : α ↦ show p x from
          Or.elim (em $ p x)
            (λ hpx : p x ↦ hpx)
            (λ hnpx : ¬ p x ↦ show p x from absurd (Exists.intro x hnpx) h))

  example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) :=
    Iff.intro
      (λ h : ∃ x, p x ↦ show ¬(∀ x, ¬ p x) from
        let ⟨x, hpx⟩ := h
        λ hn : ∀x, ¬ p x ↦ show False from hn x hpx)
      (λ h : ¬ (∀ x, ¬ p x) ↦ show ∃ x, p x from
        byContradiction (λ hn : ¬ ∃ x, p x ↦ show False from
          have h₁ : ∀ x, ¬ p x := λ x : α ↦ show ¬ p x from
            λ hpx : p x ↦ show False from hn ⟨x, hpx⟩
          h h₁))

  example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) :=
    Iff.intro
      (λ h : ¬ ∃ x, p x ↦ show ∀ x, ¬ p x from
        λ x : α ↦ show ¬ p x from
          λ hpx : p x ↦ show False from h ⟨x, hpx⟩)
      (λ h : ∀x, ¬ p x ↦ show ¬ ∃ x, p x from
        λ h₁ : ∃x, p x ↦ show False from
          match h₁ with
          | ⟨x, hpx⟩ => h x hpx)

  example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) :=
    Iff.intro
      (λ h : ¬ ∀ x, p x ↦ show ∃ x, ¬ p x from
        byContradiction (λ hn : ¬ ∃ x, ¬ p x ↦ show False from
          have h₁ : ∀ x, p x := λ x : α ↦ show p x from
            byContradiction (λ hnpx : ¬ p x ↦ show False from
              hn ⟨x, hnpx⟩)
          h h₁))
      (λ h : ∃ x, ¬ p x ↦ show ¬ ∀ x, p x from
        let ⟨x, hnpx⟩ := h
        λ h₁ : ∀ x, p x ↦ show False from hnpx (h₁ x))

  example : (∀ x, p x → r) ↔ (∃ x, p x) → r :=
    Iff.intro
      (λ h : ∀ x, p x → r ↦ show (∃ x, p x) → r from
        λ h₁ : ∃ x, p x ↦ show r from
          match h₁ with
          | ⟨x, hpx⟩ => h x hpx)
      (λ h : (∃ x, p x) → r ↦ show (∀ x, p x → r) from
        λ x : α ↦ show p x → r from
          λ hpx : p x ↦ show r from
            h $ Exists.intro x hpx)

  example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r :=
    Iff.intro
      (λ h : (∃ x, p x → r) ↦ show (∀ x, p x) → r from
        let ⟨x, hpxr⟩ := h
        λ h₁ : ∀ x, p x ↦ show r from
        have hpx : p x := h₁ x
        hpxr hpx)
      (λ h : (∀ x, p x) → r ↦ show (∃ x, p x → r) from
        Or.elim (em (∀ x, p x))
          (λ h₁ : ∀ x, p x ↦ show ∃ x, p x → r from
            have hr : r := h h₁
            Exists.intro a (λ _ : p a ↦ show r from hr))
          (λ h₂ : ¬ ∀ x, p x ↦
            have h₃ : ∃ x, ¬ p x :=
              byContradiction (λ hn : ¬ ∃ x, ¬ p x ↦
                have h₄ : ∀x, p x := λ x : α ↦ show p x from
                  byContradiction (λ hnpx : ¬ p x ↦ show False from hn (Exists.intro x hnpx))
                show False from h₂ h₄)
            let ⟨x, hnpx⟩ := h₃
            have hpxr : p x → r := λ hpx : p x ↦ show r from absurd hpx hnpx
            show ∃ x, p x → r from Exists.intro x hpxr))

  example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) :=
    Iff.intro
      (λ h : ∃ x, r → p x ↦ show r → ∃ x, p x from
        let ⟨x, hrpx⟩ := h
        λ hr : r ↦ show ∃ x, p x from Exists.intro x (hrpx hr))
      (λ h : r → ∃ x, p x ↦ show ∃ x, r → p x from
        Or.elim (em r)
          (λ hr : r ↦
            match (h hr) with
            | ⟨x, hpx⟩ => Exists.intro x (λ _ : r ↦ show p x from hpx))
          (λ hnr : ¬ r ↦
            Exists.intro a (λ hr : r ↦ show p a from absurd hr hnr)))
end Exercise5
