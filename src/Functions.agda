{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Level

module Functions where

    private variable
        a b c : Level 
    
    _∘_ : ∀ {A : Set a} {B : A → Set b} {C : {x : A} → B x → Set c} →
      (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) →
      ((x : A) → C (g x))
    f ∘ g = λ x → f (g x)

