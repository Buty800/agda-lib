{-# OPTIONS --safe --without-K --cubical-compatible #-}



module Algebra.Core where
    
    open import Level public

    Op₁ : ∀ {ℓ} → Set ℓ → Set ℓ
    Op₁ A = A → A

    Op₂ : ∀ {ℓ} → Set ℓ → Set ℓ
    Op₂ A = A → A → A

    open import Data.Nat.Core using (ℕ ; suc ; zero) public

    Op : ∀ {ℓ} → ℕ → Set ℓ → Set ℓ  
    Op zero A = A 
    Op (suc n) A = A → Op n A   
