{-# OPTIONS --safe --without-K --cubical-compatible #-}

module Data.Empty where
    
    data ⊥ : Set where 

    ¬_ : ∀ {ℓ} → Set ℓ → Set ℓ 
    ¬ A = A → ⊥       

    ⊥-elim : ∀ {ℓ} {A : Set ℓ} → ⊥ → A 
    ⊥-elim () 