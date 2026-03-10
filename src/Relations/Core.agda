{-# OPTIONS --safe --without-K --cubical-compatible #-}

module Relations.Core where 
    open import Level public
    
    private 
        variable 
            a b ℓ : Level
    
    Rel₂ : Set a → Set b → (ℓ : Level) → Set (a ⊔ b ⊔ lsuc ℓ)
    Rel₂ A B ℓ = A → B → Set ℓ

    Rel₁ : Set a → (ℓ : Level) → Set (a ⊔ lsuc ℓ)
    Rel₁ A ℓ = Rel₂ A A ℓ 



    

     