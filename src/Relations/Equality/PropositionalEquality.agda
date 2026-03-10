{-# OPTIONS --safe --without-K --cubical-compatible #-}

module Relations.Equality.PropositionalEquality 
    {ℓ} {A : Set ℓ} 
    where
    
    open import Relations.Equality.PropositionalEquality.Core public
    open import Relations.Equality.PropositionalEquality.Instances public
    open import Relations.Reasoning {A = A} _≡_ renaming (_≈⟨_⟩_ to _≡⟨_⟩_) public
        