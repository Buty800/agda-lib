{-# OPTIONS --safe --without-K --cubical-compatible #-}

module Relations.Definitions where
    open import Relations.Core 

    private 
        variable
            a ℓ ℓ′ : Level

    module _ {A : Set a} (_~_ : Rel₁ A ℓ) where

        Reflexivity : Set _ 
        Reflexivity = ∀ {x} → x ~ x    

        Symmetry : Set _ 
        Symmetry = ∀ {x y} → x ~ y → y ~ x 

        Transitivity : Set _ 
        Transitivity = ∀ {x y z} → x ~ y → y ~ z → x ~ z 

        Antisymmetry : Rel₁ A ℓ′ → Set _ 
        Antisymmetry _≤_ = ∀ {x y} → x ≤ y → y ≤ x → x ~ y   