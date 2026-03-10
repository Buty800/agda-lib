{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Agda.Primitive using (Level ; lsuc ; _⊔_ )

module Data.Product where
    
    private
        variable
            a b : Level

    infixr 4 _,_
    infix 2 Σ
    infixr 2 _×_
    
    record Σ (A : Set a) (B : A → Set b) : Set (a ⊔ b) where 
        constructor _,_  
        field
            π₁ : A 
            π₂ : B π₁ 
    open Σ public

    syntax Σ A (λ x → B) = Σ[ x ∈ A ] B  
    
    _×_ : Set a → Set b → Set (a ⊔ b)
    _×_ A B = Σ[ _ ∈ A ] B

    