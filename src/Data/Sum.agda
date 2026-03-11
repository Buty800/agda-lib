{-# OPTIONS --safe --without-K --cubical-compatible #-}


module Data.Sum where

    open import Level public
    
    private 
        variable 
            a b : Level


    data _⊎_ (A : Set a) (B : Set b) : Set (a ⊔ b) where
        inl : (x : A) → A ⊎ B
        inr : (y : B) → A ⊎ B

    open _⊎_ public