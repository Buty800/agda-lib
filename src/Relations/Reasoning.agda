{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Relations.Core
open import Relations.Structures
open Equivalence ⦃...⦄

module Relations.Reasoning 
    {a ℓ} {A : Set a} ( _≈_ : Rel₁ A ℓ ) ⦃ _ : Equivalence _≈_ ⦄
    where

    infixr 2 _≈⟨_⟩_
    infix  3 _∎

    _≈⟨_⟩_ : (x : A) {y : A} (p : x ≈ y) {z : A} (q : y ≈ z) → x ≈ z
    _ ≈⟨ p ⟩ q = trans p q  

    _∎ : (x : A) → x ≈ x
    _ ∎ = refl