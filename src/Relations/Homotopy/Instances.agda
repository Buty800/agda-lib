{-# OPTIONS --safe --without-K --cubical-compatible #-}
open import Relations.Structures
open import Relations.Core
open import Algebra.Core

module Relations.Homotopy.Instances 
    {a ℓ} {A : Set a} 
    {_≈_ : Rel₁ A ℓ}
    where

    open import Relations.Homotopy.Core _≈_

    module _ ⦃ ≈-PartialEquivalence : PartialEquivalence _≈_ ⦄ where
        
        open PartialEquivalence ≈-PartialEquivalence 

        instance
            ~-PartialEquivalence : {n : ℕ} → PartialEquivalence {A = Op n A } _~_ 
            ~-PartialEquivalence {zero} .PartialEquivalence.sym = sym
            ~-PartialEquivalence {suc n} .PartialEquivalence.sym f~g {x} = ~-PartialEquivalence {n} .PartialEquivalence.sym (f~g {x})
            ~-PartialEquivalence {zero} .PartialEquivalence.trans = trans
            ~-PartialEquivalence {suc n} .PartialEquivalence.trans f~g g~h {x} = ~-PartialEquivalence {n} .PartialEquivalence.trans (f~g {x}) (g~h {x})

    module _ ⦃ ≈-Equivalence : Equivalence _≈_ ⦄ where
        
        open Equivalence ≈-Equivalence

        instance
            ~-Equivalence : {n : ℕ} → Equivalence {A = Op n A } _~_ 
            ~-Equivalence .Equivalence.isPartialEquivalence = ~-PartialEquivalence ⦃ isPartialEquivalence ⦄
            ~-Equivalence {zero} .Equivalence.refl {f} = refl
            ~-Equivalence {suc n} .Equivalence.refl {f} {x} = ~-Equivalence {n} .Equivalence.refl {f x}

