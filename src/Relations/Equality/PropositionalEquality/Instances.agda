{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Relations.Equality.PropositionalEquality.Core 
open import Relations.Structures
open import Relations.Equality.Structures

module Relations.Equality.PropositionalEquality.Instances {ℓ} {A : Set ℓ} where 

    instance 
        
        ≡-PartialEquivalence : PartialEquivalence {A = A} _≡_
        ≡-PartialEquivalence .PartialEquivalence.sym = sym 
        ≡-PartialEquivalence .PartialEquivalence.trans = trans

        ≡-Equivalence : Equivalence {A = A} _≡_
        ≡-Equivalence .Equivalence.refl  = refl

        ≡-Equality : Equality {A = A} _≡_
        ≡-Equality .Equality.transport = transport 
    