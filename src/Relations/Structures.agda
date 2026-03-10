{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Relations.Core 

module Relations.Structures 
    {a ℓ} {A : Set a}
    where
    
    open import Relations.Definitions 

    record PartialEquivalence (≈ : Rel₁ A ℓ) : Set (a ⊔ ℓ) where 
        field
            sym : Symmetry ≈ 
            trans : Transitivity ≈ 

    record Equivalence (≈ : Rel₁ A ℓ) : Set (a ⊔ ℓ) where 
        field 
            refl : Reflexivity ≈ 
            ⦃ isPartialEquivalence ⦄ : PartialEquivalence ≈
        open PartialEquivalence isPartialEquivalence public
    
    record Order {ℓ′} (≈ : Rel₁ A ℓ) ( ≤ : Rel₁ A ℓ′ ) : Set (a ⊔ ℓ ⊔ ℓ′) where
        field
            antisym : Antisymmetry ≈ ≤ 
            ⦃ isPartialEquivalence ⦄ : PartialEquivalence ≈
        open PartialEquivalence isPartialEquivalence public


