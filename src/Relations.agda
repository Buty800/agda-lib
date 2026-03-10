{-# OPTIONS --safe --without-K --cubical-compatible #-}

module Relations where 
    open import Relations.Core public 
    open import Relations.Structures public
    open import Relations.Definitions public
    open import Relations.Classes public
    
    -- These two modules both export `_∎` and other reasoning operators,
    -- so they cannot be imported publicly at the same time without clashing.
    -- Usually, you should import these selectively or with renames in your code as needed.
    -- open import Relations.Reasoning public
    -- open import Relations.Equality.PropositionalEquality public 
    