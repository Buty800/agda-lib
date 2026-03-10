# Agda-Lib

A reimagination of Agda's standard library. It is a modular, highly-abstracted foundation library for Agda, thoroughly prepared for **Cubical Agda** and **HoTT** compatibility.

## Features
- **Abstract Equality**: Algebraic structures, homotopies, and proofs are decoupled from standard `PropositionalEquality` via an `Equality` instance class. This allows seamless future integration with Cubical `Path` equality for univalence without altering core logical proofs.
- **Algebraic Hierarchy**: Clean modular hierarchy spanning Magmas, Semigroups, Monoids, Groups, Rings, and Fields.
- **Relations & Homotopy**: Built-in support for higher-order relations (`Rel₁`, `Rel₂`) and homotopical structures over arbitrary arity functions up to $n$ dimensions.
- **Built for Safety**: Verified completely with `{-# OPTIONS --safe --without-K --cubical-compatible #-}` across all modules to guarantee constructivism and future-proof design.

## Usage
Simply point your Agda compiler / IDE to include the `src/` directory. Check `src/Relations.agda` and `src/Algebra.agda` for the top-level exports.
