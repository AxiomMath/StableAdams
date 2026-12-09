module

public import StableAdams.Topology.Homotopy.Cofibration.WellPointedHomotopyEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Double mapping cylinders of arbitrary spans (`closed-hep-pushout-weak-equivalence-gluing`)

For an arbitrary span `X ←f A →g B` of spaces in one universe, the ordinary double mapping
cylinder is the ordinary pushout (`gdcyl f g`)
`X ⊔ B  ←(f ⊔ g)—  A × ∂I  ⊂  A × I`,
i.e. the ordinary quotient of `X ⊔ A × I ⊔ B` by `(a, 0) ∼ f a`, `(a, 1) ∼ g a`.

* `endSet A = A × ∂I` is closed in `A × I` and a closed HEP inclusion (`isClosedHEP_endSet`), and
  `gAtt f g` is the attaching map `(a, 0) ↦ f a`, `(a, 1) ↦ g a`;
* `sumMapC φ ψ : X ⊔ B → X' ⊔ B'` is the binary coproduct of maps, and `cylMap φA = φA × I`
  preserves the ends (`cylMap_end`).
-/

noncomputable section

open CategoryTheory Topology Set unitInterval StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWHEP

universe u

namespace StableAdams.SimplicialSpaceRealization

section Sum

variable {X B X' B' : Type u} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace X']
  [TopologicalSpace B']

/-- The binary coproduct map. -/
def sumMapC (φ : C(X, X')) (ψ : C(B, B')) : C(X ⊕ B, X' ⊕ B') :=
  ⟨Sum.map φ ψ, φ.continuous.sumMap ψ.continuous⟩

end Sum

section Cyl

variable {A X B : Type u} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace B]

/-- The ends `A × ∂I ⊂ A × I`. -/
def endSet (A : Type u) [TopologicalSpace A] : Set (A × I) := univ ×ˢ intervalBoundary

theorem isClosed_endSet : IsClosed (endSet A) :=
  isClosed_univ.prod ((Set.finite_singleton (1 : I)).insert 0).isClosed

theorem isClosedHEP_endSet : IsClosedHEP.{u} (endSet A) :=
  (ndrProd (ndrUniv A) intervalBoundaryNDR).isClosedHEP

/-- `A × ∂I ≃ₜ A × ∂I` as a product. -/
def eEnd (A : Type u) [TopologicalSpace A] : endSet A ≃ₜ A × intervalBoundary :=
  (Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ _).prodCongr (Homeomorph.refl _))

variable (f : C(A, X)) (g : C(A, B))

theorem isClopen_end0 : IsClopen {p : endSet A | p.1.2 = 0} := by
  constructor
  · exact isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
  · have : {p : endSet A | p.1.2 = 0} = {p | p.1.2 ≠ 1} := by
      ext p
      constructor
      · intro h h1
        change p.1.2 = 0 at h
        rw [h1] at h
        exact one_ne_zero h
      · intro h
        rcases p.2.2 with h0 | h1
        · exact h0
        · exact absurd (Set.mem_singleton_iff.1 h1) h
    rw [this]
    exact isOpen_compl_singleton.preimage (continuous_snd.comp continuous_subtype_val)

/-- The attaching map `(a, 0) ↦ f a`, `(a, 1) ↦ g a`. -/
def gAtt : C(endSet A, X ⊕ B) where
  toFun p := if p.1.2 = 0 then Sum.inl (f p.1.1) else Sum.inr (g p.1.1)
  continuous_toFun := by
    apply continuous_if
    · intro a ha
      rw [(isClopen_end0 (A := A)).frontier_eq] at ha
      exact absurd ha (Set.notMem_empty _)
    · exact (continuous_inl.comp (f.continuous.comp
        (continuous_fst.comp continuous_subtype_val))).continuousOn
    · exact (continuous_inr.comp (g.continuous.comp
        (continuous_fst.comp continuous_subtype_val))).continuousOn

/-- **The ordinary double mapping cylinder** of `X ←f A →g B`. -/
abbrev gdcyl : Type u := Pushout (gAtt f g)

variable {A' X' B' : Type u} [TopologicalSpace A'] [TopologicalSpace X'] [TopologicalSpace B']
  {f g} (f' : C(A', X')) (g' : C(A', B')) (φA : C(A, A')) (φX : C(X, X')) (φB : C(B, B'))
  (hf : ∀ a, φX (f a) = f' (φA a)) (hg : ∀ a, φB (g a) = g' (φA a))

/-- `φA × I`. -/
def cylMap : C(A × I, A' × I) := φA.prodMap (ContinuousMap.id I)

theorem cylMap_end : ∀ p ∈ endSet A, cylMap φA p ∈ endSet A' := fun _ hp => ⟨trivial, hp.2⟩

end Cyl

end StableAdams.SimplicialSpaceRealization
