module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSectionNaturality

@[expose] public section

/-!
# Zero-support rigid sections are the grade fibres of the zero-section base

For rigid sections `X : RigS G`, the zero-support section `(X.sec n I).obj (zeroRS n)` maps
isomorphically onto the grade-`I` fibre of the zero-section graded Γ-space `X.zeroGraded`, through
the literal embedding `emb`. A rigid map intertwines its zero-support section map with the
fibre map of its zero-section graded map. This is the Fracture-side adapter from the J-side
evaluation target `Sing |(A.X.sec n I).obj (zeroRS n)|` to `RankOneFractureZero.X₁`.
Source only; not elaborated. Provenance: fracture-adams κ r956.
-/

open CategoryTheory Opposite Simplicial
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
noncomputable section
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa

universe u

variable {G : GradedGamma.{u}} (X : RigS G) (n : ℕ) (I : Vec n)

/-- The zero-support section included into the grade-`I` fibre of the zero-section base. -/
def zeroSectionFiberIncl : (X.sec n I).obj (zeroRS n) ⟶ X.zeroGraded.fiber n I where
  app K := TypeCat.ofHom fun y =>
    ⟨⟨((X.emb n I (zeroRS n)).app K y).1, ⟨I, y, rfl⟩⟩, ((X.emb n I (zeroRS n)).app K y).2⟩
  naturality K L θ := by
    apply ConcreteCategory.hom_ext
    intro y
    apply Subtype.ext
    apply Subtype.ext
    change ((X.emb n I (zeroRS n)).app L (((X.sec n I).obj (zeroRS n)).map θ y)).val =
      ((G.fiber n I).map θ ((X.emb n I (zeroRS n)).app K y)).val
    have h := ConcreteCategory.congr_hom ((X.emb n I (zeroRS n)).naturality θ) y
    exact congrArg (fun z : (G.fiber n I).obj L => z.val) h

theorem zeroSectionFiberIncl_val (K : SimplexCategoryᵒᵖ) (y : ((X.sec n I).obj (zeroRS n)).obj K) :
    (((zeroSectionFiberIncl X n I).app K y).1).1 = ((X.emb n I (zeroRS n)).app K y).1 := rfl

/-- The adapter is bijective in every simplicial degree, so it is an isomorphism. -/
theorem zeroSectionFiberIncl_bijective (K : SimplexCategoryᵒᵖ) :
    Function.Bijective ((zeroSectionFiberIncl X n I).app K) := by
  constructor
  · intro y₁ y₂ h
    have he : (X.emb n I (zeroRS n)).app K y₁ = (X.emb n I (zeroRS n)).app K y₂ :=
      by
        apply Subtype.ext
        have h' := congrArg (fun z : (X.zeroGraded.fiber n I).obj K => z.val.val) h
        simpa only [zeroSectionFiberIncl_val] using h'
    have h₁ := RigS.appEq (X.emb_proj n I (zeroRS n)) K y₁
    have h₂ := RigS.appEq (X.emb_proj n I (zeroRS n)) K y₂
    change (X.proj n I (zeroRS n)).app K ((X.emb n I (zeroRS n)).app K y₁) = y₁ at h₁
    change (X.proj n I (zeroRS n)).app K ((X.emb n I (zeroRS n)).app K y₂) = y₂ at h₂
    exact h₁.symm.trans ((congrArg ((X.proj n I (zeroRS n)).app K) he).trans h₂)
  · rintro ⟨⟨x, J, y, hy⟩, hg⟩
    have hJ : J = I := by
      have h2 := ((X.emb n J (zeroRS n)).app K y).2
      rw [hy] at h2
      exact h2.symm.trans hg
    subst hJ
    refine ⟨y, Subtype.ext (Subtype.ext ?_)⟩
    rw [zeroSectionFiberIncl_val]
    exact hy

variable {G' : GradedGamma.{u}} {Y : RigS G'}

/-- A rigid map intertwines its zero-support section map with its zero-section fibre map. -/
theorem zeroSectionFiberIncl_natural (h : RigSHom X Y) :
    h.φ n I (zeroRS n) ≫ zeroSectionFiberIncl Y n I =
      zeroSectionFiberIncl X n I ≫ (RigSHom.zeroNatGraded h).fiberMap n I := by
  apply NatTrans.ext
  funext K
  apply ConcreteCategory.hom_ext
  intro y
  apply Subtype.ext
  apply Subtype.ext
  change ((Y.emb n I (zeroRS n)).app K ((h.φ n I (zeroRS n)).app K y)).val =
    ((h.base.fiberMap n I).app K ((X.emb n I (zeroRS n)).app K y)).val
  exact congrArg (fun z : (G'.fiber n I).obj K => z.val)
    (RigS.appEq (h.φ_emb n I (zeroRS n)) K y)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa
