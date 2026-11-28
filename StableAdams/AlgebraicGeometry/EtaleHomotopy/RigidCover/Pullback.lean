module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Morphisms.Etale.Rigidity
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pullback of rigid covers
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace RigidCover

variable {Ω : Type u} [Field Ω] {X Y Z : Scheme.{u}}

/-- Reindexing a rigid cover along an equality of geometric points. -/
noncomputable def transport (A : RigidCover Ω X) {x y : Spec (.of Ω) ⟶ X} (h : x = y) :
    (A.nbhd x).U ⟶ (A.nbhd y).U :=
  eqToHom (by rw [h])

@[reassoc (attr := simp)]
lemma transport_p (A : RigidCover Ω X) {x y : Spec (.of Ω) ⟶ X} (h : x = y) :
    A.transport h ≫ (A.nbhd y).p = (A.nbhd x).p := by
  subst h; simp [transport]

@[reassoc (attr := simp)]
lemma u_transport (A : RigidCover Ω X) {x y : Spec (.of Ω) ⟶ X} (h : x = y) :
    (A.nbhd x).u ≫ A.transport h = (A.nbhd y).u := by
  subst h; simp [transport]

/-- Maps of rigid covers over a fixed base map are unique. -/
instance (f : X ⟶ Y) (A : RigidCover Ω X) (B : RigidCover Ω Y) :
    Subsingleton (HomOver f A B) := by
  constructor
  rintro ⟨a, wa, pa⟩ ⟨b, wb, pb⟩
  congr
  funext x
  exact separated_etale_pointed_rigidity (B.nbhd (x ≫ f)).p _ _ (by rw [wa, wb])
    (Spec (.of Ω)) (A.nbhd x).u (by rw [pa, pb])

/-- Composition of maps over base maps. -/
noncomputable def HomOver.comp {f : X ⟶ Y} {g : Y ⟶ Z} {A : RigidCover Ω X} {B : RigidCover Ω Y}
    {C : RigidCover Ω Z} (φ : HomOver f A B) (ψ : HomOver g B C) : HomOver (f ≫ g) A C where
  a x := φ.a x ≫ ψ.a (x ≫ f) ≫ C.transport (Category.assoc x f g)
  w x := by simp [ψ.w, reassoc_of% φ.w]
  pt x := by simp [reassoc_of% φ.pt, reassoc_of% ψ.pt]

/-- Changing the base map along an equality. -/
noncomputable def HomOver.congr {f f' : X ⟶ Y} (h : f = f') {A : RigidCover Ω X} {B : RigidCover Ω Y}
    (φ : HomOver f A B) : HomOver f' A B where
  a x := φ.a x ≫ B.transport (by rw [h])
  w x := by simp [φ.w, h]
  pt x := by simp [reassoc_of% φ.pt]

/-- A map in `RC(X)` as a map over the identity. -/
noncomputable def HomOver.ofHom {A B : RigidCover Ω X} (h : A ⟶ B) : HomOver (𝟙 X) A B where
  a x := h.a x ≫ B.transport (Category.comp_id x).symm
  w x := by simp
  pt x := by simp

/-- A map over the identity as a map in `RC(X)`. -/
noncomputable def HomOver.toHom {A B : RigidCover Ω X} (φ : HomOver (𝟙 X) A B) : A ⟶ B where
  a x := φ.a x ≫ B.transport (Category.comp_id x)
  w x := by simp [φ.w]
  pt x := by simp [reassoc_of% φ.pt]

section pullback

variable [IsLocallyNoetherian Y] (f : Y ⟶ X)

/-- The pulled-back rigid cover: the marked component of `Y ×_X U_{fy}`. -/
noncomputable abbrev pullbackCover (A : RigidCover Ω X) : RigidCover Ω Y :=
  ⟨fun y => compNbhd (pullback.fst f (A.nbhd (y ≫ f)).p)
    (pullback.lift y (A.nbhd (y ≫ f)).u (by simp)) y (pullback.lift_fst _ _ _)⟩

/-- The canonical rigid map `f^* A ⟶ A` over `f`. -/
noncomputable def pullbackπ (A : RigidCover Ω X) : HomOver f (pullbackCover f A) A where
  a y := compNbhdι _ _ _ (pullback.lift_fst _ _ _) ≫ pullback.snd _ _
  w y := by rw [Category.assoc, ← pullback.condition, compNbhdι_p_assoc]
  pt y := by rw [u_compNbhdι_assoc, pullback.lift_snd]

/-- The universal property of the pulled-back cover. -/
noncomputable def pullbackLift {g : Z ⟶ Y} {W : RigidCover Ω Z} {A : RigidCover Ω X}
    (ψ : HomOver (g ≫ f) W A) : HomOver g W (pullbackCover f A) where
  a z := compNbhdLift _ _ _ (pullback.lift_fst _ _ _)
    (pullback.lift ((W.nbhd z).p ≫ g) (ψ.a z ≫ A.transport (Category.assoc z g f).symm)
      (by simp [ψ.w])) (W.nbhd z).u (by
        apply pullback.hom_ext
        · rw [Category.assoc (W.nbhd z).u, pullback.lift_fst, pullback.lift_fst, SepEtaleNbhd.fac_assoc]
        · rw [Category.assoc (W.nbhd z).u, pullback.lift_snd, pullback.lift_snd, reassoc_of% ψ.pt,
            u_transport])
  w z := by
    rw [← compNbhdι_p, compNbhdLift_fac_assoc, pullback.lift_fst]
  pt z := pt_compNbhdLift _ _ _ _ _ _ _

/-- The pullback functor `f^* : RC(X) ⥤ RC(Y)`. -/
noncomputable abbrev pullbackFunctor : RigidCover Ω X ⥤ RigidCover Ω Y where
  obj := pullbackCover f
  map h := HomOver.toHom (pullbackLift f
    (((pullbackπ f _).comp (HomOver.ofHom h)).congr (by simp)))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- An isomorphism in a thin category from maps in both directions. -/
def isoOfHoms {A B : RigidCover Ω Y} (f : A ⟶ B) (g : B ⟶ A) : A ≅ B :=
  ⟨f, g, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

variable (Ω) in
/-- The unit isomorphism `𝟭 ≅ (𝟙 X)^*`. -/
noncomputable def pullbackId [IsLocallyNoetherian X] :
    𝟭 (RigidCover Ω X) ≅ pullbackFunctor (𝟙 X) :=
  NatIso.ofComponents
    (fun A => isoOfHoms (HomOver.toHom (pullbackLift (𝟙 X) ((HomOver.ofHom (𝟙 A)).congr (by simp))))
      (HomOver.toHom ((pullbackπ (𝟙 X) A).congr (by simp))))
    (fun _ => Subsingleton.elim _ _)

/-- The composition isomorphism `f^* ⋙ g^* ≅ (g ≫ f)^*`. -/
noncomputable def pullbackComp [IsLocallyNoetherian Z] (g : Z ⟶ Y) :
    pullbackFunctor (Ω := Ω) f ⋙ pullbackFunctor g ≅ pullbackFunctor (g ≫ f) :=
  NatIso.ofComponents
    (fun A => isoOfHoms
      (HomOver.toHom (pullbackLift (g ≫ f)
        ((((pullbackπ g _).comp (pullbackπ f A))).congr (by simp))))
      (HomOver.toHom (pullbackLift g (pullbackLift f
        (((pullbackπ (g ≫ f) A)).congr (by simp))))))
    (fun _ => Subsingleton.elim _ _)

end pullback

end RigidCover

end StableAdams.AlgebraicPermutativeCategories
