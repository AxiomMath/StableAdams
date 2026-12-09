module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.Pullback
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Morphisms.Etale.Rigidity
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial rigid covers
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

variable {Ω : Type u} [Field Ω]

/-- Two pointed maps between separated etale neighborhoods over the same base map agree. -/
lemma SepEtaleNbhd.hom_eq {X Y : Scheme.{u}} {x : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ Y}
    (A : SepEtaleNbhd Ω x) (B : SepEtaleNbhd Ω y) (f : X ⟶ Y) (a b : A.U ⟶ B.U)
    (ha : a ≫ B.p = A.p ≫ f) (hb : b ≫ B.p = A.p ≫ f) (pa : A.u ≫ a = B.u)
    (pb : A.u ≫ b = B.u) : a = b :=
  separated_etale_pointed_rigidity B.p a b (by rw [ha, hb]) (Spec (.of Ω)) A.u (by rw [pa, pb])

namespace RigidCover

/-- A component map into a component neighborhood. -/
noncomputable def toCompNbhd {X Y T : Scheme.{u}} {x : Spec (.of Ω) ⟶ X}
    [IsLocallyNoetherian Y] (A : SepEtaleNbhd Ω x) (f : X ⟶ Y) (q : T ⟶ Y) [Etale q]
    [IsSeparated q] (t : Spec (.of Ω) ⟶ T) (y : Spec (.of Ω) ⟶ Y) (hy : t ≫ q = y)
    (g : A.U ⟶ T) (hg : A.u ≫ g = t) : A.U ⟶ (compNbhd q t y hy).U :=
  compNbhdLift q t y hy g A.u hg

@[reassoc (attr := simp)]
lemma toCompNbhd_p {X Y T : Scheme.{u}} {x : Spec (.of Ω) ⟶ X}
    [IsLocallyNoetherian Y] (A : SepEtaleNbhd Ω x) (f : X ⟶ Y) (q : T ⟶ Y) [Etale q]
    [IsSeparated q] (t : Spec (.of Ω) ⟶ T) (y : Spec (.of Ω) ⟶ Y) (hy : t ≫ q = y)
    (g : A.U ⟶ T) (hg : A.u ≫ g = t) :
    toCompNbhd A f q t y hy g hg ≫ (compNbhd q t y hy).p = g ≫ q := by
  rw [← compNbhdι_p, toCompNbhd, compNbhdLift_fac_assoc]

@[simp]
lemma u_toCompNbhd {X Y T : Scheme.{u}} {x : Spec (.of Ω) ⟶ X}
    [IsLocallyNoetherian Y] (A : SepEtaleNbhd Ω x) (f : X ⟶ Y) (q : T ⟶ Y) [Etale q]
    [IsSeparated q] (t : Spec (.of Ω) ⟶ T) (y : Spec (.of Ω) ⟶ Y) (hy : t ≫ q = y)
    (g : A.U ⟶ T) (hg : A.u ≫ g = t) :
    A.u ≫ toCompNbhd A f q t y hy g hg = (compNbhd q t y hy).u :=
  pt_compNbhdLift _ _ _ _ _ _ _

end RigidCover

variable (Ω) in
/-- A simplicial rigid separated cover of a simplicial scheme: degreewise rigid covers with
rigid structure maps over every simplicial operator. The identity and composition laws hold
automatically, since maps of rigid covers over a fixed base map are unique. -/
structure SimplicialRigidCover (X : SimplicialObject Scheme.{u}) where
  /-- The degreewise rigid covers. -/
  cover : ∀ n : SimplexCategory, RigidCover Ω (X.obj (op n))
  /-- The structure map over each simplicial operator. -/
  str : ∀ {m n : SimplexCategory} (α : m ⟶ n),
    RigidCover.HomOver (X.map α.op) (cover n) (cover m)

namespace SimplicialRigidCover

variable {X Y : SimplicialObject Scheme.{u}}

/-- Morphisms of simplicial rigid covers: degreewise maps in `RC(X_n)`. They commute with all
structure maps and preserve all marks automatically. -/
@[ext]
structure Hom (S T : SimplicialRigidCover Ω X) where
  /-- The degreewise maps. -/
  app : ∀ n, S.cover n ⟶ T.cover n

instance : Category (SimplicialRigidCover Ω X) where
  Hom := Hom
  id S := ⟨fun n => 𝟙 _⟩
  comp f g := ⟨fun n => f.app n ≫ g.app n⟩

@[simp] lemma id_app (S : SimplicialRigidCover Ω X) (n) : (𝟙 S : S ⟶ S).app n = 𝟙 _ := rfl
@[simp] lemma comp_app {S T V : SimplicialRigidCover Ω X} (f : S ⟶ T) (g : T ⟶ V) (n) :
    (f ≫ g).app n = f.app n ≫ g.app n := rfl

instance (S T : SimplicialRigidCover Ω X) : Subsingleton (S ⟶ T) :=
  ⟨fun f g => Hom.ext (funext fun _ => Subsingleton.elim _ _)⟩

section noetherian

variable [∀ n, IsLocallyNoetherian (X.obj (op n))]

/-- The canonical simplicial rigid cover by connected components. -/
noncomputable def canonical : SimplicialRigidCover Ω X where
  cover n := RigidCover.canonical
  str {m n} α :=
    { a x := RigidCover.toCompNbhd _ (X.map α.op) (𝟙 _) (x ≫ X.map α.op) _ (Category.comp_id _)
        (RigidCover.compNbhdι _ _ _ (Category.comp_id _) ≫ X.map α.op) (by simp)
      w x := by
        simp only [RigidCover.toCompNbhd_p, Category.comp_id]
        rw [← RigidCover.compNbhdι_p, Category.comp_id]
      pt x := by simp }

instance : Nonempty (SimplicialRigidCover Ω X) := ⟨canonical⟩

/-- The common refinement of two simplicial rigid covers. -/
noncomputable def inter (S T : SimplicialRigidCover Ω X) : SimplicialRigidCover Ω X where
  cover n := RigidCover.inter (S.cover n) (T.cover n)
  str {m n} α :=
    { a x := RigidCover.toCompNbhd _ (X.map α.op) _ _ _ (by rw [pullback.lift_fst_assoc, SepEtaleNbhd.fac])
        (RigidCover.compNbhdι _ _ _ (by rw [pullback.lift_fst_assoc, SepEtaleNbhd.fac]) ≫ pullback.map _ _ _ _ ((S.str α).a x)
          ((T.str α).a x) (X.map α.op) ((S.str α).w x).symm ((T.str α).w x).symm) (by
          rw [RigidCover.u_compNbhdι_assoc]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
              (S.str α).pt]
            exact (pullback.lift_fst _ _ _).symm
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
              (T.str α).pt]
            exact (pullback.lift_snd _ _ _).symm)
      w x := by
        rw [RigidCover.toCompNbhd_p, Category.assoc, pullback.lift_fst_assoc,
          ← RigidCover.compNbhdι_p_assoc, Category.assoc, (S.str α).w]
        simp only [Category.assoc]
      pt x := by simp }

/-- The first projection of the common refinement. -/
noncomputable def interFst (S T : SimplicialRigidCover Ω X) : inter S T ⟶ S :=
  ⟨fun n => RigidCover.interFst _ _⟩

/-- The second projection of the common refinement. -/
noncomputable def interSnd (S T : SimplicialRigidCover Ω X) : inter S T ⟶ T :=
  ⟨fun n => RigidCover.interSnd _ _⟩

instance : IsCofiltered (SimplicialRigidCover Ω X) where
  cone_objs S T := ⟨inter S T, interFst S T, interSnd S T, trivial⟩
  cone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  nonempty := inferInstance

end noetherian

section pullback

variable [∀ n, IsLocallyNoetherian (Y.obj (op n))] (φ : Y ⟶ X)

/-- The degreewise pullback of a simplicial rigid cover along a simplicial map. -/
noncomputable def pullback (S : SimplicialRigidCover Ω X) : SimplicialRigidCover Ω Y where
  cover n := RigidCover.pullbackCover (φ.app (op n)) (S.cover n)
  str {m n} α :=
    { a y := RigidCover.toCompNbhd _ (Y.map α.op) _ _ _ (Limits.pullback.lift_fst _ _ _)
        (RigidCover.compNbhdι _ _ _ (Limits.pullback.lift_fst _ _ _) ≫ Limits.pullback.map _ _ _ _ (Y.map α.op)
          ((S.str α).a (y ≫ φ.app (op n)) ≫
            (S.cover m).transport (by rw [Category.assoc, Category.assoc, φ.naturality]))
          (X.map α.op) (φ.naturality α.op).symm (by
            rw [Category.assoc, RigidCover.transport_p, (S.str α).w])) (by
          rw [RigidCover.u_compNbhdι_assoc]
          apply Limits.pullback.hom_ext
          · rw [Category.assoc (Limits.pullback.lift y _ _), Limits.pullback.lift_fst,
              Limits.pullback.lift_fst_assoc]
            exact (Limits.pullback.lift_fst _ _ _).symm
          · rw [Category.assoc (Limits.pullback.lift y _ _), Limits.pullback.lift_snd,
              Limits.pullback.lift_snd_assoc, reassoc_of% (S.str α).pt, RigidCover.u_transport]
            exact (Limits.pullback.lift_snd _ _ _).symm)
      w y := by
        rw [RigidCover.toCompNbhd_p, Category.assoc, Limits.pullback.lift_fst,
          ← RigidCover.compNbhdι_p_assoc]
      pt y := by simp }

/-- The canonical map from the pulled-back cover, degreewise over `φ`. -/
noncomputable def pullbackπ (S : SimplicialRigidCover Ω X) (n : SimplexCategory) :
    RigidCover.HomOver (φ.app (op n)) ((pullback φ S).cover n) (S.cover n) :=
  RigidCover.pullbackπ _ _

/-- Pullback along a simplicial map is a functor. -/
noncomputable abbrev pullbackFunctor :
    SimplicialRigidCover Ω X ⥤ SimplicialRigidCover Ω Y where
  obj := pullback φ
  map h := ⟨fun n => (RigidCover.pullbackFunctor (φ.app (op n))).map (h.app n)⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end pullback

end SimplicialRigidCover

end StableAdams.AlgebraicPermutativeCategories
