module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.ConnectedSummand
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed decompositions

A *pointed decomposition* of a scheme `T` is an identification `T ≅ ∐ᵢ Uᵢ` with connected,
geometrically pointed summands; its *marks* are the images `uᵢ : Spec Ω ⟶ T` of the base points.
The total space of a rigid cover, with any identification, is one (`Decomp.ofCover`), and a map
compatible with a map of rigid covers sends marks to marks (`Decomp.ofCover_mark_map`). Maps into
the total space of any rigid cover over `B` are determined by their values on marks
(`hom_ext_of_marks`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

variable (Ω : Type u) [Field Ω]

/-- A pointed decomposition of a scheme into connected summands. -/
structure Decomp (T : Scheme.{u}) where
  /-- The index type. -/
  I : Type u
  /-- The summands. -/
  U : I → Scheme.{u}
  /-- Their base points. -/
  u : ∀ i, Spec (.of Ω) ⟶ U i
  conn : ∀ i, ConnectedSpace (U i)
  /-- The identification. -/
  iso : T ≅ ∐ U

attribute [instance] Decomp.conn

namespace Decomp

variable {Ω} {T B : Scheme.{u}}

/-- The marks of a pointed decomposition. -/
noncomputable def mark (D : Decomp Ω T) (i : D.I) : Spec (.of Ω) ⟶ T :=
  D.u i ≫ Sigma.ι D.U i ≫ D.iso.inv

@[reassoc]
lemma mark_iso_hom (D : Decomp Ω T) (i : D.I) : D.mark i ≫ D.iso.hom = D.u i ≫ Sigma.ι D.U i := by
  simp [mark]

/-- Being a mark. -/
def IsMark (D : Decomp Ω T) (t : Spec (.of Ω) ⟶ T) : Prop := ∃ i, t = D.mark i

/-- The pointed decomposition of a scheme identified with the total space of a rigid cover. -/
noncomputable def ofCover (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B) (e : T ≅ A.total) : Decomp Ω T where
  I := Spec (.of Ω) ⟶ B
  U x := (A.nbhd x).U
  u x := (A.nbhd x).u
  conn _ := inferInstance
  iso := e

lemma ofCover_mark (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B) (e : T ≅ A.total) (x) :
    (ofCover A e).mark x = (A.nbhd x).u ≫ Sigma.ι (fun x => (A.nbhd x).U) x ≫ e.inv := rfl

/-- A map compatible with a map of rigid covers sends marks to marks. -/
lemma ofCover_mark_map {B B' T T' : Scheme.{u}} {f : B ⟶ B'} {A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B}
    {A' : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B'} (e : T ≅ A.total) (e' : T' ≅ A'.total) (ψ : T ⟶ T')
    (h : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver f A A') (hw : e.inv ≫ ψ ≫ e'.hom = h.total)
    (x : Spec (.of Ω) ⟶ B) : (ofCover A e).mark x ≫ ψ = (ofCover A' e').mark (x ≫ f) := by
  have h' : e.inv ≫ ψ = h.total ≫ e'.inv := by rw [← hw]; simp
  change ((A.nbhd x).u ≫ Sigma.ι (fun x => (A.nbhd x).U) x ≫ e.inv) ≫ ψ =
    (A'.nbhd (x ≫ f)).u ≫ Sigma.ι (fun x => (A'.nbhd x).U) (x ≫ f) ≫ e'.inv
  rw [Category.assoc, Category.assoc, h', StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_HomOver_total_assoc,
    ← Category.assoc, h.pt]

/-- **Maps into the total space of a rigid cover are determined on marks.** -/
theorem hom_ext_of_marks (D : Decomp Ω T) (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B) (f g : T ⟶ A.total)
    (h : f ≫ A.totalMap = g ≫ A.totalMap) (hm : ∀ i, D.mark i ≫ f = D.mark i ≫ g) : f = g := by
  rw [← cancel_epi D.iso.inv]
  refine Sigma.hom_ext _ _ fun i => ?_
  refine RigidCover.eq_of_pt A _ _ (by simp only [Category.assoc, h]) (D.u i) ?_
  simpa only [mark, Category.assoc] using hm i

end Decomp

end StableAdams.EtaleHomotopyType
