module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.GradedDiagram
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Morphisms of Γ-spaces with rigid sections from their section maps

A morphism of Γ-spaces with rigid sections is determined by its section maps (`RigSHom.ext`). Conversely:

* `fibA ψ`, **`gHomOfFib ψ hψ`**: grade-fibre maps `ψ n I : E_I(𝐧) ⟶ E'_I(𝐧)` that commute with every `d^E` assemble
  to an actual graded map of Γ-spaces (through `ModP.U.gHom`), with `fiberMap_gHomOfFib`;
* `fullFib X Y φ`: the full-support section maps transported along the full-support isomorphisms;
* **`rigSHomOfSec X Y φ hnat hlift`**: section maps that are natural for every rigid map and commute with every
  rigid lift are the section maps of an actual `RigSHom` (`rigSHomOfSec_φ`), its base map being `fullFib` on the
  grade fibres.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ArithmeticFractureSquare.ModP.U

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {G G' : GradedGamma.{u}}

section Fib

variable (ψ : ∀ (n : ℕ) (I : Vec n), G.fiber n I ⟶ G'.fiber n I)

/-- The value of `ψ` on a simplex at a chosen grade. -/
def fibVal (n : ℕ) (K : SimplexCategoryᵒᵖ) (J : Vec n) (x : (G.E.obj.obj (FinPt.of n)).obj K) (h : G.grade n K x = J) :
    (G'.E.obj.obj (FinPt.of n)).obj K :=
  ((ψ n J).app K ⟨x, h⟩).1

theorem fibVal_congr (n : ℕ) (K : SimplexCategoryᵒᵖ) {J J' : Vec n} (e : J = J')
    (x : (G.E.obj.obj (FinPt.of n)).obj K) (h : G.grade n K x = J) (h' : G.grade n K x = J') :
    fibVal ψ n K J x h = fibVal ψ n K J' x h' := by
  subst e; rfl

theorem grade_fibVal (n : ℕ) (K : SimplexCategoryᵒᵖ) (J : Vec n) (x : (G.E.obj.obj (FinPt.of n)).obj K)
    (h : G.grade n K x = J) : G'.grade n K (fibVal ψ n K J x h) = J :=
  ((ψ n J).app K ⟨x, h⟩).2

variable (hψ : ∀ {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m),
  G.fiberAct d I ≫ ψ n _ = ψ m I ≫ G'.fiberAct d I)

/-- **The assembled natural map of grade-fibre maps.** -/
def fibA : fbA G ⟶ fbA G' where
  app X :=
    { app := fun K => TypeCat.ofHom fun x => fibVal ψ X.n K _ x rfl
      naturality := fun K L θ => ConcreteCategory.hom_ext _ _ fun x => by
        change fibVal ψ X.n L _ (((G.E.obj.obj (FinPt.of X.n)).map θ).toFun x) rfl =
          ((G'.E.obj.obj (FinPt.of X.n)).map θ).toFun (fibVal ψ X.n K _ x rfl)
        have hn := congrArg Subtype.val (ConcreteCategory.congr_hom ((ψ X.n (G.grade X.n K x)).naturality θ)
          (⟨x, rfl⟩ : (G.fiber X.n (G.grade X.n K x)).obj K))
        exact (fibVal_congr ψ X.n L (G.grade_map X.n θ x) _ rfl _).trans hn }
  naturality X Y f := NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => by
    change fibVal ψ Y.n K _ (G.E.act f K x) rfl = G'.E.act f K (fibVal ψ X.n K _ x rfl)
    have hn := congrArg Subtype.val (ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app t K) (hψ f
      (G.grade X.n K x))) (⟨x, rfl⟩ : (G.fiber X.n (G.grade X.n K x)).obj K))
    exact (fibVal_congr ψ Y.n K (G.grade_act f K x) _ rfl _).trans hn)

theorem fibA_grade : fibA ψ hψ ≫ fbq G' = fbq G :=
  NatTrans.ext (funext fun X => NatTrans.ext (funext fun K => by
    ext x
    exact congrArg ULift.up (grade_fibVal ψ X.n K _ x rfl)))

/-- **The graded map of Γ-spaces of Γ-natural grade-fibre maps.** -/
def gHomOfFib : GradedHom G G' := gHom (fibA ψ hψ) (fibA_grade ψ hψ)

theorem fiberMap_gHomOfFib (n : ℕ) (I : Vec n) : (gHomOfFib ψ hψ).fiberMap n I = ψ n I :=
  NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by
    show fibVal ψ n K _ x.1 rfl = fibVal ψ n K I x.1 x.2
    exact fibVal_congr ψ n K x.2 x.1 rfl x.2))

end Fib

section Sec

variable (X : RigS G) (Y : RigS G') (φ : ∀ (n : ℕ) (I : Vec n) (S : RS n), (X.sec n I).obj S ⟶ (Y.sec n I).obj S)

/-- The full-support section maps on the grade fibres. -/
def fullFib (n : ℕ) (I : Vec n) : G.fiber n I ⟶ G'.fiber n I :=
  haveI := X.full n I
  inv (X.emb n I (fullRS n)) ≫ φ n I (fullRS n) ≫ Y.emb n I (fullRS n)

variable (hnat : ∀ (n : ℕ) (I : Vec n) {S T : RS n} (g : S ⟶ T),
  (X.sec n I).map g ≫ φ n I T = φ n I S ≫ (Y.sec n I).map g)

include hnat in
theorem emb_fullFib (n : ℕ) (I : Vec n) (S : RS n) :
    φ n I S ≫ Y.emb n I S = X.emb n I S ≫ fullFib X Y φ n I := by
  have := X.full n I
  have hS : S.carrier ⊆ (fullRS n).carrier := Finset.subset_univ _
  rw [← X.emb_incl n I hS, Category.assoc, fullFib, IsIso.hom_inv_id_assoc, ← Category.assoc, hnat,
    Category.assoc, Y.emb_incl]

variable (hlift : ∀ {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m),
  X.lift d I U ≫ φ n _ (imageRS d I U) = φ m I U ≫ Y.lift d I U)

include hnat hlift in
theorem fullFib_act {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    G.fiberAct d I ≫ fullFib X Y φ n _ = fullFib X Y φ m I ≫ G'.fiberAct d I := by
  have := X.full m I
  rw [← cancel_epi (X.emb m I (fullRS m)), ← Category.assoc, ← X.lift_emb, Category.assoc,
    ← emb_fullFib X Y φ hnat, ← Category.assoc, hlift, Category.assoc, Y.lift_emb, ← Category.assoc,
    emb_fullFib X Y φ hnat, Category.assoc]

/-- **The morphism of Γ-spaces with rigid sections with prescribed section maps.** -/
def rigSHomOfSec : RigSHom X Y where
  base := gHomOfFib (fullFib X Y φ) (fun d I => fullFib_act X Y φ hnat hlift d I)
  φ := φ
  φ_emb n I S := by
    rw [fiberMap_gHomOfFib]
    exact emb_fullFib X Y φ hnat n I S
  φ_natural n I _ _ g := hnat n I g

theorem rigSHomOfSec_φ (n : ℕ) (I : Vec n) (S : RS n) : (rigSHomOfSec X Y φ hnat hlift).φ n I S = φ n I S := rfl

end Sec

end StableAdams.ArithmeticFractureSquare.Coherent
