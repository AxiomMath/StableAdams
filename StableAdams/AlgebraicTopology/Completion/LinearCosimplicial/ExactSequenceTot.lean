module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.Product
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.TotFibration
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.SurjectiveReedyFibration
import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Iterated
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restrictions of linear maps to sub-objects, and exact sequences under `Tot`

For pointed linear cosimplicial simplicial sets:

* `Hom.restrictSub`: a linear map carrying a sub-object into a sub-object restricts;
* `subLe`: the inclusion of nested sub-objects; `topSubFam`: the whole object;
* **`isPullback_of_exact`**: for linear maps `i : K ⟶ A`, `g : A ⟶ B` with `i` injective,
  `g ∘ i = 0` and `ker g ⊆ im i`, the square `K ⟶ A`, `K ⟶ *`, `A ⟶ B`, `* ⟶ B` is a pullback;
* **`totFibIso_of_exact`**: hence `Tot K` is the fibre of `Tot g` over the zero vertex;
* `contr_of_exact`: if moreover `Tot g` is a weak equivalence and `g` is surjective, `Tot K` is
  contractible.
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.BKCompleteness SSet
  SSet.modelCategoryQuillen

namespace PtLin

variable {R : Type u} [CommRing R] {A B K : PtLin R}

/-- **Restriction of a linear map to sub-objects.** -/
def Hom.restrictSub (g : Hom A B) (F : A.SubFam) (G : B.SubFam)
    (hg : ∀ m p x, x ∈ F.S m p → g.h.fL m p x ∈ G.S m p) : Hom (sub F) (sub G) where
  φ :=
    { app := fun n =>
        { app := fun p => TypeCat.ofHom fun x => ⟨g.h.fL n.len p x.1, hg _ _ _ x.2⟩
          naturality := fun p p' θ => by
            ext x
            apply Subtype.ext
            exact g.h.fL_map n.len θ x.1 }
      naturality := fun n n' α => by
        ext p x
        apply Subtype.ext
        exact g.op_fL α p x.1 }
  h := { f := fun n => liftSub (fun p => G.S n p) (fun θ x hx => G.simp_stable n θ x hx)
           (StableRange.subι (A.L.M n) (fun p => F.S n p) (fun θ x hx => F.simp_stable n θ x hx) ≫
             g.h.f n) fun p x => hg _ _ _ x.2
         comm := fun n => by
           ext p x
           rfl }

@[simp] lemma Hom.restrictSub_fL_val (g : Hom A B) (F : A.SubFam) (G : B.SubFam)
    (hg : ∀ m p x, x ∈ F.S m p → g.h.fL m p x ∈ G.S m p) (m : ℕ) (p : SimplexCategoryᵒᵖ)
    (x : ((sub F).L.M m).obj p) : ((g.restrictSub F G hg).h.fL m p x).1 = g.h.fL m p x.1 := by
  unfold Hom.restrictSub LinearHom.fL
  rfl

/-- The whole object as a sub-object. -/
def topSubFam (A : PtLin R) : A.SubFam where
  S _ _ := ⊤
  simp_stable _ _ _ _ _ _ := trivial
  cos_stable _ _ _ _ := trivial

/-- The inclusion of nested sub-objects. -/
def subLe {F F' : A.SubFam} (h : ∀ m p x, x ∈ F.S m p → x ∈ F'.S m p) : Hom (sub F) (sub F') :=
  (Hom.id A).restrictSub F F' h

@[simp] lemma subLe_fL_val {F F' : A.SubFam} (h : ∀ m p x, x ∈ F.S m p → x ∈ F'.S m p) (m : ℕ)
    (p : SimplexCategoryᵒᵖ) (x : ((sub F).L.M m).obj p) : ((subLe h).h.fL m p x).1 = x.1 := rfl

/-- The map to the constant point. -/
def toPtOf (K : PtLin R) : K.Z ⟶ (CosimplicialObject.const SSet.{u}).obj (Δ[0] : SSet.{u}) where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **Exactness gives a pullback square.** -/
theorem isPullback_of_exact (i : Hom K A) (g : Hom A B)
    (hi : ∀ m p, Function.Injective (i.h.fL m p))
    (hig : ∀ m p x, g.h.fL m p (i.h.fL m p x) = 0)
    (hex : ∀ m p x, g.h.fL m p x = 0 → ∃ k, i.h.fL m p k = x) :
    IsPullback i.φ (toPtOf K) g.φ B.zeroSection := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  refine IsPullback.of_forall_isPullback_app fun p => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y hxy => ?_, fun a b hab => ?_⟩
  · ext x
    change (g.φ.app n).app p ((i.φ.app n).app p x) = (B.zeroSection.app n).app p _
    rw [zeroSection_app_app]
    have hx : x = K.L.E n.len p (K.Einv n.len p x) := (K.E_Einv _ _ _).symm
    rw [hx, ← i.h.E_fL, ← g.h.E_fL, hig]
  · have h1 : (i.φ.app n).app p x = (i.φ.app n).app p y := hxy.1
    rw [← K.E_Einv n.len p x, ← K.E_Einv n.len p y, ← i.h.E_fL, ← i.h.E_fL] at h1
    have := hi _ _ (A.L.E_injective _ _ h1)
    rw [← K.E_Einv n.len p x, ← K.E_Einv n.len p y, this]
  · have hb : (B.zeroSection.app n).app p b = B.L.E n.len p 0 := zeroSection_app_app B n.len p b
    have hx : g.h.fL n.len p (A.Einv n.len p a) = 0 := by
      apply B.L.E_injective
      rw [LinearHom.E_fL, E_Einv]
      exact hab.trans hb
    obtain ⟨k, hk⟩ := hex _ _ _ hx
    refine ⟨K.L.E n.len p k, ?_, pt_eq p _ _⟩
    rw [← i.h.E_fL, hk, E_Einv]

/-- **`Tot` of the kernel of an exact sequence is the fibre over zero.** -/
def totFibIso_of_exact (i : Hom K A) (g : Hom A B)
    (hi : ∀ m p, Function.Injective (i.h.fL m p))
    (hig : ∀ m p x, g.h.fL m p (i.h.fL m p x) = 0)
    (hex : ∀ m p x, g.h.fL m p x = 0 → ∃ k, i.h.fL m p k = x) :
    Tot.obj K.Z ≅ (fibre (Tot.map g.φ) B.totZero : SSet.{u}) := by
  have hP := (isPullback_of_exact i g hi hig hex).map Tot
  have h1 : (Tot.map i.φ).app _ K.totZero = A.totZero := totZero_map i
  have h2 : (Tot.map g.φ).app _ A.totZero = B.totZero := totZero_map g
  refine ?_ ≪≫ fibreIsoOfIsPullback hP K.totZero ≪≫ ?_
  · have htop : (⊤ : (Tot.obj K.Z).Subcomplex) =
        fibre (Tot.map (toPtOf K)) ((Tot.map (toPtOf K)).app _ K.totZero) := by
      ext r x
      rw [mem_fibre_iff]
      exact iff_of_true trivial (tot_const_pt_eq _ _)
    exact (Subcomplex.topIso _).symm ≪≫ eqToIso (by rw [htop])
  · rw [h1, h2]

/-- **The kernel of a surjective linear map with weakly equivalent `Tot` is `Tot`-contractible.** -/
theorem contr_of_exact (i : Hom K A) (g : Hom A B)
    (hi : ∀ m p, Function.Injective (i.h.fL m p))
    (hig : ∀ m p x, g.h.fL m p (i.h.fL m p x) = 0)
    (hex : ∀ m p x, g.h.fL m p x = 0 → ∃ k, i.h.fL m p k = x)
    (hs : ∀ n p, Function.Surjective (g.h.fL n p)) (hW : SSetW.IsWeakEquivalence (Tot.map g.φ)) :
    Contr (Tot.obj K.Z) := by
  have hJ := (BKCoefficient.tot_fibration_of_reedyFib _
    (reedyFib_of_linearHom_surjective g.h hs)).1
  have hI := keyFacts.trivialFibration_of_fibration _ hJ hW
  exact contr_of_iso (totFibIso_of_exact i g hi hig hex) (Milnor.rlp_I_fibre hI _ _)

end PtLin

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
