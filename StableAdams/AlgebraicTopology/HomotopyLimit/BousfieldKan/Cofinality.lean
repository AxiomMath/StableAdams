module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Weighted.CommaWeight
public import StableAdams.AlgebraicTopology.HomotopyLimit.Weighted.WeightInvariance
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.TerminalWeaklyContractible
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Fibrant
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy cofinality of the Bousfield–Kan homotopy limit (BK XI.9.2)

**Theorem** (`holimRestrict_isWeakEquivalence_of_comma`). Let `G : J' ⥤ J` with
`J, J' : Type u₁`, `Category.{v₁}`, and suppose every comma nerve `N(G/j)` is weakly contractible:
`N(G/j) ⟶ Δ[0]` is a weak equivalence for every `j`. Then for every diagram `F : J ⥤ SSet.{w}` of
Kan complexes, restriction `holim_J F ⟶ holim_{J'} (G ⋙ F)` is a weak equivalence (in
`SSet.{max u₁ v₁ w}`; no smallness of `J`, `J'` is used).

Proof. Restriction factors as `whom(N(J/–), F) ⟶ whom(N(G/–), F) ≅ whom(N(J'/–), G^*F)`
(`holimRestrict_eq`). The isomorphism is the comma bijection `CommaW.phiEquiv`. The first map is
restriction along `psiNerve : N(G/–) ⟶ N(J/–)`, an objectwise weak equivalence between
weakly contractible weights (`N(J/j)` has a terminal object). Both weights are projectively
cofibrant (`isProjCofibrant_overNerve`, `isProjCofibrant_commaNerve`), so the weight-invariance
theorem `whom_isWeakEquivalence` applies.

Only the weak contractibility of the commas is assumed: initiality of `G` (connected commas) is
not sufficient and is not used.
-/

noncomputable section

universe w v₁ u₁

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet StableAdams.GammaSpaceHomotopyTheory
  HomotopicalAlgebra

open SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace HoLim

open Proj CommaW

variable {J J' : Type u₁} [Category.{v₁} J] [Category.{v₁} J'] (G : J' ⥤ J)

lemma phiFwd_naturality_K {E : J ⥤ SSet.{max u₁ v₁ w}} {K L : SSet.{max u₁ v₁ w}} (k : K ⟶ L)
    (η : commaNerve.{w} G ⋙ tensorRight L ⟶ E) :
    phiFwd (wtMap (commaNerve.{w} G) k ≫ η) = wtMap (overNerve.{w} J') k ≫ phiFwd η := by
  ext a : 2
  change ((kappaNerve.{w} G).app a ▷ K) ≫ ((commaNerve.{w} G).obj _ ◁ k) ≫ η.app _ =
    ((overNerve.{w} J').obj a ◁ k) ≫ ((kappaNerve.{w} G).app a ▷ L) ≫ η.app _
  rw [← Category.assoc, ← Category.assoc, whisker_exchange]
  rfl

/-- **`whom(N(G/–), E) ≅ whom(N(J'/–), G^*E)`.** -/
def commaWhomIso (E : J ⥤ SSet.{max u₁ v₁ w}) :
    whom.{w} (commaNerve.{w} G) E ≅ whom.{w} (overNerve.{w} J') (G ⋙ E) :=
  NatIso.ofComponents (fun n => Equiv.toIso (phiEquiv (K := SSet.stdSimplex.obj n.unop) (E := E)))
    (fun {n m} f => ConcreteCategory.hom_ext _ _ fun η =>
      phiFwd_naturality_K G (SSet.stdSimplex.map f.unop) η)

lemma commaWhomIso_hom_app (E : J ⥤ SSet.{max u₁ v₁ w}) {n : SimplexCategoryᵒᵖ}
    (η : (whom.{w} (commaNerve.{w} G) E).obj n) :
    ((commaWhomIso G E).hom.app n) η = phiFwd η := rfl

/-- **Restriction factors through the comma weight.** -/
lemma holimRestrict_eq (F : J ⥤ SSet.{w}) :
    holimRestrict G F = whomMap (psiNerve.{w} G) (lift F) ≫ (commaWhomIso G (lift F)).hom := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun η => ?_)
  change Functor.whiskerRight (restrictNerve.{w} G) (tensorRight _) ≫ Functor.whiskerLeft G η =
    Functor.whiskerRight (kappaNerve.{w} G) (tensorRight _) ≫ Functor.whiskerLeft G
      (Functor.whiskerRight (psiNerve.{w} G) (tensorRight _) ≫ η)
  rw [restrictNerve_eq, Functor.whiskerRight_comp]
  rfl

/-! ### Cofibrancy of the comma weight -/

lemma phiFwd_comp {E E' : J ⥤ SSet.{max u₁ v₁ w}} {K : SSet.{max u₁ v₁ w}}
    (η : commaNerve.{w} G ⋙ tensorRight K ⟶ E) (p : E ⟶ E') :
    phiFwd (η ≫ p) = phiFwd η ≫ Functor.whiskerLeft G p := rfl

lemma phiInv_comp {E E' : J ⥤ SSet.{max u₁ v₁ w}} {K : SSet.{max u₁ v₁ w}}
    (η' : overNerve.{w} J' ⋙ tensorRight K ⟶ G ⋙ E) (p : E ⟶ E') :
    phiInv (η' ≫ Functor.whiskerLeft G p) = phiInv η' ≫ p := by
  apply phiEquiv.injective
  change phiFwd (phiInv _) = phiFwd (phiInv η' ≫ p)
  rw [phiFwd_comp, phiFwd_phiInv, phiFwd_phiInv]

/-- `N(G/–) ⊗ Δ[0] ≅ N(G/–)`. -/
def commaCyl0Iso : commaNerve.{w} G ⋙ tensorRight Δ[0] ≅ commaNerve.{w} G :=
  NatIso.ofComponents (fun j =>
    { hom := CartesianMonoidalCategory.fst _ _
      inv := CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by simp })
    (fun _ => rfl)

/-- **The comma weight `N(G/–)` is projectively cofibrant.** -/
theorem isProjCofibrant_commaNerve : IsProjCofibrant.{w} (commaNerve.{w} G) := by
  intro E B p hp
  refine ⟨fun {f g} sq => ?_⟩
  have hp' : (Iproj.{w} J').rlp (Functor.whiskerLeft G p) := by
    rw [rlp_Iproj_iff]
    intro a
    exact (rlp_Iproj_iff p).1 hp _
  let g' := (commaCyl0Iso.{w} G).hom ≫ g
  have csq : CommSq (initial.to _) (initial.to (cyl.{w} (J := J') ⦋0⦌))
      (Functor.whiskerLeft G p) (phiFwd g') := ⟨initial.hom_ext _ _⟩
  have := isProjCofibrant_cyl0.{w} (J := J') _ hp'
  let l' := csq.lift
  have hl : phiInv l' ≫ p = g' := by
    rw [← phiInv_comp, csq.fac_right, phiInv_phiFwd]
  exact ⟨⟨{ l := (commaCyl0Iso.{w} G).inv ≫ phiInv l'
            fac_left := initial.hom_ext _ _
            fac_right := by
              rw [Category.assoc, hl]
              change (commaCyl0Iso.{w} G).inv ≫ (commaCyl0Iso.{w} G).hom ≫ g = g
              rw [Iso.inv_hom_id_assoc] }⟩⟩

/-! ### Kan complexes under universe lifts -/

lemma kanComplex_ulift (X : SSet.{w}) [KanComplex X] :
    KanComplex (SSet.uliftFunctor.{max u₁ v₁}.obj X) := by
  have hX := (isFibrant_iff X).1 inferInstance
  have h1 := (modelCategoryQuillen.fibration_iff _).1
    (fibration_uliftFunctor_map.{w, max u₁ v₁} (terminal.from X))
  have hs : ∀ k, Subsingleton ((SSet.uliftFunctor.{max u₁ v₁}.obj (⊤_ SSet.{w})).obj k) :=
    fun k => ⟨fun a b => ULift.ext ((subsingleton_terminal_obj.{w} k).elim _ _)⟩
  have h2 : SSet.modelCategoryQuillen.J.rlp
      (terminal.from (SSet.uliftFunctor.{max u₁ v₁}.obj (⊤_ SSet.{w}))) := by
    intro A B i _
    refine ⟨fun {f g} sq => ?_⟩
    let l : B ⟶ SSet.uliftFunctor.{max u₁ v₁}.obj (⊤_ SSet.{w}) :=
      { app := fun k => TypeCat.ofHom fun _ =>
          (ULift.up (SSet.yonedaEquiv (terminal.from (stdSimplex.{w}.obj k.unop))) :
            (SSet.uliftFunctor.{max u₁ v₁}.obj (⊤_ SSet.{w})).obj k)
        naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => (hs _).elim _ _ }
    exact ⟨⟨{ l := l
              fac_left := NatTrans.ext (funext fun k =>
                ConcreteCategory.hom_ext _ _ fun _ => (hs k).elim _ _)
              fac_right := terminal.hom_ext _ _ }⟩⟩
  refine (isFibrant_iff _).2 ((modelCategoryQuillen.fibration_iff _).2 ?_)
  rw [show terminal.from (SSet.uliftFunctor.{max u₁ v₁}.obj X) =
    SSet.uliftFunctor.{max u₁ v₁}.map (terminal.from X) ≫ terminal.from _ from terminal.hom_ext _ _]
  exact MorphismProperty.comp_mem _ _ _ h1 h2

/-! ### The cofinality theorem -/

/-- **Homotopy cofinality** (BK XI.9.2): restriction along `G` is a weak equivalence on
objectwise Kan diagrams when every comma nerve `N(G/j)` is weakly contractible. -/
theorem holimRestrict_isWeakEquivalence_of_comma
    (hG : ∀ j, SSetW.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from ((commaNerve.{w} G).obj j)))
    (F : J ⥤ SSet.{w}) [hF : ∀ a, KanComplex (F.obj a)] :
    SSetW.IsWeakEquivalence (holimRestrict G F) := by
  have hψ : ∀ j, SSetW.IsWeakEquivalence ((psiNerve.{w} G).app j) := fun j =>
    SSetW.IsWeakEquivalence.of_comp_left (isWeakEquivalence_overNerve_toPt.{w} j)
      (by rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (stdSimplex.isTerminalObj₀.from _)]
          exact hG j)
  have hE : ∀ j, KanComplex ((lift F).obj j) := fun j => kanComplex_ulift.{w, v₁, u₁} (F.obj j)
  have hw := whom_isWeakEquivalence (psiNerve.{w} G) (isProjCofibrant_commaNerve.{w} G)
    isProjCofibrant_overNerve hψ (lift F) hE
  rw [holimRestrict_eq]
  exact hw.comp (SSetW.isWeakEquivalence_of_isIso (commaWhomIso G (lift F)).hom)

end HoLim

end StableAdams.EtaleHomotopyType
