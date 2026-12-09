module

public import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseOne.Rows
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.TelescopeAcyclic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.ProductQuasiIso
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rows of the bar telescope

* **`rowArrowIso`** (generic): if the evaluations at `p` of two `ℕ`-diagrams of bisimplicial sets are identified
  with `P ⊗ F'` and `Q ⊗ G'` compatibly with a map `φ` and `π ⊗ φ'`, then row `p` of `colimMap φ` is isomorphic, as
  an arrow, to `π ⊗ colimMap φ'` (evaluation and `P ⊗ -` preserve colimits);
* `seqS`, `seqSMap`: the `ℕ`-telescope of a simplicial set and its maps;
* **`quasiIso_telMap_row`**: for actions `A`, `B`, equivariant endomorphisms `ρA`, `ρB` acting only on the acted
  sets (`ρ.φ = 𝟙`) and an equivariant `k` with `ρA k = k ρB`, every row of the induced map of bar telescopes is an
  integral quasi-isomorphism as soon as the telescope map of the acted sets `colim (X_A, ρA) → colim (X_B, ρB)` and
  the monoid map `kᵖ` are.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace StableAdams.McDuffSegalGroupCompletion.ActionBar

open StableAdams.McDuffSegalGroupCompletion.IntegralBar

/-! ### The generic arrow isomorphism -/

section Generic

variable {F G : ℕ ⥤ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{1}} (φ : F ⟶ G) (p : SimplexCategoryᵒᵖ) {P Q : SSet.{1}} (π : P ⟶ Q)
  {F' G' : ℕ ⥤ SSet.{1}} (φ' : F' ⟶ G')
  (αF : F ⋙ (evaluation _ _).obj p ≅ F' ⋙ tensorLeft P) (αG : G ⋙ (evaluation _ _).obj p ≅ G' ⋙ tensorLeft Q)
  (hsq : ∀ j, (φ.app j).app p ≫ αG.hom.app j = αF.hom.app j ≫ (π ⊗ₘ φ'.app j))

/-- The identification of row `p` of the colimit with `P ⊗ colim F'`. -/
def rowColimIso (H : ℕ ⥤ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{1}) {R : SSet.{1}} {H' : ℕ ⥤ SSet.{1}}
    (α : H ⋙ (evaluation _ _).obj p ≅ H' ⋙ tensorLeft R) : (colimit H).obj p ≅ R ⊗ colimit H' :=
  colimitObjIsoColimitCompEvaluation H p ≪≫ HasColimit.isoOfNatIso α ≪≫ (preservesColimitIso (tensorLeft R) H').symm

include hsq in
theorem rowColimIso_comm :
    (colimMap φ).app p ≫ (rowColimIso p G αG).hom = (rowColimIso p F αF).hom ≫ (π ⊗ₘ colimMap φ') := by
  rw [← cancel_epi (colimitObjIsoColimitCompEvaluation F p).inv]
  apply colimit.hom_ext
  intro j
  simp only [rowColimIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    colimitObjIsoColimitCompEvaluation_ι_inv_assoc]
  rw [← NatTrans.comp_app_assoc, ι_colimMap, NatTrans.comp_app_assoc,
    colimitObjIsoColimitCompEvaluation_ι_app_hom_assoc, HasColimit.isoOfNatIso_ι_hom_assoc,
    HasColimit.isoOfNatIso_ι_hom_assoc, ι_preservesColimitIso_inv_assoc, ι_preservesColimitIso_inv,
    ← Category.assoc, hsq j, Category.assoc]
  congr 1
  change (π ⊗ₘ φ'.app j) ≫ (Q ◁ colimit.ι G' j) = (P ◁ colimit.ι F' j) ≫ (π ⊗ₘ colimMap φ')
  rw [MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def', Category.assoc,
    ← Category.assoc (P ◁ colimit.ι F' j), ← MonoidalCategory.whiskerLeft_comp, ι_colimMap,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange]

include hsq in
/-- **Row `p` of `colimMap φ` is `π ⊗ colimMap φ'`.** -/
def rowArrowIso : Arrow.mk ((colimMap φ).app p) ≅ Arrow.mk (π ⊗ₘ colimMap φ') :=
  Arrow.isoMk (rowColimIso p F αF) (rowColimIso p G αG) (rowColimIso_comm φ p π φ' αF αG hsq).symm

end Generic

/-! ### Telescopes of simplicial sets -/

/-- The telescope sequence of an endomorphism of a simplicial set. -/
abbrev seqS {X : SSet.{1}} (τ : X ⟶ X) : ℕ ⥤ SSet.{1} := Functor.ofSequence (X := fun _ => X) (fun _ => τ)

/-- The map of telescope sequences induced by an intertwiner. -/
def seqSMap {X Y : SSet.{1}} (τ : X ⟶ X) (σ : Y ⟶ Y) (g : X ⟶ Y) (hg : τ ≫ g = g ≫ σ) : seqS τ ⟶ seqS σ :=
  NatTrans.ofSequence (fun _ => g) (fun n => by
    simp only [Functor.ofSequence_map_homOfLE_succ]
    exact hg)

/-! ### Rows of the bar telescope -/

variable {A B : SAct} (ρA : SActHom A A) (ρB : SActHom B B) (k : SActHom A B)
  (hρA : ρA.φ = 𝟙 _) (hρB : ρB.φ = 𝟙 _)

lemma powMap_whiskerRight_id (C : SAct) (p : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.powMap (Functor.whiskerRight (𝟙 C.M) (forget MonCat)) p = 𝟙 _ := by
  ext K x
  rfl

include hρA in
lemma rowHom_barMap_self (p : ℕ) :
    (barMap ρA).app (op ⦋p⦌) ≫ rowHom A p = rowHom A p ≫ (StableAdams.GammaSpaceHomotopyTheory.SSetPow (Mset A) p ◁ ρA.g) := by
  rw [rowHom_barMap, hρA, powMap_whiskerRight_id, id_tensorHom]

/-- The rows of the bar telescope as products. -/
def rowSeqIso (C : SAct) (ρ : SActHom C C) (hρ : ρ.φ = 𝟙 _) (p : ℕ) :
    seqB (barMap ρ) ⋙ (evaluation _ _).obj (op ⦋p⦌) ≅ seqS ρ.g ⋙ tensorLeft (StableAdams.GammaSpaceHomotopyTheory.SSetPow (Mset C) p) :=
  @asIso _ _ _ _ (NatTrans.ofSequence (F := seqB (barMap ρ) ⋙ (evaluation _ _).obj (op ⦋p⦌))
      (G := seqS ρ.g ⋙ tensorLeft (StableAdams.GammaSpaceHomotopyTheory.SSetPow (Mset C) p)) (fun _ => rowHom C p) (fun n => by
        change ((seqB (barMap ρ)).map (homOfLE (Nat.le_add_right n 1))).app (op ⦋p⦌) ≫ rowHom C p =
          rowHom C p ≫ (StableAdams.GammaSpaceHomotopyTheory.SSetPow (Mset C) p ◁ (seqS ρ.g).map (homOfLE (Nat.le_add_right n 1)))
        rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
        exact rowHom_barMap_self ρ hρ p))
    (by
      refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => ?_
      change IsIso (rowHom C p)
      infer_instance)

variable (hk : barMap ρA ≫ barMap k = barMap k ≫ barMap ρB) (hkX : ρA.g ≫ k.g = k.g ≫ ρB.g)

include hρA hρB in
/-- **Rows of the bar telescope.** -/
theorem quasiIso_telMap_row (p : ℕ)
    (hπ : QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.powMap (Functor.whiskerRight k.φ (forget MonCat)) p) liftedIntegerCoefficient))
    (hX : QuasiIso (SSet.chainComplexMap (colimMap (seqSMap ρA.g ρB.g k.g hkX)) liftedIntegerCoefficient)) :
    QuasiIso (SSet.chainComplexMap ((telMap (barMap ρA) (barMap ρB) (barMap k) hk).app (op ⦋p⦌)) liftedIntegerCoefficient) := by
  have e := rowArrowIso (seqMap (barMap ρA) (barMap ρB) (barMap k) hk) (op ⦋p⦌)
    (StableAdams.GammaSpaceHomotopyTheory.powMap (Functor.whiskerRight k.φ (forget MonCat)) p) (seqSMap ρA.g ρB.g k.g hkX)
    (rowSeqIso A ρA hρA p) (rowSeqIso B ρB hρB p) (fun j => by
      change (barMap k).app (op ⦋p⦌) ≫ rowHom B p = rowHom A p ≫ _
      rw [rowHom_barMap]; rfl)
  refine (quasiIso_iff_of_arrow_mk_iso _ _ ((SSet.chainComplexFunctor _).obj liftedIntegerCoefficient |>.mapArrow.mapIso e)).2 ?_
  change QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.powMap (Functor.whiskerRight k.φ (forget MonCat)) p ⊗ₘ
    colimMap (seqSMap ρA.g ρB.g k.g hkX)) liftedIntegerCoefficient)
  rw [MonoidalCategory.tensorHom_def, cmap_comp]
  have h1 : QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.powMap (Functor.whiskerRight k.φ (forget MonCat)) p ▷
      colimit (seqS ρA.g)) liftedIntegerCoefficient) := by
    have e2 : StableAdams.GammaSpaceHomotopyTheory.powMap (Functor.whiskerRight k.φ (forget MonCat)) p ▷ colimit (seqS ρA.g) =
        (β_ _ _).hom ≫ (colimit (seqS ρA.g) ◁ StableAdams.GammaSpaceHomotopyTheory.powMap (Functor.whiskerRight k.φ (forget MonCat)) p) ≫
          (β_ _ _).hom := by
      rw [← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry, Category.comp_id]
    rw [e2, cmap_comp, cmap_comp]
    have := quasiIso_whiskerLeft (colimit (seqS ρA.g)) _ hπ
    infer_instance
  have h2 := quasiIso_whiskerLeft (StableAdams.GammaSpaceHomotopyTheory.SSetPow (Mset B) p) _ hX
  infer_instance

include hρB in
/-- The diagonal of the bar of an equivariant endomorphism acting only on the acted set. -/
theorem quasiIso_diag_barMap_self (hq : QuasiIso (SSet.chainComplexMap ρB.g liftedIntegerCoefficient)) :
    QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (barMap ρB)) liftedIntegerCoefficient) := by
  refine quasiIso_diagMap_cols _ fun p => ?_
  have e : (barMap ρB).app (op ⦋p⦌) =
      rowHom B p ≫ (StableAdams.GammaSpaceHomotopyTheory.SSetPow (Mset B) p ◁ ρB.g) ≫ inv (rowHom B p) := by
    rw [← Category.assoc, ← rowHom_barMap_self ρB hρB p, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [e, cmap_comp, cmap_comp]
  have := quasiIso_whiskerLeft (StableAdams.GammaSpaceHomotopyTheory.SSetPow (Mset B) p) _ hq
  infer_instance

include hρA hρB hk in
/-- **Acyclicity of a bar through the line telescope.** If the bar of `A` is acyclic, `ρB` acts on `X_B` by an
integral quasi-isomorphism, every power `kᵖ` of the monoid map is one, and the telescope map
`colim (X_A, ρA) → colim (X_B, ρB)` is one, then the bar of `B` is acyclic. -/
theorem acyclic_bar_of_telescope (hA : Acyclic (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (barB A)))
    (hq : QuasiIso (SSet.chainComplexMap ρB.g liftedIntegerCoefficient))
    (hπ : ∀ p : ℕ, QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.powMap (Functor.whiskerRight k.φ (forget MonCat)) p) liftedIntegerCoefficient))
    (hX : QuasiIso (SSet.chainComplexMap (colimMap (seqSMap ρA.g ρB.g k.g hkX)) liftedIntegerCoefficient)) :
    Acyclic (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (barB B)) :=
  acyclic_of_telescope (barMap ρA) (barMap ρB) (barMap k) hk hA (quasiIso_diag_barMap_self ρB hρB hq)
    (fun p => quasiIso_telMap_row ρA ρB k hρA hρB hk hkX p (hπ p) hX)

end StableAdams.McDuffSegalGroupCompletion.ActionBar
