module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.RealizationReplacement
public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular–realization replacement of a simplicial category

Let `Q = ProperModelDerivedPullback.Qo = R_o L_o`
(the fixed legacy realization–singular model). For any simplicial category `C`:

* `qoMonoidal`: `Q` is monoidal for the cartesian structures, with `μ` the inverse of the
  canonical product comparison and `ε` the terminal comparison;
* `QCat C := ForgetEnrichment SSet (TransportEnrichment Q C)`, a simplicial category with the same
  objects (`toQ`), homs `Q(C(X, Y))` (`hom_eq`) and composition `μ ≫ Q(comp)` (`eComp_eq`,
  `eId_eq`); every mapping object is Kan (`kan_hom`);
* `unit C : EnrichedFunctor SSet C (QCat C)`, with hom components the actual unit
  `η^o = CoordinateSimplex.sSetTopAdj.unit`; each component is a weak equivalence (`unit_weak`, through the
  comparison `Models.theta_unit` and `KanQuillen.isWeakEquivalence_unit`), and the object
  map is the identity bijection (`unit_obj_bijective`) — together the Dwyer–Kan property;
* `qMap G : EnrichedFunctor SSet (QCat C) (QCat D)` for an enriched functor `G`, with
  `qMap_id`, `qMap_comp` and the unit square `unit_naturality`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits EnrichedCategory

universe u u₁ u₂ u₃

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

/-- `Q` preserves finite products. -/
instance : PreservesFiniteProducts Qo.{u} := inferInstance

/-- **`Q` is monoidal for the cartesian structures**: `μ` is the inverse of the canonical product
comparison and `ε` the inverse terminal comparison. -/
instance qoMonoidal : Qo.{u}.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

/-- The actual unit `η^o : K ⟶ Q K` of the legacy adjunction. -/
abbrev η : 𝟭 SSet.{u} ⟶ Qo.{u} := Models.CoordinateSimplex.sSetTopAdj.unit

/-- **Every component of `η^o` is a weak equivalence**, through the comparison
`R_b(θ_K) α η^o_K = η^b_K`. -/
theorem η_weak (K : SSet.{u}) : SSetW.IsWeakEquivalence (η.app K) := by
  have h := Models.theta_unit K
  have hb := KanQuillen.isWeakEquivalence_unit K
  rw [← h] at hb
  exact SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso
    (Models.alphaOB.app (Models.CoordinateSimplex.realization.obj K) ≪≫
      TopCat.toSSet.mapIso (Models.theta.app K)).hom) hb

/-- `η` at the unit object is the monoidal unit `ε` of `Q` (maps into a terminal object). -/
lemma η_unit : η.app (𝟙_ SSet.{u}) = Functor.LaxMonoidal.ε Qo.{u} := by
  rw [← cancel_mono (Functor.Monoidal.εIso Qo.{u}).inv]
  exact toUnit_unique _ _

/-- `η` is monoidal: `η_{K ⊗ L} = (η_K ⊗ η_L) ≫ μ`. -/
lemma η_tensor (K L : SSet.{u}) :
    η.app (K ⊗ L) = (η.app K ⊗ₘ η.app L) ≫ Functor.LaxMonoidal.μ Qo K L := by
  rw [← cancel_mono (Functor.Monoidal.μIso Qo.{u} K L).inv]
  simp only [Functor.Monoidal.μIso_inv, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Functor.OplaxMonoidal.δ_fst, tensorHom_fst]
    exact (η.naturality (fst K L)).symm
  · rw [Category.assoc, Functor.OplaxMonoidal.δ_snd, tensorHom_snd]
    exact (η.naturality (snd K L)).symm

variable (C : Type u₁) [Category.{u} C] [SimplicialCategory C]

/-- **The replacement `Q C`**: the same objects, homs `Q(C(X, Y))`. -/
def QCat := ForgetEnrichment SSet.{u} (TransportEnrichment Qo.{u} C)

instance : Category.{u} (QCat C) :=
  inferInstanceAs (Category (ForgetEnrichment SSet.{u} (TransportEnrichment Qo.{u} C)))

instance : SimplicialCategory (QCat C) :=
  inferInstanceAs (EnrichedOrdinaryCategory SSet.{u}
    (ForgetEnrichment SSet.{u} (TransportEnrichment Qo.{u} C)))

variable {C}

/-- The object `X` of `Q C`. -/
def toQ (X : C) : QCat C := ForgetEnrichment.of SSet.{u} (show TransportEnrichment Qo.{u} C from X)

/-- The underlying object of `C`. -/
def ofQ (X : QCat C) : C := X

@[simp] lemma ofQ_toQ (X : C) : ofQ (toQ X) = X := rfl
@[simp] lemma toQ_ofQ (X : QCat C) : toQ (ofQ X) = X := rfl

theorem toQ_bijective : Function.Bijective (toQ : C → QCat C) := Function.bijective_id

theorem hom_eq (X Y : C) : (toQ X ⟶[SSet.{u}] toQ Y) = Qo.{u}.obj (X ⟶[SSet.{u}] Y) := rfl

/-- **The mapping objects of `Q C` are Kan.** -/
instance kan_hom (X Y : QCat C) : SSet.KanComplex (X ⟶[SSet.{u}] Y) :=
  kanComplex_Qo _

variable (C) in
/-- **The unit `C ⟶ Q C`**, an enriched functor with hom components `η^o`. -/
def unit : EnrichedFunctor SSet.{u} C (QCat C) where
  obj X := toQ X
  map X Y := η.app (X ⟶[SSet] Y)
  map_id X := by
    have h := η.naturality (eId SSet X)
    dsimp at h
    refine h.trans ?_
    rw [η_unit]; rfl
  map_comp X Y Z := by
    have h := η.naturality (eComp SSet X Y Z)
    dsimp at h
    refine h.trans ?_
    rw [η_tensor, Category.assoc]; rfl

theorem unit_map (X Y : C) : (unit C).map X Y = η.app (X ⟶[SSet] Y) := rfl

/-- **Each hom component of the unit is a weak equivalence.** -/
theorem unit_weak (X Y : C) : SSetW.IsWeakEquivalence ((unit C).map X Y) := η_weak _

theorem unit_obj_bijective : Function.Bijective (unit C).obj := toQ_bijective

/-! ### Functoriality -/

variable {D : Type u₂} [Category.{u} D] [SimplicialCategory D]
  {E : Type u₃} [Category.{u} E] [SimplicialCategory E]

/-- **`Q` on an enriched functor**: `Q G` with hom components `Q(G_{X,Y})`. -/
def qMap (G : EnrichedFunctor SSet.{u} C D) : EnrichedFunctor SSet.{u} (QCat C) (QCat D) where
  obj X := toQ (G.obj (ofQ X))
  map X Y := Qo.{u}.map (G.map (ofQ X) (ofQ Y))
  map_id X := by
    change (Functor.LaxMonoidal.ε Qo.{u} ≫ Qo.map (eId SSet (ofQ X))) ≫
        Qo.map (G.map (ofQ X) (ofQ X)) =
      Functor.LaxMonoidal.ε Qo.{u} ≫ Qo.map (eId SSet (G.obj (ofQ X)))
    rw [Category.assoc, ← Qo.map_comp, G.map_id]
  map_comp X Y Z := by
    change (Functor.LaxMonoidal.μ Qo.{u} _ _ ≫ Qo.map (eComp SSet (ofQ X) (ofQ Y) (ofQ Z))) ≫
        Qo.map (G.map (ofQ X) (ofQ Z)) =
      (Qo.map (G.map (ofQ X) (ofQ Y)) ⊗ₘ Qo.map (G.map (ofQ Y) (ofQ Z))) ≫
        Functor.LaxMonoidal.μ Qo.{u} _ _ ≫
        Qo.map (eComp SSet (G.obj (ofQ X)) (G.obj (ofQ Y)) (G.obj (ofQ Z)))
    rw [Category.assoc, ← Qo.map_comp, G.map_comp, Qo.map_comp,
      Functor.LaxMonoidal.μ_natural_assoc]

theorem qMap_map (G : EnrichedFunctor SSet.{u} C D) (X Y : C) :
    (qMap G).map (toQ X) (toQ Y) = Qo.{u}.map (G.map X Y) := rfl

theorem qMap_id : qMap (EnrichedFunctor.id SSet.{u} C) = EnrichedFunctor.id SSet (QCat C) :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => by
    exact (Category.comp_id _).trans (Qo.map_id _)

theorem qMap_comp (G : EnrichedFunctor SSet.{u} C D) (H : EnrichedFunctor SSet.{u} D E) :
    qMap (G.comp SSet H) = (qMap G).comp SSet (qMap H) :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => by
    exact (Category.comp_id _).trans (Qo.map_comp _ _)

/-- **`Q` commutes with the actual units**: `η_D ∘ G = Q G ∘ η_C`. -/
theorem unit_naturality (G : EnrichedFunctor SSet.{u} C D) :
    G.comp SSet (unit D) = (unit C).comp SSet (qMap G) :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => by
    exact (Category.comp_id _).trans (η.naturality (G.map X Y))

end StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ
