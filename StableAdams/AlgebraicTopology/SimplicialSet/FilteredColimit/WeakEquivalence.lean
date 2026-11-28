module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.FilteredColimit.HornFillingFunctor
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
public import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.BaseChange
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.SimplicialSet.FilteredColimit.HornFillingKan
public import StableAdams.AlgebraicTopology.SimplicialSet.FilteredColimit.LiftingProperty
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Filtered colimits preserve Kan–Quillen weak equivalences

For every small filtered `J` and `f : F ⟶ G` in `J ⥤ SSet.{0}` with every component a weak equivalence,
`colimMap f` is a weak equivalence (no fibrancy, injectivity or sequential hypothesis).

* `kfJ`, `kBrown*`: Ken Brown's factorization of `(f_j, 𝟙)` by the functorial small object factorization for
  `J`, performed functorially in `j`; for Kan-valued diagrams its projections are componentwise trivial
  fibrations, so their colimits are trivial fibrations (`rlp_I_colimMap`): **`weak_colimMap_of_kan`**.
* **`isWeakEquivalence_colimMap_filtered`**: the general case, by the Kan replacement `fillR`, which commutes
  with filtered colimits (`fillR_preservesFiltered`) and has a weak unit (`fillη_weak`).
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.KQFiltered

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory

noncomputable section

/-- The functorial small object factorization for horn inclusions. -/
abbrev kfJ : FunctorialFactorizationData J.{0}.rlp.llp J.{0}.rlp :=
  functorialFactorizationData J.rlp.llp J.rlp

variable {K : Type} [SmallCategory K] {F G : K ⥤ SSet.{0}} (f : F ⟶ G)

/-- `k ↦ ((f_k, 𝟙) : F_k ⟶ G_k ⨯ F_k)`. -/
def kBrownArrow : K ⥤ CategoryTheory.Arrow SSet.{0} where
  obj k := CategoryTheory.Arrow.mk (prod.lift (f.app k) (𝟙 (F.obj k)))
  map u := CategoryTheory.Arrow.homMk (F.map u) (prod.map (G.map u) (F.map u)) (by
    apply prod.hom_ext <;> simp [f.naturality])
  map_id k := by ext <;> simp
  map_comp u v := by ext <;> simp

abbrev kBrownZ : K ⥤ SSet.{0} := kBrownArrow f ⋙ kfJ.Z

def kBrownI : F ⟶ kBrownZ f where
  app k := kfJ.i.app ((kBrownArrow f).obj k)
  naturality _ _ u := kfJ.i.naturality ((kBrownArrow f).map u)

def kBrownFst : kBrownArrow f ⋙ CategoryTheory.Arrow.rightFunc ⟶ G where
  app k := (prod.fst : G.obj k ⨯ F.obj k ⟶ G.obj k)
  naturality _ _ u := prod.map_fst (G.map u) (F.map u)

def kBrownSnd : kBrownArrow f ⋙ CategoryTheory.Arrow.rightFunc ⟶ F where
  app k := (prod.snd : G.obj k ⨯ F.obj k ⟶ F.obj k)
  naturality _ _ u := prod.map_snd (G.map u) (F.map u)

def kBrownPFst : kBrownZ f ⟶ G := Functor.whiskerLeft (kBrownArrow f) kfJ.p ≫ kBrownFst f
def kBrownPSnd : kBrownZ f ⟶ F := Functor.whiskerLeft (kBrownArrow f) kfJ.p ≫ kBrownSnd f

lemma kBrownI_fac (k : K) :
    (kBrownI f).app k ≫ kfJ.p.app ((kBrownArrow f).obj k) = prod.lift (f.app k) (𝟙 (F.obj k)) :=
  kfJ.fac_app

lemma kBrownI_PFst : kBrownI f ≫ kBrownPFst f = f := by
  ext k : 2
  have h := congrArg (fun x : F.obj k ⟶ G.obj k ⨯ F.obj k =>
    x ≫ (prod.fst : G.obj k ⨯ F.obj k ⟶ G.obj k)) (kBrownI_fac f k)
  simp only [prod.lift_fst] at h
  exact (Category.assoc _ _ _).symm.trans h

lemma kBrownI_PSnd : kBrownI f ≫ kBrownPSnd f = 𝟙 F := by
  ext k : 2
  have h := congrArg (fun x : F.obj k ⟶ G.obj k ⨯ F.obj k =>
    x ≫ (prod.snd : G.obj k ⨯ F.obj k ⟶ F.obj k)) (kBrownI_fac f k)
  simp only [prod.lift_snd] at h
  exact (Category.assoc _ _ _).symm.trans h

lemma rlp_J_prod_fst {X Y : SSet.{0}} (hX : J.rlp (terminal.from X)) :
    J.rlp (prod.fst : Y ⨯ X ⟶ Y) :=
  J.rlp.of_isPullback (IsPullback.of_hasBinaryProduct' Y X).flip hX

lemma rlp_J_prod_snd {X Y : SSet.{0}} (hY : J.rlp (terminal.from Y)) :
    J.rlp (prod.snd : Y ⨯ X ⟶ X) :=
  J.rlp.of_isPullback (IsPullback.of_hasBinaryProduct' Y X) hY

lemma kBrownI_weak (k : K) : SSetW.IsWeakEquivalence ((kBrownI f).app k) :=
  KanQuillen.anodyneExtensions_le_weakEquivalences _ (kfJ.hi _)

theorem kBrownPFst_rlp (hf : ∀ k, SSetW.IsWeakEquivalence (f.app k))
    (hF : ∀ k, J.rlp (terminal.from (F.obj k))) (k : K) : I.rlp ((kBrownPFst f).app k) := by
  refine KanQuillen.rlp_I_of_rlp_J _ (J.rlp.comp_mem _ _ (kfJ.hp _) (rlp_J_prod_fst (hF k))) ?_
  refine SSetW.IsWeakEquivalence.of_comp_right (kBrownI_weak f k) ?_
  have e : (kBrownI f).app k ≫ (kBrownPFst f).app k = f.app k :=
    congrArg (fun α => NatTrans.app α k) (kBrownI_PFst f)
  rw [e]; exact hf k

theorem kBrownPSnd_rlp (hG : ∀ k, J.rlp (terminal.from (G.obj k))) (k : K) :
    I.rlp ((kBrownPSnd f).app k) := by
  refine KanQuillen.rlp_I_of_rlp_J _ (J.rlp.comp_mem _ _ (kfJ.hp _) (rlp_J_prod_snd (hG k))) ?_
  refine SSetW.IsWeakEquivalence.of_comp_right (kBrownI_weak f k) ?_
  have e : (kBrownI f).app k ≫ (kBrownPSnd f).app k = 𝟙 (F.obj k) :=
    congrArg (fun α => NatTrans.app α k) (kBrownI_PSnd f)
  rw [e]; exact SSetW.isWeakEquivalence_id _

lemma colimMap_comp'' {A B C : K ⥤ SSet.{0}} (α : A ⟶ B) (β : B ⟶ C) :
    colimMap (α ≫ β) = colimMap α ≫ colimMap β := by
  apply colimit.hom_ext; intro j; simp

lemma colimMap_id'' (A : K ⥤ SSet.{0}) : colimMap (𝟙 A) = 𝟙 (colimit A) := by
  apply colimit.hom_ext; intro j; simp

/-- **Filtered colimits of weak equivalences between Kan-valued diagrams are weak.** -/
theorem weak_colimMap_of_kan [IsFiltered K] (hf : ∀ k, SSetW.IsWeakEquivalence (f.app k))
    (hF : ∀ k, J.rlp (terminal.from (F.obj k))) (hG : ∀ k, J.rlp (terminal.from (G.obj k))) :
    SSetW.IsWeakEquivalence (colimMap f) := by
  have h1 := KanQuillen.rlp_I_le_weakEquivalences _ (rlp_I_colimMap _ (kBrownPFst_rlp f hf hF))
  have h2 := KanQuillen.rlp_I_le_weakEquivalences _ (rlp_I_colimMap _ (kBrownPSnd_rlp f hG))
  have hi : SSetW.IsWeakEquivalence (colimMap (kBrownI f)) := by
    refine SSetW.IsWeakEquivalence.of_comp_left h2 ?_
    rw [← colimMap_comp'', kBrownI_PSnd, colimMap_id'']
    exact SSetW.isWeakEquivalence_id _
  rw [← kBrownI_PFst f, colimMap_comp'']
  exact hi.comp h1

/-- `colim (F ⋙ fillR)` and `fillR (colim F)` agree compatibly with the units. -/
lemma colimMap_fillη (A : K ⥤ SSet.{0}) [IsFiltered K] :
    colimMap (Functor.whiskerLeft A fillη) ≫ (preservesColimitIso fillR A).inv =
      fillη.app (colimit A) := by
  apply colimit.hom_ext
  intro j
  rw [ι_colimMap_assoc, Functor.whiskerLeft_app, ι_preservesColimitIso_inv]
  exact (fillη.naturality (colimit.ι A j)).symm

lemma weak_colimMap_fillη (A : K ⥤ SSet.{0}) [IsFiltered K] :
    SSetW.IsWeakEquivalence (colimMap (Functor.whiskerLeft A fillη)) := by
  have e : colimMap (Functor.whiskerLeft A fillη) =
      fillη.app (colimit A) ≫ (preservesColimitIso fillR A).hom := by
    rw [← colimMap_fillη, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e]
  exact (fillη_weak _).comp (SSetW.isWeakEquivalence_of_isIso _)

/-- **Filtered colimits preserve Kan–Quillen weak equivalences.** -/
theorem isWeakEquivalence_colimMap_filtered [IsFiltered K]
    (hf : ∀ k, SSetW.IsWeakEquivalence (f.app k)) : SSetW.IsWeakEquivalence (colimMap f) := by
  have hRf : ∀ k, SSetW.IsWeakEquivalence ((Functor.whiskerRight f fillR).app k) := fun k => by
    refine SSetW.IsWeakEquivalence.of_comp_right (fillη_weak (F.obj k)) ?_
    have e : fillη.app (F.obj k) ≫ fillR.map (f.app k) = f.app k ≫ fillη.app (G.obj k) :=
      (fillη.naturality (f.app k)).symm
    change SSetW.IsWeakEquivalence (fillη.app (F.obj k) ≫ fillR.map (f.app k))
    rw [e]; exact (hf k).comp (fillη_weak _)
  have hK := weak_colimMap_of_kan (Functor.whiskerRight f fillR) hRf
    (fun k => fillR_rlp_J (F.obj k)) (fun k => fillR_rlp_J (G.obj k))
  have sq : colimMap (Functor.whiskerLeft F fillη) ≫ colimMap (Functor.whiskerRight f fillR) =
      colimMap f ≫ colimMap (Functor.whiskerLeft G fillη) := by
    rw [← colimMap_comp'', ← colimMap_comp'']
    congr 1
    ext k : 2
    exact (fillη.naturality (f.app k)).symm
  have h2 := (weak_colimMap_fillη F).comp hK
  rw [sq] at h2
  exact SSetW.IsWeakEquivalence.of_comp_left (weak_colimMap_fillη G) h2

end

end StableAdams.ConnectiveComplexKTheory.KQFiltered
