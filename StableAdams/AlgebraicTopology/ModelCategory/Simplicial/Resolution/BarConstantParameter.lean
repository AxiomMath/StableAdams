module

public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.BarCofinality
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.TensorFrame
public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.WeakInvariance
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.TwoIndexEvaluation
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Simplicial
import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.TensorAdjunction
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The constant-parameter comparison of resolution bars

The actual
constant-`q`-simplex map `𝖻(S_Xᵒᵖ × T_Y, K₀) ⟶ 𝖻(S_Xᵒᵖ × T_Y, K_q)` is a weak equivalence.

Proof: for fixed `m`, under the cotensor adjunction
`𝓜(Xⁿ, Y_m)_q ≃ Hom(Xⁿ, Y_m^{Δ[q]})` the row `n ↦ 𝓜(Xⁿ, Y_m)_q` is `Hom(X^•, Y_m^{Δ[q]})`, and the
constant-simplex map is postcomposition with `Y_m^{Δ[0]} → Y_m^{Δ[q]}`; it has the retraction
given by the vertex `Δ[0] → Δ[q]`, a trivial fibration (SM7), so postcomposition with it is a
trivial fibration out of the Reedy cofibrant `X^•` (resolution-Hom Brown invariance), and the
constant-simplex map is weak by two-out-of-three. Diagonal invariance in `(n, m)`, the
universe lift, the simplex-index two-variable evaluation (`SkeletalCoendPresentation.TwoIndexU.ev2`) and
two-out-of-three in the cofinality square conclude.
-/

open CategoryTheory Limits HomotopicalAlgebra Opposite Simplicial MonoidalCategory
  EnrichedCategory SimplicialCategory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ResBar

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

/-! ### Precomposition on simplices of mapping complexes -/

section Whisker

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Precomposition `Map(X', Y) ⟶ Map(X, Y)` with `f : X ⟶ X'` sends a `q`-simplex `g` to the
composite of the constant simplex of `f` with `g`. -/
lemma sHomFunctor_map_app_deg {X X' Y : C} (f : X ⟶ X') (q : ℕ) (g : (sHom X' Y).obj (op ⦋q⦌)) :
    (((sHomFunctor C).map f.op).app Y).app (op ⦋q⦌) g =
      (eComp SSet.{v} X X' Y).app (op ⦋q⦌)
        ((sHom X X').map (toZeroD q).op (homEquiv' X X' f), g) := by
  change (eComp SSet.{v} X X' Y).app _ ((eHomEquiv SSet.{v} f).app _ PUnit.unit, g) = _
  congr 2
  exact ConcreteCategory.congr_hom ((eHomEquiv SSet.{v} f).naturality (toZeroD q).op) PUnit.unit

end Whisker

/-! ### Simplices of mapping complexes as maps into cotensors -/

section Cotensor

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelFunctionComplex.SimplicialModelData M)

/-- `B^{Δ[q]}`. -/
noncomputable abbrev cot (q : ℕ) (B : M) : M := (D.cotensor.obj (op Δ[q])).obj B

/-- The constant-simplex map `B^{Δ[0]} ⟶ B^{Δ[q]}`. -/
noncomputable abbrev cq (q : ℕ) (B : M) : cot D 0 B ⟶ cot D q B :=
  (D.cotensor.map (SSet.stdSimplex.map (toZeroD q)).op).app B

/-- The vertex evaluation `B^{Δ[q]} ⟶ B^{Δ[0]}`. -/
noncomputable abbrev evq (q : ℕ) (B : M) : cot D q B ⟶ cot D 0 B :=
  (D.cotensor.map (SSet.stdSimplex.map (PuncturedCellRetraction.vertex0 ⦋q⦌)).op).app B

lemma cq_evq (q : ℕ) (B : M) : cq D q B ≫ evq D q B = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, ← Functor.map_comp]
  rw [show PuncturedCellRetraction.vertex0 ⦋q⦌ ≫ toZeroD q = 𝟙 _ from PuncturedCellRetraction.hom_to_zero_ext _ _]
  rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]

lemma ms_comp {A' A B : M} (a : A' ⟶ A) (q : ℕ) (g : A ⟶ cot D q B) :
    D.mapping_simplices' A' B q (a ≫ g) =
      (eComp SSet.{v} A' A B).app (op ⦋q⦌)
        ((sHom A' A).map (toZeroD q).op (homEquiv' A' A a), D.mapping_simplices' A B q g) := by
  change SSet.yonedaEquiv (D.cotensorEquiv A' B Δ[q] (a ≫ g)) = _
  rw [D.cotensorEquiv_naturality_A]
  exact sHomFunctor_map_app_deg a q _

lemma ms_post {A B : M} (q : ℕ) (g : A ⟶ cot D 0 B) :
    D.mapping_simplices' A B q (g ≫ cq D q B) =
      (sHom A B).map (toZeroD q).op (D.mapping_simplices' A B 0 g) := by
  change SSet.yonedaEquiv (D.cotensorEquiv A B Δ[q] (g ≫ _)) = _
  rw [D.cotensorEquiv_naturality_K]
  exact (SSet.yonedaEquiv_naturality (toZeroD q) _).symm

end Cotensor

/-! ### The constant-simplex map of coefficients -/

section Kappa

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (TF TC : MorphismProperty C) (X Y : C)

/-- **The constant-`q`-simplex map `K₀ ⟶ K_q`**, `f ↦ f` degenerated along `[q] → [0]`. -/
noncomputable def kappa (q : ℕ) : K TF TC X Y 0 ⟶ K TF TC X Y q where
  app P := TypeCat.ofHom fun f => (opF (C := C) (toZeroD q)).map f
  naturality P P' m := by
    ext f
    refine ((opF (C := C) (toZeroD q)).map_comp _ _).trans ?_
    erw [Functor.map_comp, opF_degF_map, opF_degF_map]
    rfl

lemma K_map_snd_id (q : ℕ) {U U' : SX TF X} (a : U' ⟶ U) (V : TY TC Y)
    (f : (K TF TC X Y q).obj (op U, V)) :
    (K TF TC X Y q).map ((a.op, 𝟙 V) : (op U, V) ⟶ (op U', V)) f = (degF q).map a.hom.left ≫ f := by
  change (degF q).map a.hom.left ≫ f ≫ (degF q).map (𝟙 V.obj.right) = _
  erw [(degF q).map_id, Category.comp_id]

end Kappa

/-! ### The rows of the resolution bisimplicial sets -/

section Rows

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SpecialCommaU MorphismProperty

variable {M : Type u} [Category.{v} M] [ModelCategory M] [HasColimitsOfSize.{0, 0} M]
  [HasLimitsOfSize.{0, 0} M] [SimplicialCategory M]
  (ffd₁ : FunctorialFactorizationData (cofibrations M) (trivialFibrations M))
  (ffd₂ : FunctorialFactorizationData (trivialCofibrations M) (fibrations M))
  (X Y : McfS M) (D : SimplicialModelData M)

/-- The bisimplicial set `(n, m) ↦ 𝓜(Xⁿ, Y_m)_q`. -/
noncomputable abbrev Pq (q : ℕ) : Bisimplicial.BisSet.{v} :=
  Functor.curry.obj (uRes ffd₁ ffd₂ X Y ⋙ K (TFcf M) (TCcf M) X Y q)

/-- The constant-simplex map `P₀ ⟶ P_q`. -/
noncomputable abbrev gq (q : ℕ) : Pq ffd₁ ffd₂ X Y 0 ⟶ Pq ffd₁ ffd₂ X Y q :=
  Functor.curry.map (Functor.whiskerLeft (uRes ffd₁ ffd₂ X Y) (kappa (TFcf M) (TCcf M) X Y q))

/-- `Y_m ∈ 𝓜`. -/
noncomputable abbrev Ym (m : SimplexCategoryᵒᵖ) : M := (Yr ffd₂ Y).obj m

lemma row_map_apply (q : ℕ) (m : SimplexCategoryᵒᵖ) {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n')
    (f : (sHom ((Xr ffd₁ X).obj n.unop) (Ym ffd₂ Y m)).obj (op ⦋q⦌)) :
    (((flipFunctor _ _ _).obj (Pq ffd₁ ffd₂ X Y q)).obj m).map θ f =
      (eComp SSet.{v} ((Xr ffd₁ X).obj n'.unop) ((Xr ffd₁ X).obj n.unop) (Ym ffd₂ Y m)).app (op ⦋q⦌)
        ((sHom ((Xr ffd₁ X).obj n'.unop) ((Xr ffd₁ X).obj n.unop)).map (toZeroD q).op
          (homEquiv' _ _ ((Xr ffd₁ X).map θ.unop)), f) := by
  change (K (TFcf M) (TCcf M) X Y q).map ((((xF ffd₁ X).map θ.unop).op, (yF ffd₂ Y).map (𝟙 m)) :
    (op ((xF ffd₁ X).obj n.unop), (yF ffd₂ Y).obj m) ⟶
      (op ((xF ffd₁ X).obj n'.unop), (yF ffd₂ Y).obj m)) f = _
  rw [(yF ffd₂ Y).map_id]
  exact K_map_snd_id (TFcf M) (TCcf M) X Y q ((xF ffd₁ X).map θ.unop) ((yF ffd₂ Y).obj m) f

/-- **The row `n ↦ 𝓜(Xⁿ, Y_m)_q` is `Hom(X^•, Y_m^{Δ[q]})`.** -/
noncomputable def rowIso (q : ℕ) (m : SimplexCategoryᵒᵖ) :
    ((flipFunctor _ _ _).obj (Pq ffd₁ ffd₂ X Y q)).obj m ≅
      PuncturedCellRetraction.homCosimp (Xr ffd₁ X) (cot D q (Ym ffd₂ Y m)) :=
  NatIso.ofComponents
    (fun n => (D.mapping_simplices' ((Xr ffd₁ X).obj n.unop) (Ym ffd₂ Y m) q).symm.toIso)
    (fun {n n'} θ => by
      ext f
      apply (D.mapping_simplices' ((Xr ffd₁ X).obj n'.unop) (Ym ffd₂ Y m) q).injective
      refine (Equiv.apply_symm_apply _ _).trans (Eq.trans ?_ (ms_comp D ((Xr ffd₁ X).map θ.unop) q
        ((D.mapping_simplices' ((Xr ffd₁ X).obj n.unop) (Ym ffd₂ Y m) q).symm f)).symm)
      refine (row_map_apply ffd₁ ffd₂ X Y q m θ f).trans ?_
      erw [Equiv.apply_symm_apply])

/-- Under the row isomorphisms the constant-simplex map is postcomposition with
`Y_m^{Δ[0]} ⟶ Y_m^{Δ[q]}`. -/
lemma row_gq (q : ℕ) (m : SimplexCategoryᵒᵖ) :
    ((flipFunctor _ _ _).map (gq ffd₁ ffd₂ X Y q)).app m =
      (rowIso ffd₁ ffd₂ X Y D 0 m).hom ≫ PuncturedCellRetraction.homCosimpMapR (Xr ffd₁ X) (cq D q (Ym ffd₂ Y m)) ≫
        (rowIso ffd₁ ffd₂ X Y D q m).inv := by
  ext n f
  refine Eq.trans ?_ (ms_post D q ((D.mapping_simplices' ((Xr ffd₁ X).obj n.unop)
    (Ym ffd₂ Y m) 0).symm f)).symm
  erw [Equiv.apply_symm_apply]
  rfl

include D in
/-- **Each row of the constant-simplex map is weak.** -/
theorem row_gq_weak (q : ℕ) (m : SimplexCategoryᵒᵖ) :
    SSetW.IsWeakEquivalence (((flipFunctor _ _ _).map (gq ffd₁ ffd₂ X Y q)).app m) := by
  have : IsFibrant (Ym ffd₂ Y m) := StrictSequentialSpectrumModel.SpecialResolution.simpRes_level_isFibrant ffd₂ (bfo Y) m
  have := PuncturedCellRetraction.mono_stdSimplex_map.{v} (PuncturedCellRetraction.vertex0 ⦋q⦌)
  have hev := PuncturedCellRetraction.SimplicialModelData.trivialFibration_cotensor_map D (Ym ffd₂ Y m)
    (SSet.stdSimplex.{v}.map (PuncturedCellRetraction.vertex0 ⦋q⦌)) (PuncturedCellRetraction.isWeakEquivalence_stdSimplex_vertex0 _)
  have : Fibration (evq D q (Ym ffd₂ Y m)) := (HomotopicalAlgebra.fibration_iff _).2 hev.1
  have : WeakEquivalence (evq D q (Ym ffd₂ Y m)) :=
    (HomotopicalAlgebra.weakEquivalence_iff _).2 hev.2
  have : IsCofibrant (show ReedyFunctorialFactorization.Reedy.ReedyDiagram ReedyFunctorialFactorization.SimplexReedy.reedy M from Xr ffd₁ X) :=
    StrictSequentialSpectrumModel.SpecialResolution.coRes_isCofibrant ffd₁ (bfo X)
  have hR := SimplicialModelFunctionComplex.weak_of_rlp_I (PuncturedCellRetraction.rlp_I_homCosimpMapR
    (show ReedyFunctorialFactorization.Reedy.ReedyDiagram ReedyFunctorialFactorization.SimplexReedy.reedy M from Xr ffd₁ X) (evq D q (Ym ffd₂ Y m)))
  have hc : SSetW.IsWeakEquivalence
      (PuncturedCellRetraction.homCosimpMapR (Xr ffd₁ X) (cq D q (Ym ffd₂ Y m))) := by
    refine SSetW.IsWeakEquivalence.of_comp_left hR ?_
    have : PuncturedCellRetraction.homCosimpMapR (Xr ffd₁ X) (cq D q (Ym ffd₂ Y m)) ≫
        PuncturedCellRetraction.homCosimpMapR (Xr ffd₁ X) (evq D q (Ym ffd₂ Y m)) = 𝟙 _ := by
      ext n g
      exact (Category.assoc (g : (Xr ffd₁ X).obj n.unop ⟶ _) _ _).trans
        ((congrArg ((g : (Xr ffd₁ X).obj n.unop ⟶ _) ≫ ·) (cq_evq D q _)).trans
          (Category.comp_id _))
    rw [this]
    exact SSetW.isWeakEquivalence_id _
  rw [row_gq ffd₁ ffd₂ X Y D]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (hc.comp (SSetW.isWeakEquivalence_of_isIso _))

include D in
/-- **The diagonal of the constant-simplex map is weak.** -/
theorem diag_gq_weak (q : ℕ) :
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (gq ffd₁ ffd₂ X Y q)) :=
  Diagonal.diag_weakEquivalence_of_levelwise_inner _ (row_gq_weak ffd₁ ffd₂ X Y D q)

end Rows

/-! ### Bars over `AsSmall (Δᵒᵖ)²` and the two-index bar -/

section AsB2

universe w

variable (G : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type w)

lemma uncurry_curry_map {a b : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} (h : a ⟶ b) (x : G.obj a) :
    (Functor.uncurry.obj (Functor.curry.obj G)).map h x = G.map h x := by
  change G.map ((𝟙 b.1, h.2) : (b.1, a.2) ⟶ b) (G.map ((h.1, 𝟙 a.2) : a ⟶ (b.1, a.2)) x) = _
  rw [← Functor.map_comp_apply]
  exact congrArg (fun k => G.map k x) (Prod.ext (Category.comp_id h.1) (Category.id_comp h.2))

/-- **`𝖡(AsSmall (Δᵒᵖ)², G) ⟶ 𝖡((Δᵒᵖ)², uncurry (curry G))`**, chains unchanged. -/
def asB2 : StrictSequentialSpectrumModel.RoofConv.Bar.bar (AsSmall.down ⋙ SkeletalCoendPresentation.BarU.discrete G) ⟶
    SkeletalCoendPresentation.BarU.bar (SkeletalCoendPresentation.BarU.discrete (Functor.uncurry.obj (Functor.curry.obj G))) where
  app n :=
    { app := fun m => TypeCat.ofHom fun x => ⟨x.1 ⋙ AsSmall.down, x.2⟩
      naturality := fun _ _ _ => rfl }
  naturality n n' θ := by
    ext m x
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (uncurry_curry_map G _ x.2).symm

instance : IsIso (asB2 G) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (asB2 G) fun n => ?_
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ ((asB2 G).app n) fun m => ?_
  rw [isIso_iff_bijective]
  exact Function.bijective_iff_has_inverse.2 ⟨fun x => ⟨x.1 ⋙ AsSmall.up, x.2⟩,
    fun _ => rfl, fun _ => rfl⟩

lemma asB2_naturality {G G' : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type w} (β : G ⟶ G') :
    SignedWordHammockDiagram.BarCof.barMap (Functor.whiskerLeft AsSmall.down
        (Functor.whiskerRight β (Functor.const SimplexCategoryᵒᵖ))) ≫ asB2 G' =
      asB2 G ≫ SkeletalCoendPresentation.BarU.barMap (Functor.whiskerRight
        (Functor.uncurry.map (Functor.curry.map β)) (Functor.const SimplexCategoryᵒᵖ)) := by
  ext n m x
  rfl

end AsB2

/-! ### The constant-parameter comparison -/

section Main

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SpecialCommaU MorphismProperty

variable {M : Type u} [Category.{v} M] [ModelCategory M] [HasColimitsOfSize.{0, 0} M]
  [HasLimitsOfSize.{0, 0} M] [SimplicialCategory M]
  (ffd₁ : FunctorialFactorizationData (cofibrations M) (trivialFibrations M))
  (ffd₂ : FunctorialFactorizationData (trivialCofibrations M) (fibrations M))
  (X Y : McfS M)

/-- The constant-simplex map of the lifted coefficients `Kbig 0 ⟶ Kbig q`. -/
noncomputable def kBig (q : ℕ) : Kbig X Y 0 ⟶ Kbig X Y q :=
  Functor.whiskerRight (Functor.whiskerLeft ULiftHom.down
    (Functor.whiskerRight (kappa (TFcf M) (TCcf M) X Y q) uliftFunctor.{u, v}))
    (Functor.const SimplexCategoryᵒᵖ)

/-- **The actual constant-`q`-simplex map** `𝖻(S_Xᵒᵖ × T_Y, K₀) ⟶ 𝖻(S_Xᵒᵖ × T_Y, K_q)`. -/
noncomputable def constMap (q : ℕ) :
    Bisimplicial.diag.obj (StrictSequentialSpectrumModel.RoofConv.Bar.bar (Kbig X Y 0)) ⟶
      Bisimplicial.diag.obj (StrictSequentialSpectrumModel.RoofConv.Bar.bar (Kbig X Y q)) :=
  Bisimplicial.diag.map (SignedWordHammockDiagram.BarCof.barMap (kBig X Y q))

/-- The coefficient diagram `(n, m) ↦ ULift 𝓜(Xⁿ, Y_m)_q` on `(Δᵒᵖ)²`. -/
noncomputable abbrev Gq (q : ℕ) : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type (max v u) :=
  uRes ffd₁ ffd₂ X Y ⋙ K (TFcf M) (TCcf M) X Y q ⋙ uliftFunctor.{u, v}

/-- The constant-simplex map of `Gq`. -/
noncomputable abbrev βq (q : ℕ) : Gq ffd₁ ffd₂ X Y 0 ⟶ Gq ffd₁ ffd₂ X Y q :=
  Functor.whiskerLeft (uRes ffd₁ ffd₂ X Y)
    (Functor.whiskerRight (kappa (TFcf M) (TCcf M) X Y q) uliftFunctor.{u, v})

variable (D : SimplicialModelData M)

include D in
/-- The constant-simplex map of the resolution bars over `(Δᵒᵖ)²` is weak. -/
theorem resBar_const_weak (q : ℕ) :
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (SignedWordHammockDiagram.BarCof.barMap
      (Functor.whiskerLeft (uBig ffd₁ ffd₂ X Y) (kBig X Y q)))) := by
  have hdiag : SSetW.IsWeakEquivalence
      (Bisimplicial.diag.map (Functor.curry.map (βq ffd₁ ffd₂ X Y q))) :=
    ULiftReal.isWeakEquivalence_ulift.{u, v} _ (diag_gq_weak ffd₁ ffd₂ X Y D q)
  have hB2 : SSetW.IsWeakEquivalence
      (SkeletalCoendPresentation.TwoIndexU.B2map (Functor.curry.map (βq ffd₁ ffd₂ X Y q))) := by
    refine SSetW.IsWeakEquivalence.of_comp_left (SkeletalCoendPresentation.TwoIndexU.ev2_weak _) ?_
    rw [SkeletalCoendPresentation.TwoIndexU.ev2_naturality]
    exact (SkeletalCoendPresentation.TwoIndexU.ev2_weak _).comp hdiag
  have hsq := (Functor.map_comp _ _ _).symm.trans ((congrArg Bisimplicial.diag.map
    (asB2_naturality (βq ffd₁ ffd₂ X Y q))).trans (Functor.map_comp _ _ _))
  refine SSetW.IsWeakEquivalence.of_comp_left
    (SSetW.isWeakEquivalence_of_isIso (Bisimplicial.diag.map (asB2 (Gq ffd₁ ffd₂ X Y q)))) ?_
  have h3 : SSetW.IsWeakEquivalence (Bisimplicial.diag.map (asB2 (Gq ffd₁ ffd₂ X Y 0)) ≫
      SkeletalCoendPresentation.TwoIndexU.B2map (Functor.curry.map (βq ffd₁ ffd₂ X Y q))) :=
    (SSetW.isWeakEquivalence_of_isIso _).comp hB2
  exact (congrArg SSetW.IsWeakEquivalence hsq).mpr h3

include ffd₁ ffd₂ D in
/-- **The constant-parameter comparison of resolution bars.** The actual
constant-`q`-simplex map `𝖻(S_Xᵒᵖ × T_Y, K₀) ⟶ 𝖻(S_Xᵒᵖ × T_Y, K_q)` is a weak equivalence. -/
theorem constMap_weak (q : ℕ) : SSetW.IsWeakEquivalence (constMap X Y q) := by
  have hsq : Bisimplicial.diag.map (SignedWordHammockDiagram.BarCof.barReindex (uBig ffd₁ ffd₂ X Y) (Kbig X Y 0)) ≫
      constMap X Y q =
      Bisimplicial.diag.map (SignedWordHammockDiagram.BarCof.barMap
        (Functor.whiskerLeft (uBig ffd₁ ffd₂ X Y) (kBig X Y q))) ≫
        Bisimplicial.diag.map (SignedWordHammockDiagram.BarCof.barReindex (uBig ffd₁ ffd₂ X Y) (Kbig X Y q)) := by
    rw [constMap, ← Bisimplicial.diag.map_comp, ← Bisimplicial.diag.map_comp]
    congr 1
  refine SSetW.IsWeakEquivalence.of_comp_right (resolution_bar_cofinal ffd₁ ffd₂ X Y 0) ?_
  rw [hsq]
  exact (resBar_const_weak ffd₁ ffd₂ X Y D q).comp (resolution_bar_cofinal ffd₁ ffd₂ X Y q)

end Main

end StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ResBar
