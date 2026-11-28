module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.Functoriality
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.RowFibrationReplacement
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.FaceDiagramLatching
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.FinitePosetLatching
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SequentialUnion
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.FiniteDirectCocone
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SpanBaseComparison
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The boundary attaching square

The square `B_N → F_n p` of the proof of sharp diagonal descent
(`N = n + 1`): the boundary simplex `∂Δ[N]` is the colimit of its proper faces `Δ[S]`
(`bdIsColimit`); the face diagram `S ↦ E_N × Δ[S]` is a finite direct diagram with mono latching
maps (`mono_latchMap_faceT`); for a nonempty proper face `S`, `|S| = k + 1`, the face leg factors
as `E_N × Δ[S] ≅ E_N × Δ[k] → E_k × Δ[k] → F_n E` (`faceLeg_eq`), so its square is the paste of
an isomorphism square, the product with `Δ[k]` of the outer operator square, and the degree-`k`
chart square; the empty face gives an empty square. Fixed-base comparison over the sharp map
`F_n p` gives `bd_hc`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MorphismProperty
  HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
  StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.SkelDiag StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SkelFilt StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SkelPush
  StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.Cube StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy

attribute [local instance] KanQuillen.modelCategory

/-! ### Products on the left preserve mono latching maps -/

lemma mono_whiskerLeft_sset (X : SSet.{u}) {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Mono (X ◁ f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro r
  rw [mono_iff_injective]
  have hf : Mono f := inferInstance
  rw [NatTrans.mono_iff_mono_app] at hf
  have hi := (mono_iff_injective _).1 (hf r)
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext h1 (hi h2)

theorem mono_desc_tensorLeft {J : Type} [SmallCategory J] (F : J ⥤ SSet.{u}) (c : Cocone F)
    (hc : Mono (colimit.desc F c)) (X : SSet.{u}) :
    Mono (colimit.desc (F ⋙ tensorLeft X) ((tensorLeft X).mapCocone c)) := by
  have e : colimit.desc (F ⋙ tensorLeft X) ((tensorLeft X).mapCocone c) =
      (preservesColimitIso (tensorLeft X) F).inv ≫ (tensorLeft X).map (colimit.desc F c) := by
    refine colimit.hom_ext fun j => ?_
    rw [colimit.ι_desc, ι_preservesColimitIso_inv_assoc, ← Functor.map_comp, colimit.ι_desc]
    rfl
  rw [e]
  have : Mono ((tensorLeft X).map (colimit.desc F c)) := mono_whiskerLeft_sset X _
  infer_instance

/-! ### The boundary as the colimit of its proper faces -/

variable (N : ℕ)

/-- Proper vertex subsets of `[N]`. -/
abbrev FP := BelowV N Finset.univ

/-- The cardinality degree. -/
def fcard : FP N → ℕ := fun S => S.1.card

lemma fcard_strictMono : StrictMono (fcard N) := fun _ _ h => Finset.card_lt_card h

/-- The direct degree on `PL (FP N)`. -/
abbrev fdeg : PL.{u} (FP N) → ℕ := pdeg (fcard N)

lemma fdeg_lt : ∀ ⦃X Y : PL.{u} (FP N)⦄ (g : X ⟶ Y), ¬ identities _ g → fdeg N X < fdeg N Y :=
  pdeg_lt (fcard N) (fcard_strictMono N)

lemma exists_not_mem (S : FP N) : ∃ j, j ∉ S.1 := by
  by_contra h
  push_neg at h
  exact (ne_of_lt S.2) (Finset.eq_univ_of_forall h)

lemma face_le_boundary (S : FP N) : SSet.stdSimplex.face.{u} S.1 ≤ ∂Δ[N] := by
  obtain ⟨j, hj⟩ := exists_not_mem N S
  refine le_trans ((SSet.stdSimplex.face_le_face_iff _ _).2 ?_) (SSet.face_singleton_compl_le_boundary j)
  intro i hi
  simp only [Finset.mem_compl, Finset.mem_singleton]
  rintro rfl
  exact hj hi

/-- The cocone of proper faces with point `∂Δ[N]`. -/
def bdCocone : Cocone (faceBelow.{u} N Finset.univ) where
  pt := (∂Δ[N] : SSet.{u})
  ι :=
    { app := fun S => SSet.Subcomplex.homOfLE (face_le_boundary N S)
      naturality := fun _ _ _ => rfl }

lemma vimg_lt_univ {r : SimplexCategoryᵒᵖ} (x : (Δ[N] : SSet.{u}).obj r)
    (hx : x ∈ (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).obj r) : vimg N x < Finset.univ := by
  refine lt_of_le_of_ne (Finset.subset_univ _) fun h => hx ?_
  intro j
  have hj : j ∈ vimg N x := by rw [h]; exact Finset.mem_univ j
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hj
  exact ⟨i, hi⟩

lemma bd_desc_ι : colimit.desc _ (bdCocone.{u} N) ≫ (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).ι =
    faceLatchMap.{u} N Finset.univ ≫ (SSet.stdSimplex.face.{u} Finset.univ).ι := by
  refine colimit.hom_ext fun S => ?_
  erw [colimit.ι_desc_assoc]
  rw [faceLatchMap]
  erw [colimit.ι_desc_assoc]
  rfl

instance isIso_bd_desc : IsIso (colimit.desc _ (bdCocone.{u} N)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro r
  rw [isIso_iff_bijective]
  constructor
  · intro a b hab
    have hm := mono_faceLatchMap.{u} N Finset.univ
    rw [NatTrans.mono_iff_mono_app] at hm
    apply (mono_iff_injective _).1 (hm r)
    have key : ∀ x, ((faceLatchMap.{u} N Finset.univ).app r x).1 =
        ((colimit.desc _ (bdCocone.{u} N)).app r x).1 := fun x => by
      have := congrArg (fun φ => φ.app r x) (bd_desc_ι N)
      exact this.symm
    exact Subtype.ext ((key a).trans ((congrArg Subtype.val hab).trans (key b).symm))
  · rintro ⟨x, hx⟩
    refine ⟨(colimit.ι (faceBelow.{u} N Finset.univ) ⟨vimg N x, vimg_lt_univ N x hx⟩).app r
      ⟨x, mem_face_vimg N x⟩, ?_⟩
    change ((colimit.ι _ _ ≫ colimit.desc _ (bdCocone.{u} N)).app r) _ = _
    rw [colimit.ι_desc]
    rfl

/-- **`∂Δ[N]` is the colimit of its proper faces.** -/
noncomputable def bdIsColimit : IsColimit (bdCocone.{u} N) :=
  have : IsIso ((colimit.isColimit _).desc (bdCocone.{u} N)) := isIso_bd_desc N
  IsColimit.ofPointIso (colimit.isColimit _)

/-! ### The face diagram `S ↦ E_N × Δ[S]` -/

variable (E Y : BisSet.{u})

/-- The face diagram in `Type u`. -/
noncomputable def faceT : PL.{u} (FP N) ⥤ SSet.{u} :=
  downF ⋙ faceBelow.{u} N Finset.univ ⋙ tensorLeft (E.obj (op ⦋N⦌))

/-- `BelowV N S ≃o {S' ∈ FP N // S' < S}`. -/
def belowIsoV (x : PL.{u} (FP N)) : BelowV N x.down.1 ≃o {y : FP N // y < x.down} where
  toFun T := ⟨⟨T.1, lt_of_lt_of_le T.2 (Finset.subset_univ _)⟩, T.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem mono_latchMap_faceT (x : PL.{u} (FP N)) :
    Mono (latchMap (SimplicialModelFunctionComplex.directReedy (fdeg N) (fdeg_lt N)) (faceT N E) x) :=
  mono_latchMap_of_final _ _ _ x (belowFunOf x (belowIsoV N x))
    (mono_desc_tensorLeft _ _ (mono_faceLatchMap.{u} N x.down.1) (E.obj (op ⦋N⦌)))

/-- The cocone with point `E_N × ∂Δ[N]`. -/
noncomputable def faceTCocone : Cocone (faceT N E) :=
  (tensorLeft (E.obj (op ⦋N⦌))).mapCocone ((bdCocone.{u} N).whisker downF)

noncomputable def faceTIsColimit : IsColimit (faceTCocone N E) :=
  isColimitOfPreserves _ ((Functor.Final.isColimitWhiskerEquiv downF _).symm (bdIsColimit N))

variable {E Y} (p : E ⟶ Y)

/-- The map of face diagrams. -/
noncomputable def faceTMap : faceT N E ⟶ faceT N Y where
  app S := p.app (op ⦋N⦌) ▷ _
  naturality _ _ _ := whisker_exchange _ _

lemma faceTCocone_ι (S : PL.{u} (FP N)) :
    (faceTCocone N E).ι.app S = E.obj (op ⦋N⦌) ◁ SSet.Subcomplex.homOfLE (face_le_boundary N S.down) :=
  rfl

lemma faceTCocone_nat (S : PL.{u} (FP N)) :
    (faceTCocone N E).ι.app S ≫ (p.app (op ⦋N⦌) ▷ (∂Δ[N] : SSet.{u})) =
      (faceTMap N p).app S ≫ (faceTCocone N Y).ι.app S :=
  whisker_exchange _ _

/-! ### The boundary map `E_N × ∂Δ[N] ⟶ F_n E` -/

variable (E) in
/-- The boundary leg of the attaching map (`N = n + 1`). -/
noncomputable def bd (n : ℕ) : E.obj (op ⦋n + 1⦌) ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ skelF E n :=
  SSet.Subcomplex.unionProd.ι₁ (latchSub E (n + 1)) ∂Δ[n + 1] ≫ attach E n

variable (E) in
lemma bd_ιF (n : ℕ) : bd E n ≫ ιF E n = (E.obj (op ⦋n + 1⦌) ◁ (∂Δ[n + 1]).ι) ≫ comp E ⦋n + 1⦌ := by
  unfold bd
  rw [Category.assoc, attach_ιF]
  erw [SSet.Subcomplex.unionProd.ι₁_ι_assoc]

lemma bd_Fp (n : ℕ) : bd E n ≫ Fp p n = (p.app (op ⦋n + 1⦌) ▷ (∂Δ[n + 1] : SSet.{u})) ≫ bd Y n := by
  unfold bd
  rw [Category.assoc, attach_Fp, ← Category.assoc, ι₁_Pp, Category.assoc]

/-- The chart hypothesis at level `n`. -/
def ChartHC (n : ℕ) : Prop :=
  ∀ j (hj : j ≤ n), IsHomotopyCartesian sSetFact (chart Y n j hj) (Fp p n)
    (p.app (op ⦋j⦌) ▷ Δ[j]) (chart E n j hj) (chart_Fp p n j hj).symm

/-! ### The face legs -/

section Leg

variable {n : ℕ} (S : PL.{u} (FP (n + 1)))

variable (E) in
/-- The face leg `E_N × Δ[S] ⟶ F_n E`. -/
noncomputable def faceLeg :
    E.obj (op ⦋n + 1⦌) ⊗ (SSet.stdSimplex.face.{u} S.down.1 : SSet.{u}) ⟶ skelF E n :=
  (E.obj (op ⦋n + 1⦌) ◁ SSet.Subcomplex.homOfLE (face_le_boundary (n + 1) S.down)) ≫ bd E n

lemma faceLeg_ιF : faceLeg E S ≫ ιF E n =
    (E.obj (op ⦋n + 1⦌) ◁ (SSet.stdSimplex.face.{u} S.down.1).ι) ≫ comp E ⦋n + 1⦌ := by
  unfold faceLeg
  rw [Category.assoc, bd_ιF, ← MonoidalCategory.whiskerLeft_comp_assoc]
  rfl

lemma faceLeg_nat : (p.app (op ⦋n + 1⦌) ▷ _) ≫ faceLeg Y S = faceLeg E S ≫ Fp p n := by
  unfold faceLeg
  rw [Category.assoc, bd_Fp, ← MonoidalCategory.whisker_exchange_assoc]

variable {S} {k : ℕ} (hk : S.down.1.card = k + 1)

/-- The face as a standard simplex. -/
noncomputable def faceIso : Δ[k] ≅ (SSet.stdSimplex.face.{u} S.down.1 : SSet.{u}) :=
  SSet.stdSimplex.isoOfRepresentableBy
    (SSet.stdSimplex.faceRepresentableBy S.down.1 k (monoEquivOfFin _ (by simpa using hk)))

/-- The face inclusion `δ_S : [k] ⟶ [N]`. -/
noncomputable def faceδ : ⦋k⦌ ⟶ ⦋n + 1⦌ :=
  SSet.stdSimplex.preimage ((faceIso hk).hom ≫ (SSet.stdSimplex.face.{u} S.down.1).ι)

lemma map_faceδ : SSet.stdSimplex.{u}.map (faceδ hk) =
    (faceIso hk).hom ≫ (SSet.stdSimplex.face.{u} S.down.1).ι :=
  SSet.stdSimplex.map_preimage _

include hk in
lemma k_le : k ≤ n := by
  have h1 : S.down.1.card < (Finset.univ : Finset (Fin (n + 2))).card :=
    Finset.card_lt_card S.down.2
  rw [Finset.card_univ, Fintype.card_fin, hk] at h1
  omega

variable (E) in
/-- **The factorization of a face leg.** -/
lemma faceLeg_eq : faceLeg E S = (E.obj (op ⦋n + 1⦌) ◁ (faceIso hk).inv) ≫
    (E.map (faceδ hk).op ▷ Δ[k]) ≫ chart E n k (k_le hk) := by
  rw [← cancel_mono (ιF E n), faceLeg_ιF, Category.assoc, Category.assoc, chart_ιF]
  have hw := comp_cowedge E (faceδ hk)
  change (E.map (faceδ hk).op ▷ Δ[k]) ≫ comp E ⦋k⦌ =
    (E.obj (op ⦋n + 1⦌) ◁ SSet.stdSimplex.map (faceδ hk)) ≫ comp E ⦋n + 1⦌ at hw
  rw [hw, map_faceδ, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc]

include hk in
/-- **The square of a nonempty face leg is homotopy cartesian.** -/
lemma faceLeg_hc (hp : ∀ q, IsSharp (p.app q))
    (hsq : ∀ ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q'), OuterHC p θ) (hch : ChartHC p n) :
    IsHomotopyCartesian sSetFact (faceLeg Y S) (Fp p n) (p.app (op ⦋n + 1⦌) ▷ _)
      (faceLeg E S) (faceLeg_nat p S) := by
  -- the three squares
  have h1 : IsHomotopyCartesian sSetFact (Y.obj (op ⦋n + 1⦌) ◁ (faceIso hk).inv)
      (p.app (op ⦋n + 1⦌) ▷ Δ[k]) (p.app (op ⦋n + 1⦌) ▷ _) (E.obj (op ⦋n + 1⦌) ◁ (faceIso hk).inv)
      (whisker_exchange _ _).symm :=
    isHomotopyCartesian_of_isPullback_of_isSharp (isPullback_whiskerLeft_sq _ _)
      (IsSharp.whiskerRight (hp _) _)
  have h2 := PointedSimplicialSetModel.sSet_isHomotopyCartesian_whiskerRight _ _ _ _ _ (hsq (faceδ hk).op) Δ[k]
  have h3 := hch k (k_le hk)
  have h23 := PointedSimplicialSetModel.sSet_isHomotopyCartesian_paste _ _ _ _ _ _ _ _ _ h2 h3
  have h123 := PointedSimplicialSetModel.sSet_isHomotopyCartesian_paste _ _ _ _ _ _ _ _ _ h1 h23
  exact HammockTwoSidedGrothendieck.Seq.hc_congr (faceLeg_eq Y hk).symm (faceLeg_eq E hk).symm h123

end Leg

lemma faceLeg_hc_empty {n : ℕ} (S : PL.{u} (FP (n + 1))) (hS : S.down.1 = ∅)
    (hFp : IsSharp (Fp p n)) :
    IsHomotopyCartesian sSetFact (faceLeg Y S) (Fp p n) (p.app (op ⦋n + 1⦌) ▷ _)
      (faceLeg E S) (faceLeg_nat p S) := by
  refine hc_of_isEmpty _ hFp fun r => ⟨fun z => ?_⟩
  obtain ⟨-, ⟨x, hx⟩⟩ := z
  change x ∈ (SSet.stdSimplex.face.{u} S.down.1).obj r at hx
  rw [hS, SSet.stdSimplex.face_empty] at hx
  exact hx

/-- **The boundary attaching square is homotopy cartesian.** -/
theorem bd_hc {n : ℕ} (hp : ∀ q, IsSharp (p.app q))
    (hsq : ∀ ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q'), OuterHC p θ) (hFp : IsSharp (Fp p n))
    (hch : ChartHC p n) :
    IsHomotopyCartesian sSetFact (bd Y n) (Fp p n) (p.app (op ⦋n + 1⦌) ▷ (∂Δ[n + 1] : SSet.{u}))
      (bd E n) (bd_Fp p n).symm := by
  refine baseCmp (fdeg (n + 1)) (fdeg_lt (n + 1)) (faceTMap (n + 1) p)
    (mono_latchMap_faceT (n + 1) E) (mono_latchMap_faceT (n + 1) Y) (faceTIsColimit (n + 1) E)
    (faceTIsColimit (n + 1) Y) _ (faceTCocone_nat (n + 1) p) (Fp p n) hFp
    ((faceTCocone (n + 1) E).ι ≫ (Functor.const _).map (bd E n))
    ((faceTCocone (n + 1) Y).ι ≫ (Functor.const _).map (bd Y n))
    (fun S => faceLeg_nat p S) (fun S => ?_) _ _ (fun _ => rfl) (fun _ => rfl) _
  by_cases hS : S.down.1 = ∅
  · exact faceLeg_hc_empty p S hS hFp
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2
      (Finset.nonempty_iff_ne_empty.2 hS))
    exact faceLeg_hc p hk hp hsq hch

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement
