module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.Map
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Iso
import all Mathlib.Geometry.Convex.ConvexSpace.Topology
import all TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
import all TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains
public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.Coordinates
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.RationalHomology
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Linter.Style
public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transitive
public import StableAdams.Analysis.Matrix.PolarDecomposition.CGWHTopology
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mayer–Vietoris for action bars

Let `G` act continuously on `X`, and let `U, V ⊆ X` be open invariant subsets with `U ∪ V = X`.
The simplices of `B(G, X)` whose first-vertex path lies in `U` (resp. `V`, `U ∩ V`) form the image
of `B(G, U)` (resp. `B(G, V)`, `B(G, U ∩ V)`), and together these form a pushout square of
simplicial sets whose corner is the subcomplex of simplices lying in `U` or in `V`.  Column by
column this subcomplex is the subcomplex of small singular simplices of the nerve level for the
open cover pulled back from `{U, V}`; so by the small-chain theorem and the diagonal comparison it
carries the rational homology of `B(G, X)` (`isIso_homologyMap_smallι`). The Mayer–Vietoris sequence
of the pushout square then gives the vanishing criterion `isZero_homology_of_cover`.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory

/-! ### A vanishing criterion from a Mayer–Vietoris square -/

section MVLemma

variable {X₁ X₂ X₃ X₄ : SSet.{0}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

theorem isZero_homology_of_pushout (sq : IsPushout t l r b) [Mono t] (m : ℕ)
    (h₂ : IsZero (X₂.homology ratCoeff (m + 1))) (h₃ : IsZero (X₃.homology ratCoeff (m + 1)))
    (hl : Mono (SSet.homologyMap l ratCoeff m)) : IsZero (X₄.homology ratCoeff (m + 1)) := by
  have hex := SSet.mayerVietoris_exact₃ ratCoeff sq (m + 1) m rfl
  have hf : SSet.mayerVietorisFromBiprod ratCoeff r b (m + 1) = 0 := by
    apply biprod.hom_ext'
    · exact h₂.eq_of_src _ _
    · exact h₃.eq_of_src _ _
  have hmono : Mono (SSet.mayerVietorisδ ratCoeff sq (m + 1) m rfl) := hex.mono_g hf
  have hto : Mono (SSet.mayerVietorisToBiprod ratCoeff t l m) := by
    have : SSet.mayerVietorisToBiprod ratCoeff t l m ≫ (biprod.snd ≫ (-𝟙 _)) =
        SSet.homologyMap l ratCoeff m := by
      rw [← Category.assoc, SSet.mayerVietorisToBiprod_snd]
      simp
    exact mono_of_mono_fac this
  have hzero : SSet.mayerVietorisδ ratCoeff sq (m + 1) m rfl = 0 := by
    rw [← cancel_mono (SSet.mayerVietorisToBiprod ratCoeff t l m), zero_comp]
    exact SSet.mayerVietorisδ_toBiprod ratCoeff sq (m + 1) m rfl
  rw [hzero] at hmono
  exact IsZero.of_mono_zero _ (X₁.homology ratCoeff m)

end MVLemma

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G]
variable {X : Type} [TopologicalSpace X] [T2Space X] (α : ContRightAction X G)
  (hact : Continuous fun p : X × G => α.act p.1 p.2)

/-- An invariant subset. -/
def IsInvariant (W : Set X) : Prop := ∀ x g, x ∈ W → α.act x g ∈ W

/-! ### Simplices with first-vertex path in an invariant subset -/

/-- The subcomplex of simplices of `B(G, X)` whose first-vertex path lies in `W`. -/
def pathSub (W : Set X) (hW : IsInvariant α W) : α.actionCat.singNerve.Subcomplex where
  obj n := {e | ∀ t, x0 (α := α) (m := n.unop.len) e t ∈ W}
  map {n n'} θ e he t := by
    have h := x0_map (α := α) θ.unop e t
    change x0 (α := α) (m := n'.unop.len) (α.actionCat.singNerve.map θ e) t ∈ W
    rw [show α.actionCat.singNerve.map θ e = α.actionCat.singNerve.map θ.unop.op e from rfl, h]
    exact hW _ _ (he _)

theorem mem_pathSub {W : Set X} (hW : IsInvariant α W) {m : ℕ} (e : α.actionCat.singNerve _⦋m⦌) :
    e ∈ (pathSub α W hW).obj (op ⦋m⦌) ↔ ∀ t, x0 e t ∈ W := Iff.rfl

theorem pathSub_inter {U V : Set X} (hU : IsInvariant α U) (hV : IsInvariant α V) :
    pathSub α (U ∩ V) (fun x g h => ⟨hU x g h.1, hV x g h.2⟩) = pathSub α U hU ⊓ pathSub α V hV := by
  ext n e
  exact forall_and

/-! ### Restricted actions -/

section Restr

variable (W : Set X) (hW : IsInvariant α W) [SequentialSpace W]

/-- The restricted action map. -/
def restrAct (x : W) (g : G) : W := ⟨α.act x.1 g, hW _ _ x.2⟩

include hact in
theorem continuous_restrAct : Continuous fun p : W × G => restrAct α W hW p.1 p.2 :=
  (hact.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

/-- The action of `G` on an invariant subset. -/
def restrAction : ContRightAction W G where
  act := restrAct α W hW
  act_one x := Subtype.ext (α.act_one _)
  act_mul x g g' := Subtype.ext (α.act_mul _ _ _)
  cgX := (StableAdams.PolarDeformationRetraction.cgwhWitness_of_sequential_t2.{0, 0} W).compactly_generated
  cgG := α.cgG
  whX := isWeakHausdorff_of_t2 _
  whG := α.whG
  continuous_mul := α.continuous_mul
  continuous_act := (continuous_restrAct α hact W hW).comp continuous_kspace_val

/-- The inclusion `W ⋊ G ⟶ X ⋊ G`. -/
abbrev restrFunctor : ContArrowFunctor (restrAction α hact W hW).actionCat α.actionCat :=
  actHomFunctor (restrAction α hact W hW) α Subtype.val continuous_subtype_val (MonoidHom.id G)
    continuous_id (fun _ _ => rfl)

theorem x0_restr {m : ℕ} (e : (restrAction α hact W hW).actionCat.singNerve _⦋m⦌) (t : Simp m) :
    x0 ((restrFunctor α hact W hW).singNerveMap.app _ e) t = (x0 e t).1 := rfl

theorem bundleProj_restr {m : ℕ} (e : (restrAction α hact W hW).actionCat.singNerve _⦋m⦌) :
    (bundleProj α).app _ ((restrFunctor α hact W hW).singNerveMap.app _ e) =
      (bundleProj (restrAction α hact W hW)).app _ e := by
  refine bar_ext fun t => ?_
  rfl

instance mono_restr : Mono (restrFunctor α hact W hW).singNerveMap := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  induction n using Opposite.rec with | op n =>
  obtain ⟨m⟩ := n
  rw [mono_iff_injective]
  intro e e' h
  refine action_ext (ContinuousMap.ext fun t => Subtype.ext ?_) ?_
  · exact congrArg (fun z => x0 z t) h
  · rw [← bundleProj_restr, ← bundleProj_restr]
    exact congrArg _ h

theorem range_restr : SSet.Subcomplex.range (restrFunctor α hact W hW).singNerveMap = pathSub α W hW := by
  ext n e
  induction n using Opposite.rec with | op n =>
  obtain ⟨m⟩ := n
  constructor
  · rintro ⟨e', rfl⟩ t
    exact (x0 e' t).2
  · intro he
    refine ⟨mkE (α := restrAction α hact W hW) ⟨fun t => ⟨x0 e t, he t⟩,
      (x0 e).continuous.subtype_mk _⟩ ((bundleProj α).app _ e), ?_⟩
    refine action_ext (ContinuousMap.ext fun t => ?_) ?_
    · rw [x0_restr, x0_mkE]
      rfl
    · rw [bundleProj_restr, bundleProj_mkE]

end Restr

/-! ### Small simplices, column by column -/

section Small

variable {U V : Set X} (hU : IsInvariant α U) (hV : IsInvariant α V)

/-- The first vertex of a point of a nerve level. -/
def levelPt (P : SimplexCategoryᵒᵖ) (F : α.actionCat.internalNerve.obj P) : X :=
  (α.ofLevel (n := P.unop.len) F).1

theorem continuous_levelPt (P : SimplexCategoryᵒᵖ) : Continuous (levelPt α P) :=
  ContArrowCat.continuous_obj (A := α.actionCat) 0

include hU hV in
theorem levelPt_mapsTo {P P' : SimplexCategoryᵒᵖ} (θ : P ⟶ P') :
    ∀ i, Set.MapsTo (α.actionCat.internalNerve.map θ)
      (![levelPt α P ⁻¹' U, levelPt α P ⁻¹' V] i) (![levelPt α P' ⁻¹' U, levelPt α P' ⁻¹' V] i) := by
  have key : ∀ F, levelPt α P' (α.actionCat.internalNerve.map θ F) =
      α.act (levelPt α P F) (ActionLevel.H (α.ofLevel (n := P.unop.len) F).2
        (θ.unop.toOrderHom 0)) := fun F =>
    ActionLevel.fst_ofLevel_levelMap α θ.unop F
  intro i
  fin_cases i
  · intro F hF
    change levelPt α P' _ ∈ U
    rw [key]
    exact hU _ _ hF
  · intro F hF
    change levelPt α P' _ ∈ V
    rw [key]
    exact hV _ _ hF

/-- Column `P`: the small singular simplices of the nerve level for the cover `{U, V}`. -/
abbrev smallCol (P : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj (α.actionCat.internalNerve.obj P)).Subcomplex :=
  TopCat.smallSingularSubcomplex (α.actionCat.internalNerve.obj P)
    ![levelPt α P ⁻¹' U, levelPt α P ⁻¹' V]

/-- The sub-bisimplicial set of small simplices. -/
def smallBisimp : BisimpSet where
  obj P := (smallCol α (U := U) (V := V) P : SSet)
  map {P P'} θ := TopCat.smallSingularSubcomplexMap _ _ (α.actionCat.internalNerve.map θ) id
    (levelPt_mapsTo α hU hV θ)
  map_id P := by
    ext Δ x
    rfl
  map_comp {P P' P''} θ θ' := by
    ext Δ x
    rfl

/-- The inclusion of the small simplices. -/
def smallBisimpι : smallBisimp α hU hV ⟶ α.actionCat.singBisimplicial where
  app P := (smallCol α (U := U) (V := V) P).ι
  naturality {P P'} θ := TopCat.smallSingularSubcomplexMap_ι _ _ _ id (levelPt_mapsTo α hU hV θ)

theorem quasiIso_smallBisimpι_app (hUo : IsOpen U) (hVo : IsOpen V) (hcov : U ∪ V = Set.univ)
    (p : ℕ) :
    QuasiIso (SSet.chainComplexMap ((smallBisimpι α hU hV).app (op ⦋p⦌)) ratCoeff) := by
  refine TauCeti.quasiIso_chainComplexMap_smallSingularSubcomplex_ι ratCoeff _ ?_ ?_
  · intro i
    fin_cases i
    · exact hUo.preimage (continuous_levelPt α _)
    · exact hVo.preimage (continuous_levelPt α _)
  · ext F
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_preimage]
    have : levelPt α (op ⦋p⦌) F ∈ U ∪ V := hcov ▸ Set.mem_univ _
    exact this

/-- The diagonal inclusion of small simplices into `B(G, X)`. -/
abbrev smallDiag : diagSSet (smallBisimp α hU hV) ⟶ α.actionCat.singNerve :=
  diagSSetMap (smallBisimpι α hU hV)

instance mono_diag_smallBisimpι : Mono (smallDiag α hU hV) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro a b h
  exact Subtype.ext h

theorem range_std_subset {T : TopCat.{0}} {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj T).obj n)
    (S : Set T) :
    Set.range (T.toSSetObjEquiv n σ) ⊆ S ↔
      ∀ t, T.toSSetObjEquiv n σ ((simpHomeo n.unop.len).symm t) ∈ S := by
  constructor
  · intro h t
    exact h ⟨_, rfl⟩
  · rintro h _ ⟨w, rfl⟩
    have := h (simpHomeo _ w)
    rwa [Homeomorph.symm_apply_apply] at this

theorem range_diag_smallBisimpι :
    SSet.Subcomplex.range (smallDiag α hU hV) = pathSub α U hU ⊔ pathSub α V hV := by
  ext n e
  induction n using Opposite.rec with | op n =>
  obtain ⟨m⟩ := n
  show _ ↔ (∀ t, x0 e t ∈ U) ∨ (∀ t, x0 e t ∈ V)
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨i, hi⟩ := ha
    rw [range_std_subset] at hi
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · intro h
    refine ⟨⟨e, ?_⟩, rfl⟩
    rcases h with h | h
    · exact ⟨0, (range_std_subset _ _).2 h⟩
    · exact ⟨1, (range_std_subset _ _).2 h⟩

theorem isIso_homologyMap_smallι (hUo : IsOpen U) (hVo : IsOpen V) (hcov : U ∪ V = Set.univ)
    (k : ℕ) :
    IsIso (SSet.homologyMap (SSet.Subcomplex.range (smallDiag α hU hV)).ι
      ratCoeff k) := by
  have h : IsIso (SSet.homologyMap (smallDiag α hU hV) ratCoeff k) :=
    isIso_homologyMap_diagSSetMap (smallBisimpι α hU hV)
      (quasiIso_smallBisimpι_app α hU hV hUo hVo hcov) k
  have h1 := isIso_homologyMap_iso (asIso (SSet.Subcomplex.toRange
    (smallDiag α hU hV))) k
  rw [← SSet.Subcomplex.toRange_ι (smallDiag α hU hV),
    SSet.homologyMap_comp] at h
  exact IsIso.of_isIso_comp_left (SSet.homologyMap (SSet.Subcomplex.toRange
    (smallDiag α hU hV)) ratCoeff k) _

end Small

/-! ### The vanishing criterion -/

section Criterion

variable [TopologicalSpace.MetrizableSpace X] {U V : Set X} (hU : IsInvariant α U)
  (hV : IsInvariant α V)

include hU hV in
/-- `U ∩ V` is invariant. -/
theorem isInvariant_inter : IsInvariant α (U ∩ V) := fun x g h => ⟨hU x g h.1, hV x g h.2⟩

/-- The map `B(G, U ∩ V) ⟶ B(G, V)` induced by the inclusion. -/
abbrev interInclMap :
    (restrAction α hact (U ∩ V) (isInvariant_inter α hU hV)).actionCat.singNerve ⟶
      (restrAction α hact V hV).actionCat.singNerve :=
  actMap (restrAction α hact (U ∩ V) (isInvariant_inter α hU hV)) (restrAction α hact V hV)
    (fun x => ⟨x.1, x.2.2⟩) (continuous_subtype_val.subtype_mk _) (MonoidHom.id G) continuous_id
    (fun _ _ => rfl)

/-- **Mayer–Vietoris vanishing for action bars.** If `U, V` are open invariant subsets covering `X`,
`H_{m+1}(B(G, U)) = H_{m+1}(B(G, V)) = 0`, and `H_m(B(G, U ∩ V)) → H_m(B(G, V))` is injective, then
`H_{m+1}(B(G, X)) = 0`. -/
theorem isZero_homology_of_cover (hUo : IsOpen U) (hVo : IsOpen V) (hcov : U ∪ V = Set.univ)
    (m : ℕ)
    (h₂ : IsZero ((restrAction α hact U hU).actionCat.singNerve.homology ratCoeff (m + 1)))
    (h₃ : IsZero ((restrAction α hact V hV).actionCat.singNerve.homology ratCoeff (m + 1)))
    (hl : Mono (SSet.homologyMap (interInclMap α hact hU hV) ratCoeff m)) :
    IsZero (α.actionCat.singNerve.homology ratCoeff (m + 1)) := by
  let hUV := isInvariant_inter α hU hV
  let A₁ := SSet.Subcomplex.range (restrFunctor α hact (U ∩ V) hUV).singNerveMap
  let A₂ := SSet.Subcomplex.range (restrFunctor α hact U hU).singNerveMap
  let A₃ := SSet.Subcomplex.range (restrFunctor α hact V hV).singNerveMap
  let A₄ := SSet.Subcomplex.range (smallDiag α hU hV)
  have sq : SSet.Subcomplex.BicartSq A₁ A₂ A₃ A₄ :=
    { sup_eq := by
        change SSet.Subcomplex.range _ ⊔ SSet.Subcomplex.range _ = SSet.Subcomplex.range _
        rw [range_restr, range_restr, range_diag_smallBisimpι]
      inf_eq := by
        change SSet.Subcomplex.range _ ⊓ SSet.Subcomplex.range _ = SSet.Subcomplex.range _
        rw [range_restr, range_restr, range_restr, pathSub_inter] }
  have hpush := sq.isPushout
  have hiso : ∀ (W : Set X) (hW : IsInvariant α W) (k : ℕ),
      (restrAction α hact W hW).actionCat.singNerve.homology ratCoeff k ≅
        (SSet.Subcomplex.range (restrFunctor α hact W hW).singNerveMap : SSet).homology ratCoeff k :=
    fun W hW k => (SSet.homologyFunctor ratCoeff k).mapIso
      (asIso (SSet.Subcomplex.toRange (restrFunctor α hact W hW).singNerveMap))
  have hz := isZero_homology_of_pushout hpush m (h₂.of_iso (hiso U hU (m + 1)).symm)
    (h₃.of_iso (hiso V hV (m + 1)).symm) ?_
  · have h4 := isIso_homologyMap_smallι α hU hV hUo hVo hcov (m + 1)
    exact hz.of_iso (asIso (SSet.homologyMap A₄.ι ratCoeff (m + 1))).symm
  · -- the inclusion `A₁ ⊆ A₃` is `B(G, U ∩ V) → B(G, V)` up to the range isomorphisms
    have hfac : SSet.Subcomplex.toRange (restrFunctor α hact (U ∩ V) hUV).singNerveMap ≫
        SSet.Subcomplex.homOfLE sq.le₁₃ = interInclMap α hact hU hV ≫
          SSet.Subcomplex.toRange (restrFunctor α hact V hV).singNerveMap := by
      rw [← cancel_mono A₃.ι]
      rfl
    have e := congrArg (fun f => SSet.homologyMap f ratCoeff m) hfac
    simp only [SSet.homologyMap_comp] at e
    have hi1 := isIso_homologyMap_iso (asIso (SSet.Subcomplex.toRange
      (restrFunctor α hact (U ∩ V) hUV).singNerveMap)) m
    have hi3 := isIso_homologyMap_iso (asIso (SSet.Subcomplex.toRange
      (restrFunctor α hact V hV).singNerveMap)) m
    have hm : Mono (SSet.homologyMap (SSet.Subcomplex.toRange
        (restrFunctor α hact (U ∩ V) hUV).singNerveMap) ratCoeff m ≫
          SSet.homologyMap (SSet.Subcomplex.homOfLE sq.le₁₃) ratCoeff m) := by
      change Mono (SSet.homologyMap (asIso (SSet.Subcomplex.toRange
        (restrFunctor α hact (U ∩ V) hUV).singNerveMap)).hom ratCoeff m ≫ _)
      rw [show SSet.homologyMap (asIso (SSet.Subcomplex.toRange
        (restrFunctor α hact (U ∩ V) hUV).singNerveMap)).hom ratCoeff m ≫
          SSet.homologyMap (SSet.Subcomplex.homOfLE sq.le₁₃) ratCoeff m = _ from e]
      infer_instance
    rw [show SSet.homologyMap (SSet.Subcomplex.homOfLE sq.le₁₃) ratCoeff m =
        inv (SSet.homologyMap (SSet.Subcomplex.toRange
          (restrFunctor α hact (U ∩ V) hUV).singNerveMap) ratCoeff m) ≫
          (SSet.homologyMap (SSet.Subcomplex.toRange
            (restrFunctor α hact (U ∩ V) hUV).singNerveMap) ratCoeff m ≫
            SSet.homologyMap (SSet.Subcomplex.homOfLE sq.le₁₃) ratCoeff m) by simp]
    infer_instance

end Criterion

end StableAdams.ConnectiveComplexKTheory
