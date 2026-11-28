module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.TopologicalPermutative
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComplexPoints.Realization
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.Topological.PermutativeCategory
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Topology.Separation.CompletelyRegular
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Block presentations and realized categories of the sphere systems

For the original systems `(Xⁿ, G_n) = (Sⁿ, N_n), (Eⁿ, N_n), (Dⁿ, GL_n)` over `B = Spec ℂ`
(`sphereSN`, `sphereEN`, `sphereDGL`), the analytic point simplicial spaces are presented by the
delivered degreewise cone smashes: rank zero by the empty family (the stipulated point `X⁰ = B`, not
an empty ordinary smash), positive `Sⁿ`, `Eⁿ` by the flat `Fin n` families of `ℂ^× ⟶ *` and
`ℂ^× ↪ ℂ` (`SPowConeIso`, `EConeIso`), and positive `Dⁿ` by the singleton family of `ℂⁿ ∖ 0 ↪ ℂⁿ`
(`DConeIso` and `coneSingleIso`); these are the block presentations `snBlock`, `enBlock`,
`dglBlock`. The realized graded topological permutative categories of `(Eⁿ, N_n)` and `(Dⁿ, GL_n)`,
`realizedEN`, `realizedDGL : StableAdams.SectionedFibrationClassification.GradedTPC`, have object
space `∐ |Xⁿ(ℂ)^{an}|` and arrow space `∐ |Xⁿ(ℂ)^{an}| ×_k G_n(ℂ)^{an}`; all structure maps are the
realizations of the actual analytic coordinate maps.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

/-! ### Generic pieces -/

/-- Two nonempty subsingleton spaces are homeomorphic. -/
def homeoOfSubsingleton {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Subsingleton X]
    [Subsingleton Y] (x : X) (y : Y) : X ≃ₜ Y where
  toFun _ := y
  invFun _ := x
  left_inv a := Subsingleton.elim _ _
  right_inv b := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

instance (s : SimplexCategoryᵒᵖ) : Subsingleton ((anSO ((Functor.const SimplexCategoryᵒᵖ).obj
    (𝟙_ (Over SpecC)))).obj s) :=
  inferInstanceAs (Subsingleton (Pt (𝟙 SpecC)))

/-- Rank zero: the constant point is the empty-family cone smash. -/
def rankZeroIso {U A : Fin 0 → Type} [∀ j, TopologicalSpace (U j)] [∀ j, TopologicalSpace (A j)]
    (f : ∀ j, C(U j, A j)) :
    anSO ((Functor.const SimplexCategoryᵒᵖ).obj (𝟙_ (Over SpecC))) ≅ StableAdams.SimplicialSpaceRealization.coneSmash f :=
  NatIso.ofComponents (fun s =>
    haveI := StableAdams.SimplicialSpaceRealization.subsingleton_DPt_of_isEmpty (U := U) (A := A) s.unop
    TopCat.isoOfHomeo (homeoOfSubsingleton (X := Pt (𝟙 SpecC)) (Y := StableAdams.SimplicialSpaceRealization.DPt (U := U) (A := A) s.unop)
      (⟨𝟙 SpecC, Category.id_comp _⟩ : Pt (𝟙 SpecC))
      (StableAdams.SimplicialSpaceRealization.smashBase _ _ : StableAdams.SimplicialSpaceRealization.DPt (U := U) (A := A) s.unop))) fun {s s'} θ => by
    ext x
    exact @Subsingleton.elim _ (StableAdams.SimplicialSpaceRealization.subsingleton_DPt_of_isEmpty (U := U) (A := A) s'.unop) _ _

/-- A singleton cone is the one-factor cone smash. -/
def singleHomeo {U A : Type} [TopologicalSpace U] [TopologicalSpace A] [WeaklyLocallyCompactSpace U]
    [WeaklyLocallyCompactSpace A] [T2Space U] [T2Space A] (s : SimplexCategory) :
    StableAdams.SimplicialSpaceRealization.ConePt (U := U) (A := A) s ≃ₜ
      StableAdams.SimplicialSpaceRealization.KSmash (fun _ : Fin 1 => StableAdams.SimplicialSpaceRealization.ConePt (U := U) (A := A) s) fun _ => Sum.inl () :=
  (Homeomorph.sumCongr (Homeomorph.refl Unit) (Homeomorph.funUnique (Fin 1) _).symm).trans
    (smashSumHomeo fun _ : Fin 1 => A ⊕ (StableAdams.SimplicialSpaceRealization.Lab s × U)).symm

lemma singleHomeo_apply {U A : Type} [TopologicalSpace U] [TopologicalSpace A] [WeaklyLocallyCompactSpace U]
    [WeaklyLocallyCompactSpace A] [T2Space U] [T2Space A] (s : SimplexCategory)
    (c : StableAdams.SimplicialSpaceRealization.ConePt (U := U) (A := A) s) :
    singleHomeo s c = StableAdams.SimplicialSpaceRealization.smashOf fun _ => c := by
  rcases c with ⟨⟩ | y <;> rfl

lemma singleHomeo_natural {U A : Type} [TopologicalSpace U] [TopologicalSpace A] [WeaklyLocallyCompactSpace U]
    [WeaklyLocallyCompactSpace A] [T2Space U] [T2Space A] (f : C(U, A)) {s s' : SimplexCategory} (θ : s' ⟶ s)
    (c : StableAdams.SimplicialSpaceRealization.ConePt (U := U) (A := A) s) :
    singleHomeo s' (StableAdams.SimplicialSpaceRealization.coneMapFun f θ c) =
      StableAdams.SimplicialSpaceRealization.dMap (fun _ : Fin 1 => f) θ (singleHomeo s c) := by
  rw [singleHomeo_apply, singleHomeo_apply, StableAdams.SimplicialSpaceRealization.dMap_smashOf]

/-- `cone f ≅ coneSmash (fun _ : Fin 1 => f)`. -/
def coneSingleIso {U A : Type} [TopologicalSpace U] [TopologicalSpace A] [WeaklyLocallyCompactSpace U]
    [WeaklyLocallyCompactSpace A] [T2Space U] [T2Space A] (f : C(U, A)) :
    StableAdams.SimplicialSpaceRealization.cone f ≅ StableAdams.SimplicialSpaceRealization.coneSmash (fun _ : Fin 1 => f) :=
  NatIso.ofComponents (fun s => TopCat.isoOfHomeo (singleHomeo s.unop)) fun {s s'} θ => by
    ext c
    exact singleHomeo_natural f θ.unop c

/-! ### `(S, N)` -/

/-- The graded algebraic permutative category `(S, N)` over `ℂ`. -/
abbrev PSN : GradedPermCat (Over SpecC) := (sphereSN SpecC).toGradedPermCat

/-- The presentation of `anSO (Sⁿ)`. -/
def snIso : ∀ n, anSO (PSN.X n) ≅ StableAdams.SimplicialSpaceRealization.coneSmash (fun _ : Fin n => sTerm)
  | 0 => rankZeroIso _
  | m + 1 => (NatIso.ofComponents (fun s => Iso.refl _) fun _ => rfl) ≪≫ SPowConeIso m

lemma snIso_pt : ∀ n, (snIso n).hom.app (op (SimplexCategory.mk 0)) (PSN.ptAn n (op (SimplexCategory.mk 0))) =
    StableAdams.SimplicialSpaceRealization.smashBase _ _
  | 0 => by
    exact @Subsingleton.elim _ (StableAdams.SimplicialSpaceRealization.subsingleton_DPt_of_isEmpty (U := fun _ : Fin 0 => Upunct 1)
      (A := fun _ : Fin 0 => Unit) (SimplexCategory.mk 0)) _ _
  | m + 1 => by
    have : PSN.ptAn (m + 1) (op (SimplexCategory.mk 0)) = (SPowHomeo (SimplexCategory.mk 0) m).symm (Sum.inl ()) :=
      Subtype.ext ((SplitSimplicial.powPtCoord_symm_base _ _ m).symm)
    show SPowConeHomeo m _ (PSN.ptAn (m + 1) _) = _
    rw [this, SPowConeHomeo_base]

/-- The block presentation of `(S, N)`. -/
def snBlock : BlockPres PSN where
  κ n := Fin n
  U _ _ := Upunct 1
  A _ _ := Unit
  f _ _ := sTerm
  e := snIso
  e_pt := snIso_pt

/-! ### `(E, N)` -/

/-- The graded algebraic permutative category `(E, N)` over `ℂ`. -/
abbrev PEN : GradedPermCat (Over SpecC) := (sphereEN SpecC).toGradedPermCat

/-- The presentation of `anSO (Eⁿ)`. -/
def enIso : ∀ n, anSO (PEN.X n) ≅ StableAdams.SimplicialSpaceRealization.coneSmash (fun _ : Fin n => punctIncl 1)
  | 0 => rankZeroIso _
  | m + 1 => (NatIso.ofComponents (fun s => Iso.refl _) fun _ => rfl) ≪≫ EConeIso m

lemma enIso_pt : ∀ n, (enIso n).hom.app (op (SimplexCategory.mk 0)) (PEN.ptAn n (op (SimplexCategory.mk 0))) =
    StableAdams.SimplicialSpaceRealization.smashBase _ _
  | 0 => by
    exact @Subsingleton.elim _ (StableAdams.SimplicialSpaceRealization.subsingleton_DPt_of_isEmpty (U := fun _ : Fin 0 => Upunct 1)
      (A := fun _ : Fin 0 => Fin 1 → ℂ) (SimplexCategory.mk 0)) _ _
  | m + 1 => by
    have : PEN.ptAn (m + 1) (op (SimplexCategory.mk 0)) = (EPowHomeo (SimplexCategory.mk 0) m).symm (Sum.inl ()) :=
      Subtype.ext ((SplitSimplicial.powPtCoord_symm_base _ _ m).symm)
    show EConeHomeo m _ (PEN.ptAn (m + 1) _) = _
    rw [this, EConeHomeo_base]

/-- The block presentation of `(E, N)`. -/
def enBlock : BlockPres PEN where
  κ n := Fin n
  U _ _ := Upunct 1
  A _ _ := Fin 1 → ℂ
  f _ _ := punctIncl 1
  e := enIso
  e_pt := enIso_pt

/-! ### `(D, GL)` -/

/-- The graded algebraic permutative category `(D, GL)` over `ℂ`. -/
abbrev PDGL : GradedPermCat (Over SpecC) := (sphereDGL SpecC).toGradedPermCat

/-- The cone families of `Dⁿ`: empty in rank zero, the singleton `ℂⁿ ∖ 0 ↪ ℂⁿ` in positive rank. -/
abbrev dκ : ℕ → Type
  | 0 => Fin 0
  | _ + 1 => Fin 1

instance dκFintype : ∀ n, Fintype (dκ n)
  | 0 => inferInstanceAs (Fintype (Fin 0))
  | _ + 1 => inferInstanceAs (Fintype (Fin 1))

/-- The presentation of `anSO (Dⁿ)`. -/
def dglIso : ∀ n, anSO (PDGL.X n) ≅ StableAdams.SimplicialSpaceRealization.coneSmash (fun _ : dκ n => punctIncl n)
  | 0 => rankZeroIso _
  | m + 1 => (NatIso.ofComponents (fun s => Iso.refl _) fun _ => rfl) ≪≫ DConeIso (m + 1) ≪≫
      coneSingleIso (punctIncl (m + 1))

lemma dglIso_pt : ∀ n, (dglIso n).hom.app (op (SimplexCategory.mk 0)) (PDGL.ptAn n (op (SimplexCategory.mk 0))) =
    StableAdams.SimplicialSpaceRealization.smashBase _ _
  | 0 => by
    exact @Subsingleton.elim _ (StableAdams.SimplicialSpaceRealization.subsingleton_DPt_of_isEmpty (U := fun _ : Fin 0 => Upunct 0)
      (A := fun _ : Fin 0 => Fin 0 → ℂ) (SimplexCategory.mk 0)) _ _
  | m + 1 => by
    have : PDGL.ptAn (m + 1) (op (SimplexCategory.mk 0)) =
        (DPtHomeo (m + 1) (SimplexCategory.mk 0)).symm (Sum.inl ()) :=
      Subtype.ext (coneCoordHomeo_base _).symm
    show singleHomeo _ (DConeHomeo (m + 1) _ (PDGL.ptAn (m + 1) _)) = _
    rw [this, DConeHomeo_base, singleHomeo_apply]
    rfl

/-- The block presentation of `(D, GL)`. -/
def dglBlock : BlockPres PDGL where
  κ := dκ
  U n _ := Upunct n
  A n _ := Fin n → ℂ
  f n _ := punctIncl n
  e := dglIso
  e_pt := dglIso_pt

/-! ### The analytic groups -/

lemma t2Space_of_subsingleton' (X : Type) [TopologicalSpace X] [Subsingleton X] : T2Space X :=
  ⟨fun a b h => absurd (Subsingleton.elim a b) h⟩

instance : Subsingleton (Pt (𝟙 SpecC)) := inferInstance

/-- The group conditions in every rank: Hausdorff, locally compact, closed-cofibration unit. -/
structure GroupConds (P : GradedPermCat (Over SpecC)) : Prop where
  t2 : ∀ i, T2Space (P.GP i)
  lc : ∀ i, LocallyCompactSpace (P.GP i)
  hep : ∀ i, PointHEP.{0} (P.GP i) 1

lemma groupConds_zero {P : GradedPermCat (Over SpecC)} :
    T2Space (P.GP 0) ∧ LocallyCompactSpace (P.GP 0) ∧ PointHEP.{0} (P.GP 0) 1 := by
  haveI := BlockPres.subsingleton_GP_zero (P := P)
  haveI := t2Space_of_subsingleton' (P.GP 0)
  haveI : CompactSpace (P.GP 0) := ⟨by
    rcases isEmpty_or_nonempty (P.GP 0) with h | ⟨⟨x⟩⟩
    · exact Set.univ_eq_empty_iff.2 h ▸ isCompact_empty
    · rw [show (Set.univ : Set (P.GP 0)) = {x} from Set.eq_univ_of_forall (fun y => Set.mem_singleton_iff.2 (Subsingleton.elim y x)) ▸ rfl]
      exact isCompact_singleton⟩
  exact ⟨inferInstance, inferInstance, pointHEP_of_subsingleton _⟩

lemma snGroupConds : GroupConds PSN where
  t2 | 0 => groupConds_zero.1 | n + 1 => inferInstanceAs (T2Space (Pt (NStr SpecC (n + 1))))
  lc | 0 => groupConds_zero.2.1 | n + 1 => inferInstanceAs (LocallyCompactSpace (Pt (NStr SpecC (n + 1))))
  hep | 0 => groupConds_zero.2.2 | n + 1 => (sphere_analytic_group_units_cofibrant.{0}.2.1 (n + 1)).2.2.2

lemma enGroupConds : GroupConds PEN where
  t2 | 0 => groupConds_zero.1 | n + 1 => inferInstanceAs (T2Space (Pt (NStr SpecC (n + 1))))
  lc | 0 => groupConds_zero.2.1 | n + 1 => inferInstanceAs (LocallyCompactSpace (Pt (NStr SpecC (n + 1))))
  hep | 0 => groupConds_zero.2.2 | n + 1 => (sphere_analytic_group_units_cofibrant.{0}.2.1 (n + 1)).2.2.2

lemma dglGroupConds : GroupConds PDGL where
  t2 | 0 => groupConds_zero.1 | n + 1 => inferInstanceAs (T2Space (Pt (glStr SpecC (n + 1))))
  lc | 0 => groupConds_zero.2.1 | n + 1 => inferInstanceAs (LocallyCompactSpace (Pt (glStr SpecC (n + 1))))
  hep | 0 => groupConds_zero.2.2 | n + 1 => (sphere_analytic_group_units_cofibrant.{0}.1 (n + 1)).2.2.2.1

/-- The realized data of a block-presented system with the group conditions. -/
def realizedData {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) : GradedTopData :=
  haveI := hG.t2; haveI := hG.lc; B.toData hG.hep

/-! ### The realized categories -/

/-- The realized category of `(E, N)`. -/
def realizedEN : GradedTPC.{0} := (realizedData enBlock enGroupConds).toGradedTPC

/-- The realized category of `(D, GL)`. -/
def realizedDGL : GradedTPC.{0} := (realizedData dglBlock dglGroupConds).toGradedTPC

end

end StableAdams.AlgebraicPermutativeCategories
