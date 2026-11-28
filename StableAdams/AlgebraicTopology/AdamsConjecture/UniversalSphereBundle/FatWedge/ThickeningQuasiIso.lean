module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.Union
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.ThickeningRetraction
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The collapse fibre is quasi-isomorphic to the union of the singular complexes of the thickenings

* `subIncl`, `setIncl`: subspace inclusions; `singSub_toRange_comp`: under the identifications
  `Sing U ≅ singSub U`, the inclusion `singSub U ≤ singSub V` is `Sing` of `U ⊆ V`;
* **`subQI_singSub_of_homotopy`**: if `U ⊆ V` and `r : V → U` is a homotopy inverse of the inclusion, then
  `singSub U ≤ singSub V` is a quasi-isomorphism of chains (any coefficients);
* `singSub_biInf`: finite intersections of the `singSub`'s are the `singSub` of the intersection;
* for a block `A` of the actual rigid bundle: **`subQI_pieceT_thick`** (each `F_T ≤ thick T`, via the outward
  homotopy `fibOut T`) and **`subQI_fibreW_thick`**: the strict collapse fibre
  `W = ⋃_{t ∈ PosIdx} Sing F_t` includes quasi-isomorphically into `⋃_{t ∈ PosIdx} Sing {x_t ≠ 0}` (Mayer–Vietoris
  induction `subQI_biSup`).
-/

open CategoryTheory Limits Topology StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

universe v u

section Generic

variable {X : Type} [TopologicalSpace X]

/-- The inclusion of a subspace. -/
def subIncl (U : Set X) : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of nested subspaces. -/
def setIncl {U V : Set X} (h : U ⊆ V) : C(U, V) := ⟨Set.inclusion h, continuous_inclusion h⟩

instance mono_singSubIncl (U : Set X) : Mono (TopCat.toSSet.map (TopCat.ofHom (subIncl U))) := by
  have : Mono (TopCat.ofHom (subIncl U)) := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  infer_instance

/-- The identification `Sing U ≅ singSub U` (an isomorphism onto the range). -/
def singSubIso (U : Set X) : Untwist.singF U ⟶ (singSub U).toSSet :=
  SSet.Subcomplex.toRange (TopCat.toSSet.map (TopCat.ofHom (subIncl U)))

instance isIso_singSubIso (U : Set X) : IsIso (singSubIso U) :=
  @SSet.Subcomplex.instIsIsoToRangeOfMono _ _ _ (mono_singSubIncl U)

theorem singSubIso_ι (U : Set X) :
    singSubIso U ≫ (singSub U).ι = TopCat.toSSet.map (TopCat.ofHom (subIncl U)) :=
  SSet.Subcomplex.toRange_ι _

/-- Under `Sing U ≅ singSub U`, the inclusion of `singSub`'s is `Sing` of the inclusion. -/
theorem singSub_toRange_comp {U V : Set X} (h : U ⊆ V) :
    TopCat.toSSet.map (TopCat.ofHom (setIncl h)) ≫ singSubIso V =
      singSubIso U ≫ SSet.Subcomplex.homOfLE (singSub_mono h) := by
  refine (cancel_mono (singSub V).ι).1 ?_
  rw [Category.assoc, Category.assoc, singSubIso_ι, SSet.Subcomplex.homOfLE_ι, singSubIso_ι,
    ← CategoryTheory.Functor.map_comp]
  rfl

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

/-- **A homotopy equivalence of subspaces gives a quasi-isomorphism of their singular subcomplexes.** -/
theorem subQI_singSub_of_homotopy {U V : Set X} (h : U ⊆ V) (r : C(V, U))
    (H₁ : ((setIncl h).comp r).Homotopic (ContinuousMap.id V))
    (H₂ : (r.comp (setIncl h)).Homotopic (ContinuousMap.id U)) :
    SubQI R (singSub U) (singSub V) (singSub_mono h) := by
  let k := TopCat.toSSet.map (TopCat.ofHom (setIncl h))
  let k' := TopCat.toSSet.map (TopCat.ofHom r)
  have hk : QuasiIso (SSet.chainComplexMap k R) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso (SSet.homologyMap k R n)
    refine ⟨SSet.homologyMap k' R n, ?_, ?_⟩
    · rw [← SSet.homologyMap_comp, ← SSet.homologyMap_id]
      have e : k ≫ k' = TopCat.toSSet.map (TopCat.ofHom (r.comp (setIncl h))) := by
        rw [← CategoryTheory.Functor.map_comp]
        rfl
      rw [e, ← CategoryTheory.Functor.map_id]
      exact SSet.Homotopy.congr_homologyMap
        (TopCat.Homotopy.toSSet (f := TopCat.ofHom (r.comp (setIncl h))) (g := 𝟙 (TopCat.of U)) H₂.some) R n
    · rw [← SSet.homologyMap_comp, ← SSet.homologyMap_id]
      have e : k' ≫ k = TopCat.toSSet.map (TopCat.ofHom ((setIncl h).comp r)) := by
        rw [← CategoryTheory.Functor.map_comp]
        rfl
      rw [e, ← CategoryTheory.Functor.map_id]
      exact SSet.Homotopy.congr_homologyMap
        (TopCat.Homotopy.toSSet (f := TopCat.ofHom ((setIncl h).comp r)) (g := 𝟙 (TopCat.of V)) H₁.some) R n
  have hsq : SSet.Subcomplex.homOfLE (singSub_mono h) = inv (singSubIso U) ≫ k ≫ singSubIso V := by
    rw [singSub_toRange_comp h, IsIso.inv_hom_id_assoc]
  unfold SubQI
  rw [hsq]
  let F := (SSet.chainComplexFunctor C).obj R
  change QuasiIso (F.map (inv (singSubIso U) ≫ k ≫ singSubIso V))
  rw [F.map_comp, F.map_comp]
  have : QuasiIso (F.map k) := hk
  infer_instance

/-- Finite intersections of the singular subcomplexes. -/
theorem singSub_biInf {ι : Type*} (T : Finset ι) (U : ι → Set X) :
    (⨅ i ∈ T, singSub (U i)) = singSub (⋂ i ∈ T, U i) :=
  le_antisymm
    (le_of_mem fun k σ hσ => by
      simp only [Subfunctor.iInf_obj, Set.mem_iInter] at hσ
      exact (mem_singSub_iff _ σ).2 fun s => Set.mem_iInter₂.2 fun i hi => (mem_singSub_iff _ σ).1 (hσ i hi) s)
    (le_iInf₂ fun i hi => singSub_mono (Set.biInter_subset_of_mem hi))

end Generic

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)
variable {n : ℕ} (I : Fin n → ℕ) (A T : Finset (Fin n))

/-- The time-one retraction `thick T → F_T` of the outward homotopy. -/
def thickRetr : C(thick I A T, PieceT I A T) where
  toFun x := ⟨fibOut I A T ((1 : unitInterval), x.1), fibOut_one_mem I A T x.1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_iff_continuousAt.2 fun x => ?_
    exact (continuousAt_fibOut I A T (s := 1) x.2).comp
      (f := fun y : thick I A T => ((1 : unitInterval), y.1))
      (continuous_const.prodMk continuous_subtype_val).continuousAt

/-- **Each piece `F_T ≤ thick T` gives a quasi-isomorphism of singular subcomplexes.** -/
theorem subQI_pieceT_thick :
    SubQI R (singSub (PieceT I A T)) (singSub (thick I A T)) (singSub_mono (pieceT_subset_thick I A T)) := by
  refine subQI_singSub_of_homotopy R (pieceT_subset_thick I A T) (thickRetr I A T) ?_ ?_
  · refine ⟨ContinuousMap.Homotopy.symm
      { toContinuousMap := thickOut I A T
        map_zero_left := fun x => Subtype.ext (fibOut_zero I A T x.1)
        map_one_left := fun x => rfl }⟩
  · have e : (thickRetr I A T).comp (setIncl (pieceT_subset_thick I A T)) = ContinuousMap.id _ := by
      ext x : 1
      exact Subtype.ext (fibOut_of_mem I A T x.2 1)
    rw [e]

theorem iInter_fatPiece_eq (P : Finset (PosIdx I A)) :
    (⋂ t ∈ P, fatPiece I A t.1) = PieceT I A (P.image Subtype.val) := by
  ext x
  constructor
  · intro h u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    exact Set.mem_iInter₂.1 h t ht
  · intro h
    exact Set.mem_iInter₂.2 fun t ht => h t.1 (Finset.mem_image_of_mem _ ht)

theorem iInter_thick_eq (P : Finset (PosIdx I A)) :
    (⋂ t ∈ P, thick I A {t.1}) = thick I A (P.image Subtype.val) := by
  ext x
  constructor
  · intro h u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    exact (Set.mem_iInter₂.1 h t ht) t.1 (Finset.mem_singleton_self _)
  · intro h
    refine Set.mem_iInter₂.2 fun t ht u hu => ?_
    rw [Finset.mem_singleton.1 hu]
    exact h t.1 (Finset.mem_image_of_mem _ ht)

/-- The intersections of the cover: `⋂_{t ∈ P} Sing F_t → ⋂_{t ∈ P} Sing {x_t ≠ 0}` is a quasi-isomorphism. -/
theorem subQI_inter (P : Finset (PosIdx I A)) (hle : ∀ t : PosIdx I A, singSub (fatPiece I A t.1) ≤ singSub (thick I A {t.1})) :
    SubQI R (⨅ t ∈ P, singSub (fatPiece I A t.1)) (⨅ t ∈ P, singSub (thick I A {t.1})) (iInf₂_mono fun t _ => hle t) := by
  have h1 : singSub (PieceT I A (P.image Subtype.val)) = ⨅ t ∈ P, singSub (fatPiece I A t.1) := by
    rw [singSub_biInf P (fun t : PosIdx I A => fatPiece I A t.1), iInter_fatPiece_eq]
  have h2 : singSub (thick I A (P.image Subtype.val)) = ⨅ t ∈ P, singSub (thick I A {t.1}) := by
    rw [singSub_biInf P (fun t : PosIdx I A => thick I A {t.1}), iInter_thick_eq]
  exact subQI_congr R (singSub_mono (pieceT_subset_thick I A (P.image Subtype.val))) _ h1 h2
    (subQI_pieceT_thick R I A (P.image Subtype.val))

/-- **The collapse fibre includes quasi-isomorphically into the union of the singular thickenings.** -/
theorem subQI_fibreW_thick [Nonempty (PosIdx I A)] :
    SubQI R (fibreW I A) (⨆ t : PosIdx I A, singSub (thick I A {t.1}))
      ((fibreW_eq_iSup I A).le.trans (iSup_mono fun t =>
        singSub_mono ((fatPiece_eq_pieceT I A t.1).le.trans (pieceT_subset_thick I A {t.1})))) := by
  have hle : ∀ t : PosIdx I A, singSub (fatPiece I A t.1) ≤ singSub (thick I A {t.1}) := fun t =>
    singSub_mono ((fatPiece_eq_pieceT I A t.1).le.trans (pieceT_subset_thick I A {t.1}))
  have key := subQI_biSup R (Finset.univ : Finset (PosIdx I A)) (fun t => singSub (fatPiece I A t.1))
    (fun t => singSub (thick I A {t.1})) hle (fun P _ _ => subQI_inter R I A P hle)
  refine subQI_congr R _ _ ?_ ?_ key
  · rw [fibreW_eq_iSup]
    exact iSup_congr fun t => by rw [iSup_pos (Finset.mem_univ t)]
  · exact iSup_congr fun t => by rw [iSup_pos (Finset.mem_univ t)]

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
