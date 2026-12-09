module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubeFaces
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Cubical horns are anodyne

For a coordinate `k`, splitting off the `k`-th factor identifies `(Δ[1])^ι` with
`(Δ[1])^{ι ∖ k} × Δ[1]` and the cubical horn `H_k` (all faces except `t_k = 0`) with the
pushout-product `(∂K × Δ[1]) ∪ (K × {1})` of `∂K ↪ K` and the endpoint horn `{1} = Λ^1[1] ↪ Δ[1]`.
Mathlib's anodyne pushout-product theorem therefore makes `H_k ↪ (Δ[1])^ι` anodyne, and every cubical
horn into a Kan complex has a filler. The boundary inclusion is a monomorphism, including `ι = ∅`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace CubeNerve

universe v

open SSet

variable {ι : Type v} [DecidableEq ι] (k : ι)

/-- The coordinates other than `k`. -/
abbrev Rest := {w : ι // w ≠ k}

/-- Splitting off the `k`-th coordinate. -/
def splitHom : Cube ι ⟶ Cube (Rest k) ⊗ Δ[1] where
  app U := ↾fun x => ((mkC fun w => cv x w.1, cv x k) : (Cube (Rest k) ⊗ Δ[1] : SSet.{v}).obj U)
  naturality _ _ _ := rfl

/-- Reinserting the `k`-th coordinate. -/
def splitInv : Cube (Rest k) ⊗ Δ[1] ⟶ Cube ι where
  app U := ↾fun yz => mkC fun w => if h : w = k then yz.2 else cv yz.1 ⟨w, h⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun yz => funext fun w => by
    change (if h : w = k then _ else _) = (Δ[1] : SSet.{v}).map θ (if h : w = k then _ else _)
    split_ifs <;> rfl

/-- `(Δ[1])^ι ≅ (Δ[1])^{ι ∖ k} × Δ[1]`. -/
def splitIso : Cube ι ≅ Cube (Rest k) ⊗ Δ[1] where
  hom := splitHom k
  inv := splitInv k
  hom_inv_id := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => funext fun w => by
    change (if h : w = k then cv x k else cv x w) = cv x w
    split_ifs with h
    · rw [h]
    · rfl)
  inv_hom_id := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun yz => by
    obtain ⟨y, z⟩ := yz
    refine Prod.ext (funext fun w => ?_) ?_
    · change (if h : w.1 = k then z else cv y ⟨w.1, h⟩) = cv y w
      rw [dite_eq_right w.2]
    · change (if h : k = k then z else _) = z
      rw [dite_eq_left rfl])

lemma mem_bd {ι' : Type v} {U : SimplexCategoryᵒᵖ} (x : (Cube ι').obj U) :
    x ∈ (bd ι').obj U ↔ ∃ w ε, cv x w = cst ε U := by
  change x ∈ (⨆ p : ι' × Fin 2, face p.1 p.2 : (Cube ι').Subcomplex).obj U ↔ _
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨w, ε⟩, h⟩; exact ⟨w, ε, h⟩
  · rintro ⟨w, ε, h⟩; exact ⟨⟨w, ε⟩, h⟩

lemma mem_horn11 {U : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{v}).obj U) :
    s ∈ (Λ[1, 1] : (Δ[1] : SSet.{v}).Subcomplex).obj U ↔ s = cst 1 U := by
  rw [mem_horn_iff_notMem_range (d := U.unop.len)]
  constructor
  · rintro ⟨j, hj, hjr⟩
    have hj0 : j = 0 := by
      apply Fin.ext; have h1 := Fin.val_ne_of_ne hj; have h2 : j.val < 2 := j.isLt
      change j.val ≠ 1 at h1; change j.val = 0; omega
    subst hj0
    apply stdSimplex.objEquiv.injective
    ext t : 3
    change (stdSimplex.objEquiv s).toOrderHom t = 1
    by_contra hc
    exact hjr ⟨t, (not_not.1 (mt (fin2_eq_one_iff _).1 hc))⟩
  · rintro rfl
    refine ⟨0, by decide, fun ⟨t, ht⟩ => ?_⟩
    change (1 : Fin 2) = 0 at ht
    exact absurd ht (by decide)

/-- **The cubical horn is the pushout-product** `(∂K × Δ[1]) ∪ (K × {1})` under the splitting. -/
lemma hornK_eq_preimage :
    hornK k = (Subcomplex.unionProd (bd (Rest k)) (Λ[1, 1] : (Δ[1] : SSet.{v}).Subcomplex)).preimage (splitIso k).hom := by
  ext U x
  change x ∈ (hornK k).obj U ↔ ((splitHom k).app U x) ∈ (Subcomplex.unionProd _ _).obj U
  rw [mem_hornK]
  refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff _ _ ((splitHom k).app U x)).symm
  rw [mem_horn11, mem_bd]
  change _ ↔ cv x k = cst 1 U ∨ ∃ (w : Rest k) (ε : Fin 2), cv x w.1 = cst ε U
  constructor
  · rintro (⟨w, hw⟩ | ⟨w, hwk, hw⟩)
    · by_cases h : w = k
      · subst h; exact Or.inl hw
      · exact Or.inr ⟨⟨w, h⟩, 1, hw⟩
    · exact Or.inr ⟨⟨w, hwk⟩, 0, hw⟩
  · rintro (hk | ⟨w, ε, hw⟩)
    · exact Or.inl ⟨k, hk⟩
    · rcases Fin.exists_fin_two.1 ⟨ε, rfl⟩ with rfl | rfl
      · exact Or.inr ⟨w.1, w.2, hw⟩
      · exact Or.inl ⟨w.1, hw⟩

/-- The preimage of a subcomplex under an isomorphism. -/
noncomputable def preimageIso {X Y : SSet.{v}} (e : X ≅ Y) (B : Y.Subcomplex) :
    ((B.preimage e.hom : X.Subcomplex) : SSet.{v}) ≅ (B : SSet.{v}) where
  hom := Subcomplex.lift ((B.preimage e.hom).ι ≫ e.hom) (by rintro U _ ⟨x, rfl⟩; exact x.2)
  inv := Subcomplex.lift (B.ι ≫ e.inv) (by
    rintro U _ ⟨y, rfl⟩
    change e.hom.app U (e.inv.app U y.1) ∈ B.obj U
    rw [← NatTrans.comp_app_apply, Iso.inv_hom_id, NatTrans.id_app, types_id_apply]
    exact y.2)
  hom_inv_id := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by
    change e.inv.app U (e.hom.app U x.1) = x.1
    rw [← NatTrans.comp_app_apply, Iso.hom_inv_id, NatTrans.id_app, types_id_apply]))
  inv_hom_id := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext (by
    change e.hom.app U (e.inv.app U y.1) = y.1
    rw [← NatTrans.comp_app_apply, Iso.inv_hom_id, NatTrans.id_app, types_id_apply]))

/-- **Cubical horns are anodyne.** -/
theorem hornK_anodyne : anodyneExtensions (hornK k).ι := by
  rw [hornK_eq_preimage]
  have e : Arrow.mk (((Subcomplex.unionProd (bd (Rest k)) (Λ[1, 1] : (Δ[1] : SSet.{v}).Subcomplex)).preimage
      (splitIso k).hom).ι) ≅ Arrow.mk (Subcomplex.unionProd (bd (Rest k)) (Λ[1, 1] : (Δ[1] : SSet.{v}).Subcomplex)).ι :=
    Arrow.isoMk (preimageIso (splitIso k) _) (splitIso k) rfl
  exact (anodyneExtensions.arrow_mk_iso_iff e).2
    (anodyneExtensions_unionProd_ι _ _ (anodyneExtensions.horn_ι (n := 1) 1))

open modelCategoryQuillen in
/-- **Every cubical horn into a Kan complex has a filler.** -/
theorem hornK_fill {K : SSet.{v}} [KanComplex K] (g : (hornK k : SSet.{v}) ⟶ K) :
    ∃ L : Cube ι ⟶ K, (hornK k).ι ≫ L = g := by
  have : HasLiftingProperty (hornK k).ι (terminal.from K) :=
    hornK_anodyne k _ (HomotopicalAlgebra.mem_fibrations _)
  let sq : CommSq g (hornK k).ι (terminal.from K) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- **The boundary inclusion is a monomorphism** (including the empty cube boundary). -/
instance (ι' : Type v) : Mono (bd ι').ι := inferInstance

end CubeNerve

end StableAdams.SectionedFibrationClassification
