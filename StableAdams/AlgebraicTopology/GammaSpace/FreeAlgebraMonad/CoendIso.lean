module

public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.CoendBijection
public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The natural isomorphism `D R ≅ R T`, compatible with units and multiplications

The degreewise bijections `phiEquiv` are natural in
the simplicial degree (`phiSet_smap`), in `Π` (`phiSet_pmap`) and in `Z` (`phiSet_fmap`), and
assemble into `DRiso : R ⋙ D ≅ T ⋙ R` (functors `sSet_* ⥤ reduced Π-diagrams`). It is
compatible with the units (`DRiso_unit : η^D_R ≫ λ = R η^T`) and the multiplications
(`DRiso_mul : μ^D_R ≫ λ = D λ ≫ λ_T ≫ R μ^T`).

Universe-general version of
`StableAdams/AlgebraicTopology/GammaSpace/FreeAlgebraMonad/UniverseZero/CoendIso.lean`: the label universe is `u`.
-/

open CategoryTheory Opposite Simplicial Equiv

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.PermList StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.BarrattEccles StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend StableAdams.GammaSpaceHomotopyTheory.FinPt
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma

variable {Z Z' : PtSSet.{u}}

lemma phiSet_smap {n : PiCat} {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (y : DSet (Rfun Z) n k) :
    phiSet (DSet.smap θ y) =
      fun j => tmap θ (Z.map θ).toFun (Z.map θ).map_point (phiSet y j) := by
  induction y using DSet.ind with
  | h m d z =>
    funext j
    exact mk_congr_lab (funext fun p => zE_comp z _ (Z.map θ).map_point _)

lemma phiSet_fmap (φ : Z ⟶ Z') {n : PiCat} {k : SimplexCategoryᵒᵖ} (y : DSet (Rfun Z) n k) :
    phiSet (DSet.fmap (RfunMap φ) y) = fun j => tmapZ (φ.app k) (phiSet y j) := by
  induction y using DSet.ind with
  | h m d z =>
    funext j
    exact mk_congr_lab (funext fun p => zE_comp z _ (φ.app k).map_point _)

lemma blk_of_ne {X Y : FinPt} (β : X ⟶ Y) (y : ∀ j : Fin Y.n, Perm (Fin (r β j))) {e : Y.Elt}
    (h : e ≠ 0) : blk β y e = opList β (e.pred h) (y (e.pred h)) := by
  unfold blk; rw [dite_eq_right h]

lemma phiSet_pmap_mk {n n' m : PiCat} (vv : n.obj ⟶ n'.obj) (hv : IsPi vv)
    {k : SimplexCategoryᵒᵖ} (d : DHom k.unop.len m.obj n.obj) (z : Fin m.obj.n → Z.obj k)
    (j' : Fin n'.obj.n) :
    mk (fibRep (d.comp (piLift _ vv)) z j') =
      powFun (Z := Tobj Z) vv (fun j => mk (fibRep d z j)) j' := by
  have hop : ∀ t, opList (d.comp (piLift _ vv)).α j' ((d.comp (piLift _ vv)).ops j' t) =
      (fibL vv j').flatMap (blk d.α fun j => d.ops j t) := fun t => by
    rw [opList_comp]
    congr 1
    exact opList_one vv j'
  by_cases h : ∃ j : Fin n.obj.n, vv.toFun j.succ = j'.succ
  · obtain ⟨j, hj⟩ := h
    refine Eq.trans ?_ (powFun_of (Z := Tobj Z) hv (fun j => mk (fibRep d z j)) hj).symm
    refine mk_eq_of_emb (zE z) (fibIdx (d.comp (piLift _ vv)) z j') (fibIdx d z j)
      (fibIdx_injective _ _ _) (fibIdx_injective _ _ _) rfl rfl fun t => ?_
    rw [Ml_fibRep, Ml_fibRep, hop, fibL_of hv hj, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, blk_succ]
  · refine Eq.trans ?_ (powFun_none (Z := Tobj Z) vv (fun j => mk (fibRep d z j)) h).symm
    refine mk_eq_pt_of_Ml_nil _ fun t => ?_
    have e := Ml_fibRep (d.comp (piLift _ vv)) z j' t
    rw [hop, fibL_none h] at e
    exact List.map_eq_nil_iff.1 e

lemma phiSet_pmap {n n' : PiCat} (v : n ⟶ n') {k : SimplexCategoryᵒᵖ} (y : DSet (Rfun Z) n k) :
    phiSet (DSet.pmap v y) = powFun (Z := Tobj Z) v.hom (phiSet y) := by
  induction y using DSet.ind with
  | h m d z =>
    funext j'
    exact phiSet_pmap_mk v.hom v.property d z j'

/-! ### The isomorphism -/

variable (Z)

/-- `(D R Z)(𝐧) ≅ (R T Z)(𝐧) = (T Z)ⁿ` as pointed simplicial sets. -/
def DRptIso (n : PiCat) : (Dobj (Rfun Z)).obj n ≅ (Rfun (Tobj Z)).obj n :=
  NatIso.ofComponents (fun k => Pointed.Iso.mk (phiEquiv (Z := Z) (k := k) n) (phiSet_pt n))
    fun θ => Pointed.Hom.ext (funext fun y => phiSet_smap θ y)

/-- `D R Z ≅ R T Z` as `Π`-diagrams. -/
def DRdiagIso : Dobj (Rfun Z) ≅ Rfun (Tobj Z) :=
  NatIso.ofComponents (DRptIso Z) fun v => NatTrans.ext <| funext fun _ =>
    Pointed.Hom.ext (funext fun y => phiSet_pmap v y)

/-- `D R Z ≅ R T Z` as reduced `Π`-diagrams. -/
def DRisoApp : Dfun.obj (R.obj Z) ≅ R.obj (Tfun.obj Z) :=
  ObjectProperty.isoMk _ (DRdiagIso Z)

/-- **The natural isomorphism `D R ≅ R T`.** -/
def DRiso : R ⋙ Dfun ≅ Tfun ⋙ R :=
  NatIso.ofComponents DRisoApp fun φ => ObjectProperty.hom_ext _ <| NatTrans.ext <|
    funext fun _ => NatTrans.ext <| funext fun _ => Pointed.Hom.ext <| funext fun y =>
      phiSet_fmap φ y

/-- The isomorphism on representatives: `[d, z] ↦ ([d_j; z|_{α⁻¹(j)}])_j`. -/
lemma DRiso_hom_mk {n m : PiCat} {k : SimplexCategoryᵒᵖ} (d : DHom k.unop.len m.obj n.obj)
    (z : Fin m.obj.n → Z.obj k) :
    ((((DRiso.hom.app Z).hom.app n).app k).toFun (DSet.mk (X := Rfun Z) d z)) =
      fun j => mk (fibRep d z j) := rfl

variable {Z}

/-! ### Compatibility with the units -/

lemma mk_fibRep_id {n : FinPt} {k : SimplexCategoryᵒᵖ} (z : Fin n.n → Z.obj k) (j : Fin n.n) :
    mk (fibRep (DHom.id k.unop.len n) z j) = etaSet (z j) := by
  refine mk_eq_of_emb (Y := n.Elt) (zE z) (fibIdx (DHom.id k.unop.len n) z j) (fun _ => j.succ)
    (fibIdx_injective _ _ _) (fun a b _ => Subsingleton.elim (α := Fin 1) a b) rfl
    (funext fun _ => (zE_succ z j).symm) fun t => ?_
  rw [Ml_fibRep, opList_id, Ml_etaRep_map, List.filter_cons, List.filter_nil, zE_succ]

/-- **`D R ≅ R T` is compatible with the units**: `η^D_{RZ} ≫ λ_Z = R(η^T_Z)`. -/
theorem DRiso_unit (Z : PtSSet.{u}) :
    Dmonad.η.app (R.obj Z) ≫ DRiso.hom.app Z = R.map (Tmonad.η.app Z) :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun n => NatTrans.ext <| funext fun k =>
    Pointed.Hom.ext <| funext fun z => funext fun j => mk_fibRep_id (k := k) z j

/-! ### Compatibility with the multiplications -/

section Mul

variable {k : SimplexCategoryᵒᵖ} {n m l : PiCat} (d : DHom k.unop.len m.obj n.obj)
  (e : DHom k.unop.len l.obj m.obj) (z : Fin l.obj.n → Z.obj k) (j : Fin n.obj.n)

/-- The labels `[e_i; z|_{β⁻¹(i)}]` of the outer representative. -/
abbrev wLab : Fin m.obj.n → (TPt (Z.obj k) k).X := fun i => mk (fibRep e z i)

/-- The fiber index of an outer input. -/
def prI (p : Fin (fibRep d (wLab e z) j).1) : Fin m.obj.n :=
  (fibIdx d (wLab e z) j p).pred (refE_ne_zero _ _ _)

lemma fibIdx_eq_succ (p : Fin (fibRep d (wLab e z) j).1) :
    fibIdx d (wLab e z) j p = (prI d e z j p).succ := (Fin.succ_pred _ _).symm

/-- The inner representatives. -/
abbrev bIn : Fin (fibRep d (wLab e z) j).1 → Rep (Z.obj k) k :=
  fun p => fibRep e z (prI d e z j p)

lemma labels_eq : (fibRep d (wLab e z) j).2.2 = fun p => mk (bIn d e z j p) := by
  funext p
  change zE (wLab e z) (fibIdx d (wLab e z) j p) = _
  rw [fibIdx_eq_succ, zE_succ]

/-- The positions of the inputs of the substitution. -/
def Gpos (q : Σ p, Fin (bIn d e z j p).1) : l.obj.Elt := fibIdx e z (prI d e z j q.1) q.2

lemma Gpos_injective : Function.Injective (Gpos d e z j) := by
  rintro ⟨p, i⟩ ⟨p', i'⟩ h
  have h1 := α_refE e.α (prI d e z j p) i
  have h2 := α_refE e.α (prI d e z j p') i'
  unfold Gpos at h
  change refE e.α _ i = refE e.α _ i' at h
  rw [h] at h1
  have hp : prI d e z j p = prI d e z j p' := Fin.succ_injective _ (h1.symm.trans h2)
  have hp' : p = p' := by
    apply fibIdx_injective d (wLab e z) j
    rw [fibIdx_eq_succ, fibIdx_eq_succ, hp]
  subst hp'
  rw [fibIdx_injective _ _ _ h]

lemma mu_fibRep :
    mk (compRep (fibRep d (wLab e z) j).2.1 (bIn d e z j)) = mk (fibRep (e.comp d) z j) := by
  refine mk_eq_of_emb (zE z) (Gpos d e z j ∘ cIdx _ _) (fibIdx (e.comp d) z j)
    ((Gpos_injective d e z j).comp (cIdx_injective _ _)) (fibIdx_injective _ _ _) rfl rfl
    fun t => ?_
  rw [← List.map_map, Ml_compRep, Ml_fibRep, List.map_flatMap]
  change _ = ((opList (e.comp d).α j ((e.comp d).ops j t)).filter _)
  rw [opList_comp, opList_eq_map, List.flatMap_map, List.filter_flatMap]
  refine List.flatMap_congr fun p _ => ?_
  rw [List.map_map]
  change ((Ml (bIn d e z j p) t).map (fibIdx e z (prI d e z j p))) = _
  rw [Ml_fibRep]
  change _ = (blk e.α (fun i => e.ops i t) (fibIdx d (wLab e z) j p)).filter _
  rw [blk_of_ne (e := fibIdx d (wLab e z) j p) _ _ (refE_ne_zero _ _ _)]
  rfl

end Mul

/-- **`D R ≅ R T` is compatible with the multiplications**:
`μ^D_{RZ} ≫ λ_Z = D(λ_Z) ≫ λ_{TZ} ≫ R(μ^T_Z)`. -/
theorem DRiso_mul (Z : PtSSet.{u}) :
    Dmonad.μ.app (R.obj Z) ≫ DRiso.hom.app Z =
      Dmonad.map (DRiso.hom.app Z) ≫ DRiso.hom.app (Tfun.obj Z) ≫ R.map (Tmonad.μ.app Z) :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun n => NatTrans.ext <| funext fun k =>
    Pointed.Hom.ext <| funext <| DSet.ind fun m d y => by
      induction y using DSet.ind with
      | h l e z =>
        funext j
        change mk (fibRep (e.comp d) z j) = muSet (mk (fibRep d (wLab e z) j))
        change mk (fibRep (e.comp d) z j) = muSet (mk ⟨(fibRep d (wLab e z) j).1,
          (fibRep d (wLab e z) j).2.1, (fibRep d (wLab e z) j).2.2⟩)
        rw [labels_eq d e z j]
        exact ((muSet_mk_mk _ _).trans (mu_fibRep d e z j)).symm

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE

end
