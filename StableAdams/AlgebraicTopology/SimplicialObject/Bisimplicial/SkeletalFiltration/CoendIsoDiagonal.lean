module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The unrestricted skeletal coend is the diagonal

For a bisimplicial set `E`
there is a natural isomorphism `F_∞ E ≅ diag E` (`skelFInfIso`) sending `[x, α]` in inner
degree `r` (`x ∈ (E_j)_r`, `α : [r] → [j]`) to `E(α) x` (`comp_app`, `ι_toDiag`), with inverse
`z ↦ [z, 1_{[r]}]` (`ofDiag`); it is natural in maps of bisimplicial sets (`toDiag_naturality`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.SkelDiag

open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents

variable (E : BisSet.{u})

def comp (j : SimplexCategory) : E.obj (op j) ⊗ SSet.stdSimplex.obj j ⟶ diag.obj E where
  app r := TypeCat.ofHom fun p =>
    (E.map (SSet.stdSimplex.objEquiv p.2).op).app r p.1
  naturality r r' θ := by
    ext ⟨x, α⟩
    change (E.map ((SSet.stdSimplex.objEquiv α).op ≫ θ)).app r' ((E.obj (op j)).map θ x) =
      (E.obj r').map θ ((E.map θ).app r ((E.map (SSet.stdSimplex.objEquiv α).op).app r x))
    rw [NatTrans.naturality_apply, E.map_comp]
    rfl
lemma comp_cowedge : ∀ ⦃i j : SimplexCategory⦄ (g : i ⟶ j),
    ((skelDiagInf E).map g.op).app i ≫ comp E i = ((skelDiagInf E).obj (op j)).map g ≫ comp E j := by
  intro i j g
  ext r ⟨x, β⟩
  change (E.map (SSet.stdSimplex.objEquiv β).op).app r ((E.map g.op).app r x) =
    (E.map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map g).app r β)).op).app r x
  change _ = (E.map (g.op ≫ (SSet.stdSimplex.objEquiv β).op)).app r x
  rw [E.map_comp]; rfl
noncomputable def toDiag : skelFInf E ⟶ diag.obj E := coend.desc (comp E) (comp_cowedge E)

lemma ι_toDiag (j : SimplexCategory) : coend.ι (skelDiagInf E) j ≫ toDiag E = comp E j :=
  coend.ι_desc (F := skelDiagInf E) (comp E) (comp_cowedge E) j

noncomputable def ofDiag : diag.obj E ⟶ skelFInf E where
  app r := TypeCat.ofHom fun z =>
    (coend.ι (skelDiagInf E) r.unop).app r (z, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 r.unop))
  naturality r r' θ := by
    ext z
    change (coend.ι (skelDiagInf E) r'.unop).app r'
        ((E.obj r').map θ ((E.map θ).app r z), SSet.stdSimplex.objEquiv.{u}.symm (𝟙 r'.unop)) =
      (skelFInf E).map θ ((coend.ι (skelDiagInf E) r.unop).app r
        (z, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 r.unop)))
    rw [← NatTrans.naturality_apply (E.map θ) θ z]
    have h := coend.condition (skelDiagInf E) (i := r'.unop) (j := r.unop) θ.unop
    have h' := congrArg (fun φ => φ.app r' ((E.obj r).map θ z,
      SSet.stdSimplex.objEquiv.{u}.symm (𝟙 r'.unop))) h
    refine h'.trans ?_
    change (coend.ι (skelDiagInf E) r.unop).app r' ((E.obj r).map θ z,
      (SSet.stdSimplex.map θ.unop).app r' (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 r'.unop))) = _
    refine Eq.trans ?_ (NatTrans.naturality_apply (coend.ι (skelDiagInf E) r.unop) θ
      ((z, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 r.unop)) :
        (((skelDiagInf E).obj (op r.unop)).obj r.unop).obj r))
    change _ = (coend.ι (skelDiagInf E) r.unop).app r' ((E.obj r).map θ z,
      SSet.stdSimplex.objEquiv.{u}.symm (θ.unop ≫ 𝟙 r.unop))
    congr 2

lemma ofDiag_toDiag : ofDiag E ≫ toDiag E = 𝟙 _ := by
  ext r z
  change (toDiag E).app r ((coend.ι (skelDiagInf E) r.unop).app r
    (z, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 r.unop))) = z
  have := congrArg (fun φ => φ.app r ((z, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 r.unop)) :
        (((skelDiagInf E).obj (op r.unop)).obj r.unop).obj r)) (ι_toDiag E r.unop)
  refine this.trans ?_
  change (E.map (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 r.unop))).op).app r z = z
  rw [Equiv.apply_symm_apply]
  change (E.map (𝟙 r)).app r z = z
  rw [E.map_id]; rfl

lemma toDiag_ofDiag : toDiag E ≫ ofDiag E = 𝟙 _ := by
  apply coend.hom_ext
  intro j
  erw [← Category.assoc, ι_toDiag, Category.comp_id]
  ext r ⟨x, α⟩
  change (coend.ι (skelDiagInf E) r.unop).app r
      ((E.map (SSet.stdSimplex.objEquiv α).op).app r x,
        SSet.stdSimplex.objEquiv.{u}.symm (𝟙 r.unop)) = (coend.ι (skelDiagInf E) j).app r (x, α)
  have h := coend.condition (skelDiagInf E) (i := r.unop) (j := j) (SSet.stdSimplex.objEquiv α)
  refine (congrArg (fun φ => φ.app r (x, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 r.unop))) h).trans ?_
  change (coend.ι (skelDiagInf E) j).app r (x, (SSet.stdSimplex.map _).app r
    (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 r.unop))) = _
  congr 2
  apply SSet.stdSimplex.objEquiv.injective
  change SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
    (𝟙 r.unop ≫ SSet.stdSimplex.objEquiv α)) = _
  rw [Equiv.apply_symm_apply, Category.id_comp]

noncomputable def skelFInfMap {E' : BisSet.{u}} (g : E ⟶ E') : skelFInf E ⟶ skelFInf E' :=
  coend.map (Functor.whiskerRight (Functor.whiskerRight g (curriedTensor SSet.{u}))
    ((Functor.whiskeringLeft _ _ _).obj SSet.stdSimplex))

theorem toDiag_naturality {E' : BisSet.{u}} (g : E ⟶ E') :
    skelFInfMap E g ≫ toDiag E' = toDiag E ≫ diag.map g := by
  apply coend.hom_ext
  intro j
  erw [← Category.assoc, coend.ι_map, Category.assoc, ι_toDiag, ← Category.assoc, ι_toDiag]
  ext r ⟨x, α⟩
  change (E'.map (SSet.stdSimplex.objEquiv.{u} α).op).app r ((g.app (op j)).app r x) =
    (g.app r).app r ((E.map (SSet.stdSimplex.objEquiv.{u} α).op).app r x)
  exact (congrArg (fun φ => φ.app r x) (g.naturality (SSet.stdSimplex.objEquiv.{u} α).op)).symm

/-- **`F_∞ E ≅ diag E`.** -/
noncomputable def skelFInfIso : skelFInf E ≅ diag.obj E where
  hom := toDiag E
  inv := ofDiag E
  hom_inv_id := toDiag_ofDiag E
  inv_hom_id := ofDiag_toDiag E

lemma comp_app (j : SimplexCategory) (r : SimplexCategoryᵒᵖ) (x : (E.obj (op j)).obj r)
    (α : (SSet.stdSimplex.obj j).obj r) :
    (comp E j).app r (x, α) = (E.map (SSet.stdSimplex.objEquiv α).op).app r x := rfl

end StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.SkelDiag
