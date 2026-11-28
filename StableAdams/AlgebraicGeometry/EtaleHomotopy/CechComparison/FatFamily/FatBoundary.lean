module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.FatSimplex
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.ThinMap
public import StableAdams.AlgebraicTopology.SimplicialSet.MappingCylinder
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fat families on a discrete bisimplicial set and the fat boundary

For a simplicial set `A`, `disc A` is the bisimplicial set with discrete columns `A_i`; its diagonal
is `A`. For `A = ∂Δ[k]`, fat families on `disc A` with parameter `L` correspond to maps
`‖∂Δ[k]‖ ⊗ L ⟶ E` (`famOf`, `mapOf`), and thin families to maps `∂Δ[k] ⊗ L ⟶ E` composed with the
projection `‖∂Δ[k]‖ ⟶ ∂Δ[k]` (`famOf_pBd`, `mapOf_thinFam`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace FatReal

open Fat

/-! ### Discrete bisimplicial sets -/

/-- The bisimplicial set with discrete columns `A_i`. -/
abbrev disc (A : SSet.{u}) : SimplicialObject SSet.{u} := A ⋙ Functor.const SimplexCategoryᵒᵖ

/-- `A ⟶ diag (disc A)`. -/
def fromA (A : SSet.{u}) : A ⟶ Fat.diag (disc A) where
  app _ := TypeCat.ofHom fun a => a
  naturality _ _ _ := rfl

/-- `diag (disc A) ⟶ A`. -/
def toA (A : SSet.{u}) : Fat.diag (disc A) ⟶ A where
  app _ := TypeCat.ofHom fun a => a
  naturality _ _ _ := rfl

@[reassoc (attr := simp)] lemma fromA_toA (A : SSet.{u}) : fromA A ≫ toA A = 𝟙 _ := rfl
@[reassoc (attr := simp)] lemma toA_fromA (A : SSet.{u}) : toA A ≫ fromA A = 𝟙 _ := rfl

/-! ### The fat boundary as a fat realization -/

variable {k : ℕ} {L E : SSet.{u}}

/-- The boundary simplex of a face. -/
abbrev bdA := ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex) : SSet.{u})

lemma nf_mem_fatBd {i : ℕ} {n : SimplexCategoryᵒᵖ} (a : (bdA (k := k)).obj (op ⦋i⦌))
    (g : n.unop ⟶ ⦋i⦌) :
    (⟨FS.nf (stdSimplex.objEquiv a.1) g⟩ : (fatΔ.{u} k).obj n) ∈ (fatBd k).obj n := by
  refine (mem_fatBd_iff _).2 fun h => a.2 fun b => ?_
  obtain ⟨c, hc⟩ := h b
  exact ⟨_, hc⟩

/-- The fat family of a map out of `‖∂Δ[k]‖ ⊗ L`. -/
def famOf (u : (fatBd.{u} k : SSet.{u}) ⊗ L ⟶ E) : FatFam (disc (bdA (k := k))) L E := fun i =>
  { app n := TypeCat.ofHom fun x =>
      u.app n (⟨⟨FS.nf (stdSimplex.objEquiv x.1.1) (stdSimplex.objEquiv x.2.1)⟩,
        nf_mem_fatBd x.1 _⟩, x.2.2)
    naturality n n' φ := by
      ext ⟨a, r, l⟩
      let w : ((fatBd.{u} k : SSet.{u}) ⊗ L).obj n :=
        (⟨⟨FS.nf (stdSimplex.objEquiv a.1) (stdSimplex.objEquiv r)⟩, nf_mem_fatBd a _⟩, l)
      refine Eq.trans ?_ (NatTrans.naturality_apply u φ w)
      change u.app n' (⟨⟨FS.nf (stdSimplex.objEquiv a.1) (φ.unop ≫ stdSimplex.objEquiv r)⟩, _⟩,
        L.map φ l) = u.app n' ((((fatBd.{u} k : SSet.{u}) ⊗ L)).map φ w)
      exact congrArg (u.app n') (Prod.ext (Subtype.ext (ULift.ext (FS.act_nf _ _ _).symm)) rfl) }

lemma famOf_apply (u : (fatBd.{u} k : SSet.{u}) ⊗ L ⟶ E) {i : ℕ} {n : SimplexCategoryᵒᵖ}
    (a : (bdA (k := k)).obj (op ⦋i⦌)) (r : (Δ[i] : SSet.{u}).obj n) (l : L.obj n) :
    (famOf u i).app n (a, (r, l)) =
      u.app n (⟨⟨FS.nf (stdSimplex.objEquiv a.1) (stdSimplex.objEquiv r)⟩, nf_mem_fatBd a _⟩, l) :=
  rfl

lemma compatAll_famOf (u : (fatBd.{u} k : SSet.{u}) ⊗ L ⟶ E) : CompatAll (famOf u) := by
  intro p q' q θ _ _
  ext n ⟨a, r, l⟩
  change u.app n (⟨⟨FS.nf (θ ≫ stdSimplex.objEquiv a.1) (stdSimplex.objEquiv r)⟩, _⟩, l) =
    u.app n (⟨⟨FS.nf (stdSimplex.objEquiv a.1) (stdSimplex.objEquiv r ≫ θ)⟩, _⟩, l)
  exact congrArg (u.app n) (Prod.ext (Subtype.ext (ULift.ext (FS.nf_comp_mono _ _ _).symm)) rfl)

lemma par_famOf {L' : SSet.{u}} (κ : L' ⟶ L) (u : (fatBd.{u} k : SSet.{u}) ⊗ L ⟶ E) :
    par κ (famOf u) = famOf ((fatBd.{u} k : SSet.{u}) ◁ κ ≫ u) := rfl

lemma objEquiv_symm_mem_bd {i : ℕ} {n : SimplexCategoryᵒᵖ} (x : (fatBd.{u} k : SSet.{u}).obj n) :
    (stdSimplex.objEquiv.symm x.1.down.θ : (Δ[k] : SSet.{u}).obj (op ⦋x.1.down.i⦌)) ∈
      (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj (op ⦋x.1.down.i⦌) :=
  (mem_fatBd_iff x.1).1 x.2

/-- The map out of `‖∂Δ[k]‖ ⊗ L` of a fat family. -/
def mapOfApp (F : FatFam (disc (bdA (k := k))) L E) {n : SimplexCategoryᵒᵖ}
    (x : (fatBd.{u} k : SSet.{u}).obj n) (l : L.obj n) : E.obj n :=
  (F x.1.down.i).app n (⟨stdSimplex.objEquiv.symm x.1.down.θ, objEquiv_symm_mem_bd (i := 0) x⟩,
    (stdSimplex.objEquiv.symm x.1.down.s, l))

lemma mapOfApp_natural (F : FatFam (disc (bdA (k := k))) L E) (hF : CompatAll F)
    {n n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n') (x : (fatBd.{u} k : SSet.{u}).obj n) (l : L.obj n) :
    mapOfApp F ((fatBd.{u} k : SSet.{u}).map φ x) (L.map φ l) = E.map φ (mapOfApp F x l) := by
  let a : (bdA (k := k)).obj (op ⦋x.1.down.i⦌) :=
    ⟨stdSimplex.objEquiv.symm x.1.down.θ, objEquiv_symm_mem_bd (i := 0) x⟩
  let z : ((disc (bdA (k := k))).obj (op ⦋x.1.down.i⦌) ⊗ (Δ[x.1.down.i] ⊗ L)).obj n :=
    (a, (stdSimplex.objEquiv.symm x.1.down.s, l))
  have h := NatTrans.naturality_apply (F x.1.down.i) φ z
  let g := φ.unop ≫ x.1.down.s
  let z' : ((disc (bdA (k := k))).obj (op ⦋x.1.down.i⦌) ⊗ (Δ[(image g).len] ⊗ L)).obj n' :=
    (a, (stdSimplex.objEquiv.symm (factorThruImage g), L.map φ l))
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
    (hF (x.1.down.i + 1) (image.ι g) (Nat.lt_succ_self _)) n') z'
  refine hc.trans ?_
  refine Eq.trans ?_ h
  change (F x.1.down.i).app n' (a, (stdSimplex.objEquiv.symm (factorThruImage g ≫ image.ι g),
    L.map φ l)) = (F x.1.down.i).app n' (a, (stdSimplex.objEquiv.symm g, L.map φ l))
  rw [image.fac]

/-- **The map of a fat family** on `‖∂Δ[k]‖ ⊗ L`. -/
def mapOf (F : FatFam (disc (bdA (k := k))) L E) (hF : CompatAll F) :
    (fatBd.{u} k : SSet.{u}) ⊗ L ⟶ E where
  app n := TypeCat.ofHom fun x => mapOfApp F x.1 x.2
  naturality n n' φ := by
    ext ⟨x, l⟩
    exact mapOfApp_natural F hF φ x l

lemma mapOf_famOf (u : (fatBd.{u} k : SSet.{u}) ⊗ L ⟶ E) : mapOf (famOf u) (compatAll_famOf u) = u := by
  ext n ⟨⟨⟨x⟩, hx⟩, l⟩
  refine congrArg (u.app n) (Prod.ext (Subtype.ext (ULift.ext ?_)) rfl)
  change FS.nf (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm x.θ))
    (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm x.s)) = x
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, FS.nf_epi]
  rfl

lemma mapOf_par {L' : SSet.{u}} (κ : L' ⟶ L) (F : FatFam (disc (bdA (k := k))) L E)
    (hF : CompatAll F) (hF' : CompatAll (par κ F)) :
    mapOf (par κ F) hF' = ((fatBd.{u} k : SSet.{u}) ◁ κ) ≫ mapOf F hF := rfl

/-- The projection `‖∂Δ[k]‖ ⟶ ∂Δ[k]`. -/
abbrev pBd (k : ℕ) := pRes (fatπ.{u} k) (fatBd k) (∂Δ[k]) le_rfl

lemma mapOf_thinFam (w : Fat.diag (disc (bdA (k := k))) ⊗ L ⟶ E) :
    mapOf (thinFam _ w) (compatAll_thinFam w) = (pBd k ▷ L) ≫ (fromA _ ▷ L) ≫ w := by
  ext n ⟨⟨⟨x⟩, hx⟩, l⟩
  rfl

lemma famOf_pBd (v : (bdA (k := k)) ⊗ L ⟶ E) :
    famOf ((pBd k ▷ L) ≫ v) = thinFam (disc (bdA (k := k))) ((toA _ ▷ L) ≫ v) := by
  funext i
  ext n ⟨a, r, l⟩
  change v.app n (⟨stdSimplex.objEquiv.symm (factorThruImage (stdSimplex.objEquiv r) ≫
      image.ι (stdSimplex.objEquiv r) ≫ stdSimplex.objEquiv a.1), _⟩, l) =
    v.app n (⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv r ≫ stdSimplex.objEquiv a.1), _⟩, l)
  refine congrArg (v.app n) (Prod.ext (Subtype.ext ?_) rfl)
  change stdSimplex.objEquiv.symm (factorThruImage (stdSimplex.objEquiv r) ≫
      image.ι (stdSimplex.objEquiv r) ≫ stdSimplex.objEquiv a.1) =
    stdSimplex.objEquiv.symm (stdSimplex.objEquiv r ≫ stdSimplex.objEquiv a.1)
  rw [image.fac_assoc]

end FatReal

end StableAdams.EtaleHomotopyType
