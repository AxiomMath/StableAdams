module

public import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseZero.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.TelescopeQuasiIso
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The McDuff–Segal acyclicity theorem for strict simplicial monoids

For simplicial monoids `M, G : Δᵒᵖ ⥤ MonCat`, a monoid map `f : M ⟶ G` and a vertex `ℓ` of `M` (the line):

* `vert ℓ n`: the degenerate `n`-simplex of `ℓ`; `rTr ℓ`: right translation by `ℓ`, an endomorphism of the left
  regular action `selfAct M` acting only on the acted set;
* `actVia f`: `M` acting on `G` through `f` by left multiplication; `rTrVia f ℓ`: right translation by `f ℓ`;
  `kVia f`: the equivariant map `selfAct M → actVia f` given by `f`;
* **`acyclic_bar_actVia`**: if right translation by `f ℓ` is an integral quasi-isomorphism of `G`, and `H_*(f)`
  is the localization of `H_*(M)` at right translation by `ℓ` (the two colimit conditions, in every degree), then
  the two-sided bar `B(*, M, G)` (diagonal of `barB (actVia f)`) is integrally acyclic.

This is the homological core of the group completion theorem: no grouplike hypothesis on `M`; the conditions are on
`G` and on `H_*(f)`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.SBar

open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.HomologicalFibre StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.TelAcyc

variable {M G : SimplexCategoryᵒᵖ ⥤ MonCat.{0}}

/-- The degenerate `n`-simplex of a vertex. -/
def vert (ℓ : M.obj (op ⦋0⦌)) (n : SimplexCategoryᵒᵖ) : M.obj n :=
  M.map (SimplexCategory.const n.unop ⦋0⦌ 0).op ℓ

lemma map_vert (ℓ : M.obj (op ⦋0⦌)) {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') : M.map θ (vert ℓ n) = vert ℓ n' := by
  unfold vert
  rw [← ConcreteCategory.comp_apply, ← M.map_comp]
  congr 2

/-- **Right translation by the line** on the left regular action. -/
def rTr (ℓ : M.obj (op ⦋0⦌)) : SActHom (selfAct M) (selfAct M) where
  φ := 𝟙 _
  g := { app := fun n => TypeCat.ofHom fun x => (show M.obj n from x) * vert ℓ n
         naturality := fun n n' θ => by
           ext x
           change (show M.obj n' from M.map θ x) * vert ℓ n' = M.map θ ((show M.obj n from x) * vert ℓ n)
           rw [map_mul, map_vert] }
  equiv n a x := mul_assoc a (show M.obj n from x) (vert ℓ n)

/-- `M` acting on `G` through `f`. -/
def actVia (f : M ⟶ G) : SAct where
  M := M
  X := G ⋙ forget MonCat
  act n a x := f.app n a * (show G.obj n from x)
  one_act n x := by rw [map_one, one_mul]
  mul_act n a b x := by rw [map_mul, mul_assoc]
  nat {n n'} θ a x := by
    change G.map θ (f.app n a * (show G.obj n from x)) = f.app n' (M.map θ a) * G.map θ x
    rw [map_mul]
    congr 1
    exact (ConcreteCategory.congr_hom (f.naturality θ) a).symm

/-- **Right translation by `f ℓ`** on the action through `f`. -/
def rTrVia (f : M ⟶ G) (ℓ : M.obj (op ⦋0⦌)) : SActHom (actVia f) (actVia f) where
  φ := 𝟙 _
  g := (rTr (f.app _ ℓ)).g
  equiv n a x := mul_assoc (f.app n a) (show G.obj n from x) (vert (f.app _ ℓ) n)

/-- The equivariant map given by `f`. -/
def kVia (f : M ⟶ G) : SActHom (selfAct M) (actVia f) where
  φ := 𝟙 _
  g := Functor.whiskerRight f (forget MonCat)
  equiv n a x := map_mul (f.app n).hom a (show M.obj n from x)

lemma f_vert (f : M ⟶ G) (ℓ : M.obj (op ⦋0⦌)) (n : SimplexCategoryᵒᵖ) :
    f.app n (vert ℓ n) = vert (f.app _ ℓ) n :=
  ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) ℓ

lemma hkX (f : M ⟶ G) (ℓ : M.obj (op ⦋0⦌)) :
    (rTr ℓ).g ≫ (kVia f).g = (kVia f).g ≫ (rTrVia f ℓ).g := by
  ext n x
  change f.app n ((show M.obj n from x) * vert ℓ n) = f.app n x * vert (f.app _ ℓ) n
  rw [map_mul, f_vert]

/-- The bar of a composite of equivariant maps. -/
def SActHom.comp {A B C : SAct} (h : SActHom A B) (h' : SActHom B C) : SActHom A C where
  φ := h.φ ≫ h'.φ
  g := h.g ≫ h'.g
  equiv n a x := by
    change h'.g.app n (h.g.app n (A.act n a x)) = C.act n (h'.φ.app n (h.φ.app n a)) (h'.g.app n (h.g.app n x))
    rw [h.equiv, h'.equiv]

lemma barMap_comp {A B C : SAct} (h : SActHom A B) (h' : SActHom B C) :
    barMap h ≫ barMap h' = barMap (h.comp h') := rfl

lemma SActHom.ext' {A B : SAct} {h h' : SActHom A B} (e1 : h.φ = h'.φ) (e2 : h.g = h'.g) : h = h' := by
  cases h; cases h'; cases e1; cases e2; rfl

lemma hk (f : M ⟶ G) (ℓ : M.obj (op ⦋0⦌)) :
    barMap (rTr ℓ) ≫ barMap (kVia f) = barMap (kVia f) ≫ barMap (rTrVia f ℓ) := by
  rw [barMap_comp, barMap_comp]
  congr 1
  exact SActHom.ext' rfl (hkX f ℓ)

/-- **The McDuff–Segal acyclicity theorem for strict simplicial monoids.** -/
theorem acyclic_bar_actVia (f : M ⟶ G) (ℓ : M.obj (op ⦋0⦌))
    (hq : QuasiIso (SSet.chainComplexMap (rTrVia f ℓ).g Zc))
    (ha : ∀ q (y : ((SSet.homologyFunctor Zc q).obj (G ⋙ forget MonCat))), ∃ k,
      ∃ x : ((SSet.homologyFunctor Zc q).obj (M ⋙ forget MonCat)),
      (⇑(SSet.homologyMap (rTrVia f ℓ).g Zc q))^[k] y = SSet.homologyMap (kVia f).g Zc q x)
    (hb : ∀ q (x x' : ((SSet.homologyFunctor Zc q).obj (M ⋙ forget MonCat))),
      SSet.homologyMap (kVia f).g Zc q x = SSet.homologyMap (kVia f).g Zc q x' →
      ∃ k, (⇑(SSet.homologyMap (rTr ℓ).g Zc q))^[k] x = (⇑(SSet.homologyMap (rTr ℓ).g Zc q))^[k] x') :
    Acyclic (diagSSet (barB (actVia f))) :=
  acyclic_bar_of_telescope (rTr ℓ) (rTrVia f ℓ) (kVia f) rfl rfl (hk f ℓ) (hkX f ℓ)
    (acyclic_diag_barB_self M) hq
    (fun p => by
      change QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.powMap (Functor.whiskerRight (𝟙 M) (forget MonCat)) p) Zc)
      have e := powMap_whiskerRight_id (selfAct M) p
      erw [e]
      exact (inferInstance : QuasiIso (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Zc).map
        (𝟙 (StableAdams.GammaSpaceHomotopyTheory.SSetPow (Mset (selfAct M)) p)))))
    (quasiIso_colimMap_of_loc _ _ _ _ ha hb)

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.SBar
