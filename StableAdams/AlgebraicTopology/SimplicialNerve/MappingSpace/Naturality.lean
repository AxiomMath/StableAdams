module

public import StableAdams.AlgebraicTopology.SimplicialNerve.ConstantEnrichment
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Right
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller
import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.RightPinch

@[expose] public section

/-!
# Naturality of the mapping space identifications in enriched functors

An enriched functor `H : C → D` induces `N_hc H`, hence maps `Map^R_{N_hc C}(x, y) → Map^R_{N_hc D}(Hx, Hy)`
and `Map_{N_hc C}(x, y) → Map_{N_hc D}(Hx, Hy)`, and `H_{x,y} : C(x, y) → D(Hx, Hy)` induces maps of the
right-Hom objects by postcomposition. The identifications `Map^R ≅ R_{S₊} K` and `Map ≅ R_W K` commute
with these maps.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentMapRes

universe v u

open SSet CubeNerve Binerve Pinched MappingSpace CoherentHorn

/-! ### Functoriality of the mapping spaces and right-Hom objects -/

section Functoriality

variable {N N' : SSet.{u}} (p : N ⟶ N') (x y : N _⦋0⦌)

lemma cst_post (k : ℕ) (z : N _⦋0⦌) : p.app _ (cst k z) = cst k (p.app _ z) :=
  NatTrans.naturality_apply p _ z

/-- **`Map^R` is functorial**: postcomposition with a map of simplicial sets. -/
def rmapPost : RMap x y ⟶ RMap (p.app _ x) (p.app _ y) where
  app U := ↾fun σ => ⟨p.app _ σ.1, by
    refine ⟨?_, ?_⟩
    · rw [← NatTrans.naturality_apply p, σ.2.1, cst_post]
    · rw [← NatTrans.naturality_apply p, σ.2.2]⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (by
    change p.app _ (N.map (ext θ.unop).op σ.1) = N'.map (ext θ.unop).op (p.app _ σ.1)
    exact NatTrans.naturality_apply p _ σ.1)

lemma FMap_map_val {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (f : (FMap x y).obj U) :
    ((FMap x y).map θ f).1 = (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ f.1 := rfl

/-- **`Map` is functorial**: postcomposition with a map of simplicial sets. -/
def fmapPost : FMap x y ⟶ FMap (p.app _ x) (p.app _ y) where
  app U := ↾fun f => ⟨f.1 ≫ p, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) f.2.1).trans (SSet.const_comp _ _)),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) f.2.2).trans (SSet.const_comp _ _))⟩
  naturality U V θ := by
    ext f : 3
    apply Subtype.ext
    change ((SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ f.1) ≫ p = (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ f.1 ≫ p
    exact Category.assoc _ _ _

end Functoriality

section PostHom

variable {K K' : SSet.{v}} (φ : K ⟶ K')

/-- `R_{S₊}` on maps: postcomposition. -/
def RSpost : RS.{v, u} K ⟶ RS.{v, u} K' where
  app U := ↾fun g => ULift.up (g.down ≫ φ)
  naturality U V θ := by
    ext g : 3
    apply ULift.ext
    change (flagMap θ.unop.toOrderHom.uliftMap ≫ g.down) ≫ φ = flagMap θ.unop.toOrderHom.uliftMap ≫ g.down ≫ φ
    exact Category.assoc _ _ _

end PostHom

/-! ### Coherent simplices of composites -/

section Composite

variable {O O' : Type u} [EnrichedCategory SSet.{v} O] [EnrichedCategory SSet.{v} O']
  (H : EnrichedFunctor SSet.{v} O O')

lemma toData_compH {J : Type v} [LinearOrder J] (G : EnrichedFunctor SSet.{v} (SimplicialThickening J) O)
    (a b : SimplicialThickening J) (h : a.as ≤ b.as) :
    (toData J O' (G.comp SSet.{v} H)).f a b h = (toData J O G).f a b h ≫ H.map _ _ := by
  change (cubeIso h).inv ≫ G.map a b ≫ H.map _ _ = ((cubeIso h).inv ≫ G.map a b) ≫ H.map _ _
  rw [Category.assoc]

lemma mix_Hmap2 {X Y Z A : SSet.{v}} {p q p' q' : O} (m₁ : X ⟶ Y) (m₂ : Y ⟶ Z)
    (g : Z ⟶ EnrichedCategory.Hom (V := SSet.{v}) p q) (hp : p = p') (hq : q = q')
    (h1 : EnrichedCategory.Hom (V := SSet.{v}) p q = EnrichedCategory.Hom (V := SSet.{v}) p' q')
    (h2 : EnrichedCategory.Hom (V := SSet.{v}) (H.obj p') (H.obj q') = A)
    (h3 : EnrichedCategory.Hom (V := SSet.{v}) (H.obj p) (H.obj q) = A) (h4 : A = A) :
    ((m₁ ≫ m₂ ≫ g ≫ eqToHom h1) ≫ H.map p' q') ≫ eqToHom h2 = (m₁ ≫ m₂ ≫ (g ≫ H.map p q) ≫ eqToHom h3) ≫ eqToHom h4 := by
  subst hp hq
  simp

lemma idl_Hmap2 {X A : SSet.{v}} {p q : O} {p' : O'} (hpq : p = q) (hp' : H.obj p = p')
    (h1 : EnrichedCategory.Hom (V := SSet.{v}) p p = EnrichedCategory.Hom (V := SSet.{v}) p q)
    (h2 : EnrichedCategory.Hom (V := SSet.{v}) (H.obj p) (H.obj q) = A)
    (h3 : EnrichedCategory.Hom (V := SSet.{v}) p' p' = A) (h4 : A = A) :
    ((toUnit X ≫ eId SSet.{v} p ≫ eqToHom h1) ≫ H.map p q) ≫ eqToHom h2 = (toUnit X ≫ eId SSet.{v} p' ≫ eqToHom h3) ≫ eqToHom h4 := by
  subst hpq hp'
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, EnrichedFunctor.map_id_assoc, Category.comp_id]

variable {x y : (hcNerve.{v, u} O) _⦋0⦌}

/-- The image of a vertex. -/
abbrev Hv (z : (hcNerve.{v, u} O) _⦋0⦌) : (hcNerve.{v, u} O') _⦋0⦌ := (DiscreteHc.hcMap H).app _ z

lemma ob_H {n : ℕ} (t : T.{v} (n + 1)) : H.obj (ob x y n t) = ob (Hv H x) (Hv H y) n t := by
  unfold ob; split_ifs <;> rfl

/-- **`Ψ` commutes with enriched functors** on `Map^R`. -/
lemma Psi_post {n : ℕ} (g : SpU.{v} n ⟶ KH x y) :
    (rmapPost (DiscreteHc.hcMap H) x y).app (op ⦋n⦌) (Psi g) =
      Psi (x := Hv H x) (y := Hv H y) (g ≫ H.map (vo x) (vo y)) := by
  apply Subtype.ext
  change (ofData _ O (Dg g)).comp SSet.{v} H = ofData _ O' (Dg (x := Hv H x) (y := Hv H y) (g ≫ H.map (vo x) (vo y)))
  refine eq_of_toData (ob (Hv H x) (Hv H y) n) (fun t => ob_H H t) (fun _ => rfl) fun a b h => ?_
  rw [toData_compH, toData_ofData_f, toData_ofData_f]
  by_cases hm : b.as.down = Fin.last (n + 1) ∧ a.as.down ≠ Fin.last (n + 1)
  · rw [Dg_f_top g a b h hm.1 hm.2, Dg_f_top (x := Hv H x) (y := Hv H y) _ a b h hm.1 hm.2]
    exact mix_Hmap2 H _ _ _ (ob_ne a hm.2).symm (ob_last b hm.1).symm _ _ _ _
  · rw [Dg_f_id' g a b h hm, Dg_f_id' (x := Hv H x) (y := Hv H y) _ a b h hm]
    exact idl_Hmap2 H (ob_same h hm) (ob_H H a) _ _ _ _

/-- **`Map^R_{N_hc C}(x, y) ≅ R_{S₊} C(x, y)` is natural in enriched functors.** -/
theorem rightMapIso_natural :
    rmapPost (DiscreteHc.hcMap H) x y ≫ (rightMapIso (x := Hv H x) (y := Hv H y)).hom =
      (rightMapIso (x := x) (y := y)).hom ≫ RSpost.{v, u} (H.map (vo x) (vo y)) := by
  refine NatTrans.ext (funext fun U => ?_)
  ext σ
  apply ULift.ext
  obtain ⟨⟨n⟩⟩ := U
  change Phi ((rmapPost (DiscreteHc.hcMap H) x y).app (op ⦋n⦌) σ) = Phi σ ≫ H.map (vo x) (vo y)
  conv_lhs => rw [← Psi_Phi σ, Psi_post]
  exact Phi_Psi _

end Composite

end CoherentMapRes

end StableAdams.SectionedFibrationClassification
