module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.TruncatedFamily
public import StableAdams.CategoryTheory.Sites.Hypercover.CechNerveMapHomotopyTruncated
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Families of maps into a truncated Čech nerve

For an arrow `F : U ⟶ X` and `k : ℕ`, families over `Δ[k]` of truncated maps into the truncated Čech
nerve `tr_n (cechOver F)` are determined by their vertex restrictions (`Fam_ext_cech`), and every
choice of vertex maps comes from a family (`famCech`, `famCech_atVtx`). For `k = 1` these are
the truncated homotopies (`TPHomotopy`); for `k = 2` they give the canonical triangles used to
compose homotopies into Čech nerves.
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

open Families

variable {C : Type u} [Category.{v} C] [HasPullbacks C] (F : Arrow C)
  [HasFiniteProducts (Over F.right)]
  [∀ n : ℕ, HasWidePullback F.right (fun _ : Fin (n + 1) => F.left) fun _ => F.hom]

namespace Families

variable {D : Type*} [Category D] {n k : ℕ} {V W : SimplicialObject.Truncated D n}

lemma map_const_simplex {c d : (SimplexCategory.Truncated n)ᵒᵖ} (φ : c ⟶ d) (i : Fin (k + 1)) :
    ((SimplicialObject.truncation n).obj (Δ[k] : SSet.{v})).map φ (SSet.stdSimplex.const k i _) =
      SSet.stdSimplex.const k i _ := by
  apply SSet.stdSimplex.objEquiv.injective
  ext j
  rfl

/-- The value of a family at the vertex `i`, as a truncated map. -/
def Fam.atVtx (Φ : Fam (T := Δ[k]) V W) (i : Fin (k + 1)) : V ⟶ W where
  app c := Φ.app c (SSet.stdSimplex.const k i _)
  naturality c d φ := by
    have h := Φ.naturality φ (SSet.stdSimplex.const k i _)
    rw [map_const_simplex] at h
    exact h

/-- The vertex `i` of `Δ[k]`. -/
abbrev vtx (k : ℕ) (i : Fin (k + 1)) : (Δ[0] : SSet.{v}) ⟶ Δ[k] :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i)

end Families

namespace CechMapHomotopyTrunc

variable {n k : ℕ} {V : SimplicialObject.Truncated (Over F.right) n}

lemma trΔk_map_vertex {m : ℕ} (hm : m ≤ n) (j : Fin (m + 1))
    (t : ((SimplicialObject.truncation n).obj (Δ[k] : SSet.{v})).obj (op ⟨⦋m⦌, hm⟩)) :
    ((SimplicialObject.truncation n).obj (Δ[k] : SSet.{v})).map
      (SimplexCategory.Truncated.Hom.tr (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) (by simp) hm).op t =
      SSet.stdSimplex.const k ((SSet.stdSimplex.objEquiv t).toOrderHom j) (op ⦋0⦌) := by
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  fin_cases i
  rfl

/-- **The components of a family into a truncated Čech nerve are forced by its vertex values.** -/
lemma Fam_app_π (Φ : Fam V ((SimplicialObject.truncation n).obj (cechOver F)) Δ[k])
    (c : (SimplexCategory.Truncated n)ᵒᵖ) (t) (j : Fin ((ι c).unop.len + 1)) :
    (Φ.app c t).left ≫ πt F c j =
      ((Φ.atVtx ((SSet.stdSimplex.objEquiv t).toOrderHom j)).app c).left ≫ πt F c j := by
  obtain ⟨⟨⟨m⟩, hm⟩⟩ := c
  have h0 : (SimplexCategory.mk 0).len ≤ n := by simp
  let c₀ : (SimplexCategory.Truncated n)ᵒᵖ := op ⟨⦋0⦌, h0⟩
  let φ : (op ⟨⦋m⦌, hm⟩ : (SimplexCategory.Truncated n)ᵒᵖ) ⟶ c₀ :=
    (SimplexCategory.Truncated.Hom.tr (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) (by simp) hm).op
  have hπ : (((SimplicialObject.truncation n).obj (cechOver F)).map φ).left ≫ πt F c₀ 0 =
      πt F (op ⟨⦋m⦌, hm⟩) j := map_πt F φ 0
  have e : (Φ.app _ t).left ≫ πt F (op ⟨⦋m⦌, hm⟩) j =
      (V.map φ ≫ Φ.app c₀ (((SimplicialObject.truncation n).obj (Δ[k] : SSet.{v})).map φ t)).left ≫
        πt F c₀ 0 := by
    rw [Φ.naturality φ t, Over.comp_left, Category.assoc, hπ]
  rw [e, trΔk_map_vertex hm j t]
  change (V.map φ ≫ (Φ.atVtx _).app c₀).left ≫ πt F c₀ 0 = _
  rw [(Φ.atVtx _).naturality, Over.comp_left, Category.assoc, hπ]

/-- **Families into a truncated Čech nerve are determined by their vertex values.** -/
theorem Fam_ext_cech {Φ Ψ : Fam V ((SimplicialObject.truncation n).obj (cechOver F)) Δ[k]}
    (h : ∀ i, Φ.atVtx i = Ψ.atVtx i) : Φ = Ψ := by
  ext c t
  refine hom_ext_t F c _ _ fun j => ?_
  rw [Fam_app_π F Φ, Fam_app_π F Ψ, h]

/-- The component of the canonical family. -/
def famComp (f : Fin (k + 1) → (V ⟶ (SimplicialObject.truncation n).obj (cechOver F)))
    (c : (SimplexCategory.Truncated n)ᵒᵖ)
    (t : ((SimplicialObject.truncation n).obj (Δ[k] : SSet.{v})).obj c)
    (j : Fin ((ι c).unop.len + 1)) : (V.obj c).left ⟶ F.left :=
  ((f ((SSet.stdSimplex.objEquiv t).toOrderHom j)).app c).left ≫ πt F c j

lemma famComp_arrow (f : Fin (k + 1) → (V ⟶ (SimplicialObject.truncation n).obj (cechOver F)))
    (c) (t) (j : Fin ((ι c).unop.len + 1)) : famComp F f c t j ≫ F.hom = (V.obj c).hom := by
  rw [famComp, Category.assoc, πt_arrow]
  exact Over.w _

/-- The component of the canonical family at a simplex. -/
def famApp (f : Fin (k + 1) → (V ⟶ (SimplicialObject.truncation n).obj (cechOver F)))
    (c : (SimplexCategory.Truncated n)ᵒᵖ)
    (t : ((SimplicialObject.truncation n).obj (Δ[k] : SSet.{v})).obj c) :
    V.obj c ⟶ ((SimplicialObject.truncation n).obj (cechOver F)).obj c :=
  Over.homMk (WidePullback.lift (V.obj c).hom (famComp F f c t) (famComp_arrow F f c t))
    (WidePullback.lift_base _ _ _ _)

lemma famApp_π (f : Fin (k + 1) → (V ⟶ (SimplicialObject.truncation n).obj (cechOver F)))
    (c : (SimplexCategory.Truncated n)ᵒᵖ)
    (t : ((SimplicialObject.truncation n).obj (Δ[k] : SSet.{v})).obj c)
    (j : Fin ((ι c).unop.len + 1)) :
    (famApp F f c t).left ≫ πt F c j = famComp F f c t j :=
  WidePullback.lift_π _ _ _ _ _

/-- **The canonical family with prescribed vertex maps.** -/
def famCech (f : Fin (k + 1) → (V ⟶ (SimplicialObject.truncation n).obj (cechOver F))) :
    Fam V ((SimplicialObject.truncation n).obj (cechOver F)) Δ[k] where
  app := famApp F f
  naturality {c d} φ t := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left]
    refine hom_ext_t F d _ _ fun j => ?_
    rw [Category.assoc, famApp_π, Category.assoc, map_πt, famApp_π]
    unfold famComp
    exact nat_π' F (f _) φ j

lemma famCech_atVtx (f : Fin (k + 1) → (V ⟶ (SimplicialObject.truncation n).obj (cechOver F)))
    (i : Fin (k + 1)) : (famCech F f).atVtx i = f i := by
  refine NatTrans.ext (funext fun c => Over.OverMorphism.ext ?_)
  refine hom_ext_t F c _ _ fun j => ?_
  exact (famApp_π F f c _ j).trans rfl

/-- **Every truncated homotopy into a truncated Čech nerve is the canonical family on its
endpoints.** -/
lemma TPHomotopy_eq_famCech {f g : V ⟶ (SimplicialObject.truncation n).obj (cechOver F)}
    (H : TPHomotopy f g) : Fam.ofTP H = famCech F (k := 1) ![f, g] := by
  refine Fam_ext_cech F fun i => ?_
  rw [famCech_atVtx]
  fin_cases i
  · exact NatTrans.ext (funext fun c => H.h₀ c)
  · exact NatTrans.ext (funext fun c => H.h₁ c)

end CechMapHomotopyTrunc

end StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType

namespace Families

variable {D : Type u} [Category.{v} D] {n : ℕ} {V W : SimplicialObject.Truncated D n} {T : SSet.{v}}

lemma Fam.map_postcomp {D' : Type*} [Category D'] {W' : SimplicialObject.Truncated D n}
    (Θ : Fam V W T) (q : W ⟶ W') (F : D ⥤ D') :
    (Θ.postcomp q).map F = (Θ.map F).postcomp (Functor.whiskerRight q F) := by
  ext c t
  exact F.map_comp _ _

lemma Fam.map_precomp {D' : Type*} [Category D'] {V' : SimplicialObject.Truncated D n}
    (Θ : Fam V W T) (p : V' ⟶ V) (F : D ⥤ D') :
    (Θ.precomp p).map F = (Θ.map F).precomp (Functor.whiskerRight p F) := by
  ext c t
  exact F.map_comp _ _

lemma Fam.const_map {D' : Type*} [Category D'] (f : V ⟶ W) (F : D ⥤ D') :
    (Fam.const f T).map F = Fam.const (Functor.whiskerRight f F) T := rfl

lemma TPHomotopy.postcomp_H {f g : V ⟶ W} {W' : SimplicialObject.Truncated D n}
    (H : TPHomotopy f g) (q : W ⟶ W') : (H.postcomp q).H = Fam.postcomp (T := Δ[1]) H.H q := rfl

lemma TPHomotopy.precomp_H {f g : V ⟶ W} {V' : SimplicialObject.Truncated D n}
    (H : TPHomotopy f g) (p : V' ⟶ V) : (H.precomp p).H = Fam.precomp (T := Δ[1]) H.H p := rfl

lemma TPHomotopy.map_H {D' : Type*} [Category D'] {f g : V ⟶ W} (H : TPHomotopy f g)
    (F : D ⥤ D') : (H.map F).H = Fam.map (T := Δ[1]) H.H F := rfl

variable {k m : ℕ}

lemma Fam.atVtx_restr (Φ : Fam V W (Δ[k] : SSet.{v})) (θ : ⦋m⦌ ⟶ ⦋k⦌) (j : Fin (m + 1)) :
    (Φ.restr (SSet.stdSimplex.map θ)).atVtx j = Φ.atVtx (θ.toOrderHom j) := by
  refine NatTrans.ext (funext fun c => ?_)
  change Φ.app c ((SSet.stdSimplex.map θ).app _ _) = Φ.app c _
  congr 1

end Families

namespace CechMapHomotopyTrunc

open Families

variable {C : Type u} [Category.{v} C] [HasPullbacks C] (F : Arrow C)
  [HasFiniteProducts (Over F.right)]
  [∀ n : ℕ, HasWidePullback F.right (fun _ : Fin (n + 1) => F.left) fun _ => F.hom]
  {n k m : ℕ} {V : SimplicialObject.Truncated (Over F.right) n}

/-- **Canonical families restrict to canonical families.** -/
lemma famCech_restr (f : Fin (k + 1) → (V ⟶ (SimplicialObject.truncation n).obj (cechOver F)))
    (θ : ⦋m⦌ ⟶ ⦋k⦌) :
    (famCech F f).restr (SSet.stdSimplex.map θ) = famCech F (fun j => f (θ.toOrderHom j)) := by
  refine Fam_ext_cech F fun j => ?_
  rw [Fam.atVtx_restr, famCech_atVtx, famCech_atVtx]

/-- **A canonical family with constant vertices is constant.** -/
lemma famCech_const (v₀ : V ⟶ (SimplicialObject.truncation n).obj (cechOver F))
    (f : Fin (k + 1) → (V ⟶ (SimplicialObject.truncation n).obj (cechOver F)))
    (hf : ∀ j, f j = v₀) : famCech F f = Fam.const v₀ Δ[k] := by
  refine Fam_ext_cech F fun j => ?_
  rw [famCech_atVtx, hf]
  rfl

/-- **A truncated homotopy into a Čech nerve, as a canonical family.** -/
lemma TPHomotopy_H_eq_famCech {f g : V ⟶ (SimplicialObject.truncation n).obj (cechOver F)}
    (H : TPHomotopy f g) : H.H = famCech F (k := 1) ![f, g] := TPHomotopy_eq_famCech F H

end CechMapHomotopyTrunc

end StableAdams.EtaleHomotopyType
