module

public import StableAdams.AlgebraicTopology.SimplicialNerve.HornThickening.RigidificationIso
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.Flag
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.CellAttachment
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.HornThickening.FunctorUniqueness
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cube of a cell and its horn

For cell data `D` of `f : A ⟶ B` and a cell `i` (`χᵢ : Δ[m] ⟶ B`, `m = Nᵢ + 2`, missing face
`kᵢ`):

* `τ i = χᵢ(ι_m)`; `av i j = ψᵢ(j)` the vertices in `A`; `vtx_τ`: the vertex `j` of `τ i` is
  `f(av i j)`;
* `Cub i = T[m](0, m)` (the cube `(Δ[1])^{m-1}`) and `κ i : Cub i ⟶ 𝔖B(f(av i 0), f(av i m))`,
  `p ↦ (τ i, p)`;
* `H i = B_k(0, m) ⊆ Cub i` (the cubical horn), **anodyne** (`H_anod`);
* **`fac`**: a letter `(τ i, a, b, p)` with `p ∈ B_k(a, b)` is the image under `𝔖 f` of a
  simplex of `𝔖A(av i a, av i b)` (it comes from `𝔖 Λ^k[m]`).
-/

open CategoryTheory Limits Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm
open StableAdams.SectionedFibrationClassification.Binerve (T)

namespace CellData

variable {A B : SSet.{u}} {f : A ⟶ B} (D : CellData f) (i : D.I)

/-- The top simplex of a cell. -/
noncomputable def τ : B _⦋D.N i + 2⦌ := (D.χ i).app _ (RigidificationAdjunction.topS (D.N i + 2))

/-- The vertex `j` of the horn of a cell. -/
abbrev hv (j : Fin (D.N i + 3)) : (Λ[D.N i + 2, D.k i] : SSet.{u}) _⦋0⦌ :=
  (InnerHornRigidification.vtxL (n := D.N i) (k := D.k i) j).as

/-- The vertex `j` of a cell, in `A`. -/
noncomputable def av (j : Fin (D.N i + 3)) : A _⦋0⦌ := (D.ψ i).app _ (D.hv i j)

lemma topS_map (j : Fin (D.N i + 3)) :
    (Δ[D.N i + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋D.N i + 2⦌ j).op
      (RigidificationAdjunction.topS (D.N i + 2)) = (Λ[D.N i + 2, D.k i].ι).app _ (D.hv i j) := by
  apply stdSimplex.objEquiv.injective
  rfl

lemma vtx_τ (j : Fin (D.N i + 3)) : vtx B (D.τ i) (tO _ j) = f.app _ (D.av i j) := by
  unfold vtx τ av
  rw [← NatTrans.naturality_apply (D.χ i)]
  change (D.χ i).app _ ((Δ[D.N i + 2] : SSet.{u}).map _ (RigidificationAdjunction.topS (D.N i + 2))) = _
  rw [topS_map]
  exact congrArg (fun g => g.app (op ⦋0⦌) (D.hv i j)) (D.w i)

/-- The cube `T[m](0, m)` of a cell. -/
abbrev Cub : SSet.{u} := EnrichedCategory.Hom (V := SSet.{u}) (tO.{u} (D.N i + 2) 0)
  (tO (D.N i + 2) (Fin.last _))

/-- The hom simplicial sets of `𝔖B` and `𝔖A`. -/
abbrev HB (x y : B _⦋0⦌) : SSet.{u} := EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig B) (Rig.mk y)

abbrev HA (x y : A _⦋0⦌) : SSet.{u} := EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig A) (Rig.mk y)

/-- **The cube map of a cell** `p ↦ (τ i, p)`. -/
noncomputable def κ : D.Cub i ⟶ HB (f.app _ (D.av i 0)) (f.app _ (D.av i (Fin.last _))) where
  app U := ↾fun p => gen (⟨⟨_, D.τ i, tO _ 0, tO _ (Fin.last _), p⟩, D.vtx_τ i 0, D.vtx_τ i _⟩ :
    @Quiver.Hom (Q B U.unop.len) _ _ _)
  naturality U V φ := by
    ext p
    exact (opF_gen φ.unop (⟨⟨_, D.τ i, tO _ 0, tO _ (Fin.last _), p⟩, D.vtx_τ i 0, D.vtx_τ i _⟩ :
      @Quiver.Hom (Q B U.unop.len) _ _ _)).symm

lemma κ_app {q : ℕ} (p : (D.Cub i).obj (op ⦋q⦌)) :
    (D.κ i).app _ p = gen (⟨⟨_, D.τ i, tO _ 0, tO _ (Fin.last _), p⟩, D.vtx_τ i 0, D.vtx_τ i _⟩ :
      @Quiver.Hom (Q B q) _ _ _) := rfl

/-- The cubical horn of a cell. -/
abbrev H : (D.Cub i).Subcomplex := InnerHornRigidification.SB (D.hk0 i) (D.hkm i) (tO _ 0) (tO _ (Fin.last _))

/-- **The cubical horn of a cell is anodyne.** -/
theorem H_anod : anodyneExtensions (D.H i).ι := by
  have h := InnerHornRigidification.rigHorn_hom_zero_top_anodyne (D.hk0 i) (D.hkm i)
  obtain ⟨h1, h2⟩ := InnerHornRigidification.rigHorn_hom (D.hk0 i) (D.hkm i) (InnerHornRigidification.vtxL 0)
    (InnerHornRigidification.vtxL (Fin.last _))
  rw [h2] at h
  exact (anodyneExtensions.arrow_mk_iso_iff
    (CategoryTheory.Arrow.isoMk (asIso ((InnerHornRigidification.toBk (D.hk0 i) (D.hkm i)).map (InnerHornRigidification.vtxL 0)
      (InnerHornRigidification.vtxL (Fin.last _)))).symm (Iso.refl _) (by simp; rfl))).2 h

/-- **Letters of a cell from the horn come from `A`.** -/
theorem fac (a' b' : T.{u} (D.N i + 2)) {q : ℕ}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a' b').obj (op ⦋q⦌))
    (hp : p ∈ (InnerHornRigidification.SB (D.hk0 i) (D.hkm i) a' b').obj _) :
    ∃ w : (HA (D.av i a'.as.down) (D.av i b'.as.down)).obj (op ⦋q⦌),
      ((rigMap f).map _ _).app _ w =
        gen (⟨⟨_, D.τ i, a', b', p⟩, D.vtx_τ i _, D.vtx_τ i _⟩ : @Quiver.Hom (Q B q) _ _ _) := by
  let x := InnerHornRigidification.vtxL (n := D.N i) (k := D.k i) a'.as.down
  let y := InnerHornRigidification.vtxL (n := D.N i) (k := D.k i) b'.as.down
  obtain ⟨h1, h2⟩ := InnerHornRigidification.rigHorn_hom (D.hk0 i) (D.hkm i) x y
  have hiso : IsIso (((InnerHornRigidification.toBk (D.hk0 i) (D.hkm i)).map x y).app (op ⦋q⦌)) := inferInstance
  obtain ⟨w0, hw0⟩ := ((isIso_iff_bijective _).1 hiso).2 ⟨p, hp⟩
  have hp' : ((InnerHornRigidification.hornRig (n := D.N i) (k := D.k i)).map x y).app _ w0 = p := by
    rw [h2]
    exact congrArg Subtype.val hw0
  subst hp'
  refine ⟨((rigMap (D.ψ i)).map x y).app _ w0, eq_of_heq ?_⟩
  let r := ((rigMap Λ[D.N i + 2, D.k i].ι).map x y).app (op ⦋q⦌) w0
  have hL : HEq (((rigMap f).map (Rig.mk (D.av i a'.as.down)) (Rig.mk (D.av i b'.as.down))).app _
      (((rigMap (D.ψ i)).map x y).app _ w0)) (((rigMap (D.χ i)).map _ _).app _ r) :=
    (fmap_heq_of_eq (rigMap_comp (D.ψ i) f) x y w0).symm.trans
      ((fmap_heq_of_eq (congrArg rigMap (D.w i)).symm x y w0).trans
        (fmap_heq_of_eq (rigMap_comp _ (D.χ i)) x y w0))
  have hx : (iota (RigidificationAdjunction.topS (D.N i + 2))).obj a' = (rigMap Λ[D.N i + 2, D.k i].ι).obj x :=
    congrArg (fun F => EnrichedFunctor.obj F ((rigMap Λ[D.N i + 2, D.k i].ι).obj x))
      (fromRig_comp_toRig (D.N i + 2))
  have hy : (iota (RigidificationAdjunction.topS (D.N i + 2))).obj b' = (rigMap Λ[D.N i + 2, D.k i].ι).obj y :=
    congrArg (fun F => EnrichedFunctor.obj F ((rigMap Λ[D.N i + 2, D.k i].ι).obj y))
      (fromRig_comp_toRig (D.N i + 2))
  have hT : HEq (((iota (RigidificationAdjunction.topS (D.N i + 2))).map a' b').app _
      (((InnerHornRigidification.hornRig (n := D.N i) (k := D.k i)).map x y).app _ w0)) r :=
    fmap_heq_of_eq (fromRig_comp_toRig (D.N i + 2)) _ _ r
  have hR : HEq (gen (⟨⟨_, D.τ i, a', b', ((InnerHornRigidification.hornRig (n := D.N i) (k := D.k i)).map x y).app _ w0⟩,
      D.vtx_τ i _, D.vtx_τ i _⟩ : @Quiver.Hom (Q B q) _ _ _)) (((rigMap (D.χ i)).map _ _).app _ r) := by
    refine (gen_heq (D.vtx_τ i _).symm (D.vtx_τ i _).symm _ _ ⟨rfl, rfl⟩).trans ?_
    refine (fmap_heq_of_eq (iota_comp_rigMap (D.χ i) (RigidificationAdjunction.topS (D.N i + 2))).symm a' b'
      (((InnerHornRigidification.hornRig (n := D.N i) (k := D.k i)).map x y).app _ w0)).trans ?_
    exact InnerHornRigidification.fmap_heq_congr (rigMap (D.χ i)) hx hy hT
  exact hL.trans hR.symm

end CellData

end StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification
