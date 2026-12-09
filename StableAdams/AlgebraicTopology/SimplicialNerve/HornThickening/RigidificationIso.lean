module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Adjunction
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.StdSimplex
public import StableAdams.AlgebraicTopology.SimplicialNerve.HornThickening.FunctorOfHorn
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.HornThickening.FunctorUniqueness
import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubicalHorn
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `𝔖 Λ^k[m] ≅ B_k`: the rigidification of an inner horn

For `m = n + 2` and `0 < k < m`, with `𝔖 X = RigidificationAdjunction.Rig X` (the explicit left adjoint of `N_hc`):

* **`toBk : 𝔖 Λ^k[m] → B_k`**, the adjoint of `iH`, and `ofBk = Gh (η_Λ)` are mutually inverse
  (`toBk_ofBk`, `ofBk_toBk`);
* **`toBk_incl`**: followed by `B_k ⊆ T[m]` it is the actual map `𝔖(Λ^k[m] ↪ Δ[m])` followed by
  `𝔖 Δ[m] ≅ T[m]` (`RigidificationAdjunction.fromRig`);
* hence (**`rigHorn_hom`**) every hom map of `𝔖(Λ^k[m]) → 𝔖(Δ[m]) ≅ T[m]` is an isomorphism onto
  the subcomplex `B_k(a, b)` — the identity onto the full cube except over `(0, m)` — and
  (**`rigHorn_hom_zero_top`**) over `(0, m)` it is, up to the isomorphisms `𝔖Λ(0, m) ≅ H_k` and
  `T[m](0, m) ≅ (Δ[1])^{m-1}`, the cubical horn inclusion `H_k ↪ (Δ[1])^{(0, m)}`, which is
  anodyne (`StableAdams.SectionedFibrationClassification.CubeNerve.hornK_anodyne`); so the hom map itself is anodyne
  (**`rigHorn_hom_zero_top_anodyne`**).
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialThickening

namespace StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification

universe u

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.CubeNerve StableAdams.SectionedFibrationClassification.CoherentHorn

/-! ### Generic: mutually inverse enriched functors are homwise isomorphisms -/

lemma isIso_map_of_inverse {A B : Type u} [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
    (F : EnrichedFunctor SSet.{u} A B) (G : EnrichedFunctor SSet.{u} B A)
    (h₁ : F.comp SSet.{u} G = EnrichedFunctor.id SSet.{u} A) (h₂ : G.comp SSet.{u} F = EnrichedFunctor.id SSet.{u} B)
    (x y : A) : IsIso (F.map x y) := by
  have hx : G.obj (F.obj x) = x := congrArg (fun H => EnrichedFunctor.obj H x) h₁
  have hy : G.obj (F.obj y) = y := congrArg (fun H => EnrichedFunctor.obj H y) h₁
  have : ∀ U, IsIso ((F.map x y).app U) := fun U => by
    rw [isIso_iff_bijective]
    refine ⟨fun z z' e => ?_, fun w => ?_⟩
    · have e1 := RigidificationAdjunction.fmap_heq_of_eq h₁ x y z
      have e2 := RigidificationAdjunction.fmap_heq_of_eq h₁ x y z'
      change HEq ((G.map _ _).app U ((F.map x y).app U z)) z at e1
      change HEq ((G.map _ _).app U ((F.map x y).app U z')) z' at e2
      rw [e] at e1
      exact eq_of_heq (e1.symm.trans e2)
    · let z₀ := (G.map (F.obj x) (F.obj y)).app U w
      let z : (EnrichedCategory.Hom (V := SSet.{u}) x y).obj U := cast (by rw [hx, hy]) z₀
      refine ⟨z, eq_of_heq ?_⟩
      have e3 := RigidificationAdjunction.fmap_heq_of_eq h₂ (F.obj x) (F.obj y) w
      change HEq ((F.map _ _).app U z₀) w at e3
      exact (fmap_heq_congr F hx.symm hy.symm (cast_heq _ z₀)).trans e3
  exact NatIso.isIso_of_isIso_app _

variable {n : ℕ} {k : Fin (n + 3)} (hk0 : 0 < k) (hkm : k < Fin.last (n + 2))

/-- The inner horn `Λ^k[m]`. -/
abbrev Lam (n : ℕ) (k : Fin (n + 3)) : SSet.{u} := (horn.{u} (n + 2) k : SSet.{u})

/-- **The comparison `𝔖 Λ^k[m] → B_k`**, the adjoint of `iH`. -/
noncomputable def toBk : EnrichedFunctor SSet.{u} (RigidificationAdjunction.Rig (Lam.{u} n k)) (Bk hk0 hkm) :=
  RigidificationAdjunction.ext (iH hk0 hkm)

/-- **The inverse `B_k → 𝔖 Λ^k[m]`**, the enriched functor of the unit horn `η_Λ`. -/
noncomputable def ofBk : EnrichedFunctor SSet.{u} (Bk hk0 hkm) (RigidificationAdjunction.Rig (Lam.{u} n k)) :=
  Gh hk0 hkm (RigidificationAdjunction.eta (Lam.{u} n k))

theorem toBk_ofBk : (toBk hk0 hkm).comp SSet.{u} (ofBk hk0 hkm) = EnrichedFunctor.id SSet.{u} _ :=
  RigidificationAdjunction.eq_of_eta_comp (by
    rw [RigidificationAdjunction.hcMap_comp, ← Category.assoc, toBk, RigidificationAdjunction.eta_comp_hcMap_ext, ofBk, iH_comp_Gh,
      RigidificationAdjunction.hcMap_id, Category.comp_id])

theorem ofBk_toBk : (ofBk hk0 hkm).comp SSet.{u} (toBk hk0 hkm) = EnrichedFunctor.id SSet.{u} _ :=
  Gh_unique hk0 hkm (by
    rw [RigidificationAdjunction.hcMap_comp, ← Category.assoc, ofBk, iH_comp_Gh, toBk, RigidificationAdjunction.eta_comp_hcMap_ext,
      RigidificationAdjunction.hcMap_id, Category.comp_id])

/-- `iH` followed by `B_k ⊆ T[m]` is the horn inclusion followed by `Δ[m] ⟶ N_hc T[m]`. -/
lemma iH_incl : iH hk0 hkm ≫ DiscreteHc.hcMap (Sub.incl _) = (horn.{u} (n + 2) k).ι ≫ RigidificationAdjunction.toT (n + 2) := by
  ext U θ
  change RigidificationAdjunction.tf (stdSimplex.objEquiv θ.1) = (RigidificationAdjunction.toT (n + 2)).app U θ.1
  change _ = (RigidificationAdjunction.tf (stdSimplex.objEquiv θ.1)).comp SSet.{u} (EnrichedFunctor.id SSet.{u} _)
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun a b => ?_
  rfl

/-- **The comparison is compatible with `𝔖(Λ ↪ Δ)` and `𝔖 Δ[m] ≅ T[m]`.** -/
theorem toBk_incl : (toBk hk0 hkm).comp SSet.{u} (Sub.incl _) =
    (RigidificationAdjunction.rigMap (horn.{u} (n + 2) k).ι).comp SSet.{u} (RigidificationAdjunction.fromRig (n + 2)) :=
  RigidificationAdjunction.eq_of_eta_comp (by
    rw [RigidificationAdjunction.hcMap_comp, ← Category.assoc, toBk, RigidificationAdjunction.eta_comp_hcMap_ext, iH_incl,
      RigidificationAdjunction.hcMap_comp, ← Category.assoc, RigidificationAdjunction.eta_natural, Category.assoc, RigidificationAdjunction.fromRig,
      RigidificationAdjunction.eta_comp_hcMap_ext])

/-- The actual rigidified horn inclusion, read in `T[m]`. -/
noncomputable abbrev hornRig : EnrichedFunctor SSet.{u} (RigidificationAdjunction.Rig (Lam.{u} n k)) (T.{u} (n + 2)) :=
  (RigidificationAdjunction.rigMap (horn.{u} (n + 2) k).ι).comp SSet.{u} (RigidificationAdjunction.fromRig (n + 2))

/-- **The hom maps of `𝔖(Λ^k[m]) → 𝔖Δ[m] ≅ T[m]`**: an isomorphism onto `B_k(a, b)` followed by its
inclusion. -/
theorem rigHorn_hom (x y : RigidificationAdjunction.Rig (Lam.{u} n k)) :
    IsIso ((toBk hk0 hkm).map x y) ∧
      (hornRig (n := n) (k := k)).map x y = (toBk hk0 hkm).map x y ≫ (SB hk0 hkm _ _).ι :=
  ⟨isIso_map_of_inverse _ _ (toBk_ofBk hk0 hkm) (ofBk_toBk hk0 hkm) x y, by
    ext U z
    exact (eq_of_heq (RigidificationAdjunction.fmap_heq_of_eq (toBk_incl hk0 hkm) x y z)).symm⟩

/-! ### The hom over `(0, m)` -/

/-- The vertex `i` of the horn, as an object of `𝔖 Λ^k[m]`. -/
def vtxL (i : Fin (n + 3)) : RigidificationAdjunction.Rig (Lam.{u} n k) :=
  ⟨⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ i), by simp⟩⟩

lemma hornRig_vtxL (i : Fin (n + 3)) : (hornRig (n := n) (k := k)).obj (vtxL i) = ⟨ULift.up i⟩ := rfl

/-- `B_k(0, m) ⟶ H_k` is an isomorphism. -/
instance isIso_hornLift : IsIso (hornLift hk0 hkm (⟨ULift.up 0⟩ : T.{u} (n + 2)) ⟨ULift.up (Fin.last (n + 2))⟩ ⟨rfl, rfl⟩) := by
  have : ∀ U, IsIso ((hornLift hk0 hkm (⟨ULift.up 0⟩ : T.{u} (n + 2)) ⟨ULift.up (Fin.last (n + 2))⟩ ⟨rfl, rfl⟩).app U) :=
    fun U => by
      rw [isIso_iff_bijective]
      refine ⟨fun z z' e => Subtype.ext (toCube_injective
        (show (ULift.up.{u} (0 : Fin (n + 3))) ≤ ULift.up (Fin.last (n + 2)) from Fin.zero_le _)
        (by exact congrArg Subtype.val e)), fun y => ?_⟩
      refine ⟨⟨(cubeIso (show (ULift.up.{u} (0 : Fin (n + 3))) ≤ ULift.up (Fin.last (n + 2)) from Fin.zero_le _)).inv.app U y.1,
        fun _ => ?_⟩, Subtype.ext ?_⟩
      · change (toCube _ _).app U ((cubeIso _).inv.app U y.1) ∈ _
        rw [toCube_inv_app]
        exact y.2
      · change (toCube _ _).app U ((cubeIso _).inv.app U y.1) = y.1
        rw [toCube_inv_app]
  exact NatIso.isIso_of_isIso_app _

/-- **The hom `𝔖 Λ^k[m](0, m)` is the cubical horn**: the hom map of `𝔖(Λ ↪ Δ)` (read in
`T[m](0, m) ≅ (Δ[1])^{(0, m)}`) is, under an isomorphism `𝔖 Λ^k[m](0, m) ≅ H_k`, the inclusion of
`H_k = ⋃_c {t_c = 1} ∪ ⋃_{w ≠ k} {t_w = 0}`. -/
theorem rigHorn_hom_zero_top :
    ∃ e : (EnrichedCategory.Hom (V := SSet.{u}) (vtxL (n := n) (k := k) 0) (vtxL (Fin.last (n + 2))) : SSet.{u}) ≅
        ((hornK (kc hk0 hkm) : (Qc.{u} n).Subcomplex) : SSet.{u}),
      (hornRig (n := n) (k := k)).map (vtxL 0) (vtxL (Fin.last (n + 2))) ≫
        toCube (ULift.up.{u} (0 : Fin (n + 3))) (ULift.up (Fin.last (n + 2))) = e.hom ≫ (hornK (kc hk0 hkm)).ι := by
  obtain ⟨h1, h2⟩ := rigHorn_hom hk0 hkm (vtxL (n := n) (k := k) 0) (vtxL (Fin.last (n + 2)))
  refine ⟨@asIso _ _ _ _ _ h1 ≪≫ @asIso _ _ _ _ (hornLift hk0 hkm (⟨ULift.up 0⟩ : T.{u} (n + 2))
    ⟨ULift.up (Fin.last (n + 2))⟩ ⟨rfl, rfl⟩) (isIso_hornLift hk0 hkm), ?_⟩
  rw [h2]
  rfl

include hk0 hkm in
/-- **The hom map of `𝔖(Λ^k[m] ↪ Δ[m])` over `(0, m)` is anodyne** (for `0 < k < m`). -/
theorem rigHorn_hom_zero_top_anodyne :
    anodyneExtensions.{u} ((hornRig (n := n) (k := k)).map (vtxL 0) (vtxL (Fin.last (n + 2)))) := by
  obtain ⟨e, he⟩ := rigHorn_hom_zero_top hk0 hkm
  have w : e.hom ≫ (hornK (kc hk0 hkm)).ι = (hornRig (n := n) (k := k)).map (vtxL 0) (vtxL (Fin.last (n + 2))) ≫
      (cubeIso (show (ULift.up.{u} (0 : Fin (n + 3))) ≤ ULift.up (Fin.last (n + 2)) from Fin.zero_le _)).hom :=
    he.symm
  exact (anodyneExtensions.arrow_mk_iso_iff (Arrow.isoMk e (cubeIso _) w)).2 (hornK_anodyne _)

/-! ### The relabelling `castQ` -/

/-- The relabelling `castQ` is an isomorphism. -/
instance isIso_castQ (a b : T.{u} (n + 2)) (ha : a.as.down = 0) (hb : b.as.down = Fin.last (n + 2)) :
    IsIso (castQ (n := n) a b ha hb) := by
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  change a = 0 at ha
  change b = Fin.last (n + 2) at hb
  subst ha hb
  exact (show castQ (n := n) (⟨ULift.up 0⟩ : T.{u} (n + 2)) ⟨ULift.up (Fin.last (n + 2))⟩ rfl rfl = 𝟙 _ from rfl) ▸
    inferInstance

lemma hornLift_ι (a b : T.{u} (n + 2)) (hnp : NP a b) :
    hornLift hk0 hkm a b hnp ≫ (hornK (kc hk0 hkm)).ι = (SB hk0 hkm a b).ι ≫ toCube a.as b.as ≫ castQ (n := n) a b hnp.1 hnp.2 :=
  rfl

end StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification
