module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.DiscreteNaturality
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The prescribed comparison `η : X(k)^_p ⟶ Ét_p(X)` and its Galois equation

For the actual coefficient functor `C` (no homotopical property of `C` is used here) and an algebraically
closed field `k`:

* `ProductPairing C`: **the exact law required of the completion** — a pairing
  `C A ⊗ C B ⟶ C (A ⊗ B)` natural in both variables (BK I.7.2). It is a hypothesis-structure, not an
  axiom; nothing about it is assumed beyond its two fields;
* `etaRaw pp X π : K ⊗ ulift C(X(k)) ⟶ ét_C(X)`, `K = ét_C(Spec k)`, **keeping the `K` variable**:
  `etSpecIso ⊗ 1`, the lifted pairing, `etDiscreteIso⁻¹` and `etMap C (taut X π)` of the
  tautological map `X(k)_k ⟶ X`;
* `eta pp X π := curry (etaRaw pp X π) : ulift C(X(k)) ⟶ Map(K, ét_C(X))` (the adjoint);
* `eta_natural`: naturality for every map of simplicial schemes over `Spec k`;
* `etaRaw_galois` and **`eta_galois`** for `X = X_ℤ × Spec k`: with the semilinear actions —
  `specH ρ` on `K`, `galH ρ` on `ét_C(X)`, conjugation `conjH ρ` on `Map(K, ét_C(X))` and the
  point action `pointActSSet ρ` (`s ↦ Spec ρ⁻¹ ≫ s ≫ (1 × Spec ρ)`):
  `eta ≫ conjH ρ = ulift C(pointActSSet ρ) ≫ eta`, strictly.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
  MonoidalClosed

namespace StableAdams.AlgebraicPermutativeCategories

namespace PointsToEtaleType

open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.HoLim

/-- **The completion product pairing** (Bousfield–Kan I.7.2): the exact natural law required of the
completion. -/
structure ProductPairing (C : SSet.{u} ⥤ SSet.{u}) where
  /-- The pairing `C A ⊗ C B ⟶ C (A ⊗ B)`. -/
  pair : ∀ A B : SSet.{u}, C.obj A ⊗ C.obj B ⟶ C.obj (A ⊗ B)
  /-- Naturality in both variables. -/
  natural : ∀ {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B'),
    (C.map f ⊗ₘ C.map g) ≫ pair A' B' = pair A B ≫ C.map (f ⊗ₘ g)

/-- The product of lifted simplicial sets is the lift of the product. -/
noncomputable def liftTensor (A B : SSet.{u}) :
    SSet.uliftFunctor.{u + 1, u}.obj A ⊗ SSet.uliftFunctor.{u + 1, u}.obj B ⟶
      SSet.uliftFunctor.{u + 1, u}.obj (A ⊗ B) where
  app _ := TypeCat.ofHom fun p => ULift.up (p.1.down, p.2.down)
  naturality _ _ _ := rfl

@[reassoc]
lemma liftTensor_natural {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    (SSet.uliftFunctor.map f ⊗ₘ SSet.uliftFunctor.map g) ≫ liftTensor A' B' =
      liftTensor A B ≫ SSet.uliftFunctor.map (f ⊗ₘ g) :=
  rfl

variable {k : Type u} [Field k] [IsAlgClosed k] {Ω : Type u} [Field Ω] {C : SSet.{u} ⥤ SSet.{u}}
  (pp : ProductPairing C)

/-- The source `X(k)^_p`, lifted. -/
noncomputable abbrev srcC (C : SSet.{u} ⥤ SSet.{u}) (P : SSet.{u}) : SSet.{u + 1} :=
  SSet.uliftFunctor.{u + 1, u}.obj (C.obj P)

variable (Ω) in
/-- `K = ét_C(Spec k)`. -/
noncomputable abbrev Kt (k : Type u) [Field k] (C : SSet.{u} ⥤ SSet.{u}) : SSet.{u + 1} :=
  etC Ω C (constSpec k)

/-- **The completed pairing through the discrete scheme of points**, before `etMap (taut)`:
`K ⊗ ulift C(P) ⟶ ét_C(P_k)`. -/
noncomputable def pairDisc (P : SSet.{u}) : Kt Ω k C ⊗ srcC C P ⟶ etC Ω C (discreteSimplicial k P) :=
  ((etSpecIso (Ω := Ω) C).hom ⊗ₘ 𝟙 _) ≫ liftTensor _ _ ≫
    SSet.uliftFunctor.map (pp.pair (egal k Ω) P) ≫ (etDiscreteIso (Ω := Ω) C P).inv

variable (X : SimplicialObject Scheme.{u}) (π : X ⟶ (SimplicialObject.const Scheme.{u}).obj (Spec (.of k)))
  [∀ n, IsLocallyNoetherian (X.obj (op n))]

/-- **The raw comparison** `K ⊗ X(k)^_p ⟶ ét_C(X)` (the `K` variable kept). -/
noncomputable def etaRaw : Kt Ω k C ⊗ srcC C (complexPoints k X π) ⟶ etC Ω C X :=
  pairDisc (Ω := Ω) pp (complexPoints k X π) ≫ etMap C (taut X π)

/-- **The comparison `η : X(k)^_p ⟶ Ét_C(X) = Map(K, ét_C(X))`**, the mapping-space adjoint. -/
noncomputable def eta : srcC C (complexPoints k X π) ⟶ (ihom (Kt Ω k C)).obj (etC Ω C X) :=
  curry (etaRaw (Ω := Ω) pp X π)

/-! ### `pairDisc` is natural in maps of discrete simplicial schemes over `egal` -/

/-- **Naturality of the completed pairing** for maps `EGal ⊗ P ⟶ EGal ⊗ Q` of the form `e ⊗ g`
realised by a map of discrete simplicial schemes. -/
lemma pairDisc_natural {P Q : SSet.{u}} (χ : discreteSimplicial k P ⟶ discreteSimplicial k Q)
    (e : egal k Ω ⟶ egal k Ω) (g : P ⟶ Q) (hχ : discMap Ω χ = e ⊗ₘ g)
    (e' : Kt Ω k C ⟶ Kt Ω k C)
    (he : e' ≫ (etSpecIso (Ω := Ω) C).hom = (etSpecIso (Ω := Ω) C).hom ≫ SSet.uliftFunctor.map (C.map e)) :
    pairDisc (Ω := Ω) pp P ≫ etMap C χ =
      (e' ⊗ₘ SSet.uliftFunctor.map (C.map g)) ≫ pairDisc (Ω := Ω) pp Q := by
  have h1 : (etDiscreteIso (Ω := Ω) C P).inv ≫ etMap C χ =
      SSet.uliftFunctor.map (C.map (e ⊗ₘ g)) ≫ (etDiscreteIso (Ω := Ω) C Q).inv := by
    rw [etDiscreteIso_inv_natural, hχ]
  have h2 : SSet.uliftFunctor.map (pp.pair (egal k Ω) P) ≫ SSet.uliftFunctor.map (C.map (e ⊗ₘ g)) =
      SSet.uliftFunctor.map (C.map e ⊗ₘ C.map g) ≫ SSet.uliftFunctor.map (pp.pair (egal k Ω) Q) := by
    rw [← Functor.map_comp, ← Functor.map_comp, pp.natural]
  have h3 : liftTensor (C.obj (egal k Ω)) (C.obj P) ≫ SSet.uliftFunctor.map (C.map e ⊗ₘ C.map g) =
      (SSet.uliftFunctor.map (C.map e) ⊗ₘ SSet.uliftFunctor.map (C.map g)) ≫
        liftTensor (C.obj (egal k Ω)) (C.obj Q) := (liftTensor_natural _ _).symm
  have h4 : ((etSpecIso (Ω := Ω) C).hom ⊗ₘ 𝟙 (srcC C P)) ≫
      (SSet.uliftFunctor.map (C.map e) ⊗ₘ SSet.uliftFunctor.map (C.map g)) =
      (e' ⊗ₘ SSet.uliftFunctor.map (C.map g)) ≫ ((etSpecIso (Ω := Ω) C).hom ⊗ₘ 𝟙 (srcC C Q)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← he, Category.id_comp, Category.comp_id]
  simp only [pairDisc, Category.assoc]
  rw [h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4]

/-! ### Naturality in the simplicial scheme -/

section natural

variable {X} {Y : SimplicialObject Scheme.{u}} {π}
  {πY : Y ⟶ (SimplicialObject.const Scheme.{u}).obj (Spec (.of k))} [∀ n, IsLocallyNoetherian (Y.obj (op n))]

/-- The map of `k`-points induced by a map over `Spec k`. -/
noncomputable def pointsMap (φ : X ⟶ Y) (hφ : φ ≫ πY = π) : complexPoints k X π ⟶ complexPoints k Y πY where
  app n := TypeCat.ofHom fun s => ⟨s.1 ≫ φ.app n, by
    rw [Category.assoc, ← NatTrans.comp_app, hφ]; exact s.2⟩
  naturality _ _ α := by
    ext s
    exact Subtype.ext (by
      change (s.1 ≫ X.map α) ≫ φ.app _ = (s.1 ≫ φ.app _) ≫ Y.map α
      rw [Category.assoc, Category.assoc, φ.naturality])

lemma taut_natural (φ : X ⟶ Y) (hφ : φ ≫ πY = π) :
    Functor.whiskerRight (pointsMap φ hφ) (discreteFunctor k) ≫ taut Y πY = taut X π ≫ φ := by
  ext n : 2
  refine Sigma.hom_ext _ _ fun s => ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app]
  erw [ι_discreteFunctor_map_assoc, ι_taut, ι_taut_assoc]
  rfl

omit [IsAlgClosed k] in
/-- The tuple map of `D(g)` is `1 ⊗ g`. -/
lemma tupleMap_whiskerRight {P Q : SSet.{u}} (g : P ⟶ Q) :
    tupleMap k Ω (Functor.whiskerRight g (discreteFunctor k)) ≫ (tupleSSetIso Q).hom =
      (tupleSSetIso P).hom ≫ (𝟙 (egal k Ω) ⊗ₘ g) := by
  ext n a
  · apply Subtype.ext
    funext j
    exact ptSpec_comp_discreteFunctor_map _ _
  · exact ptIdx_comp_discreteFunctor_map _ _

omit [IsAlgClosed k] in
lemma discMap_whiskerRight {P Q : SSet.{u}} (g : P ⟶ Q) :
    discMap Ω (Functor.whiskerRight g (discreteFunctor k)) = 𝟙 (egal k Ω) ⊗ₘ g := by
  rw [discMap, tupleMap_whiskerRight, Iso.inv_hom_id_assoc]

/-- **Naturality of the raw comparison.** -/
theorem etaRaw_natural (φ : X ⟶ Y) (hφ : φ ≫ πY = π) :
    etaRaw (Ω := Ω) pp X π ≫ etMap C φ =
      (Kt Ω k C ◁ SSet.uliftFunctor.map (C.map (pointsMap φ hφ))) ≫ etaRaw (Ω := Ω) pp Y πY := by
  unfold etaRaw
  rw [Category.assoc, etMap_comp, ← taut_natural φ hφ, ← etMap_comp, ← Category.assoc,
    pairDisc_natural pp _ (𝟙 _) (pointsMap φ hφ) (discMap_whiskerRight _) (𝟙 _)
      (by rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id]),
    id_tensorHom, Category.assoc]

/-- **Naturality of `η`**: `η_X ≫ Map(K, ét_C φ) = ulift C(φ_*) ≫ η_Y`. -/
theorem eta_natural (φ : X ⟶ Y) (hφ : φ ≫ πY = π) :
    eta (Ω := Ω) pp X π ≫ (ihom (Kt Ω k C)).map (etMap C φ) =
      SSet.uliftFunctor.map (C.map (pointsMap φ hφ)) ≫ eta (Ω := Ω) pp Y πY := by
  unfold eta
  rw [← curry_natural_right, ← curry_natural_left, etaRaw_natural]

end natural

/-! ### The Galois equation -/

section galois

variable (XZ : SimplicialObject Scheme.{u}) [∀ n, IsLocallyNoetherian ((baseChange k XZ).obj (op n))]

lemma discMap_discAct (ρ : Gal k) :
    discMap Ω (discAct XZ ρ) = egalAct Ω ρ ⊗ₘ pointActSSet XZ ρ := by
  rw [discMap, tupleMap_discAct, Iso.inv_hom_id_assoc]

/-- **The raw comparison intertwines the semilinear actions**: `specH ρ` on `K`, the point action on
`X(k)` and `galH ρ` on `ét_C(X)`. -/
theorem etaRaw_galois (ρ : Gal k) :
    etaRaw (Ω := Ω) pp (baseChange k XZ) (baseChangeStr XZ) ≫ galH Ω C XZ ρ =
      (specH Ω C ρ ⊗ₘ SSet.uliftFunctor.map (C.map (pointActSSet XZ ρ))) ≫
        etaRaw (Ω := Ω) pp (baseChange k XZ) (baseChangeStr XZ) := by
  unfold etaRaw
  rw [galH, Category.assoc, etMap_comp, ← discAct_comp_taut, ← etMap_comp,
    ← Category.assoc, pairDisc_natural pp _ (egalAct Ω ρ) (pointActSSet XZ ρ) (discMap_discAct XZ ρ)
      (specH Ω C ρ) (specH_etSpecIso C ρ), Category.assoc]

/-- **The Galois equation `ρ ∘ η = η ∘ ρ⁻¹`**, strictly: conjugation on `Map(K, ét_C(X))` against the
point action. -/
theorem eta_galois (ρ : Gal k) :
    eta (Ω := Ω) pp (baseChange k XZ) (baseChangeStr XZ) ≫ conjH Ω C XZ ρ =
      SSet.uliftFunctor.map (C.map (pointActSSet XZ ρ)) ≫ eta (Ω := Ω) pp (baseChange k XZ) (baseChangeStr XZ) := by
  unfold eta
  rw [conjH, ← Category.assoc, curry_pre_app, ← curry_natural_right, ← curry_natural_left,
    Category.assoc, etaRaw_galois, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, specH_mul,
    inv_mul_cancel, specH_one, Category.id_comp, id_tensorHom]

end galois

end PointsToEtaleType

end StableAdams.AlgebraicPermutativeCategories
