module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.TruncatedFamily
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.Truncated
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.CechFamily
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyExtension
import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.TruncatedCoefficients
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy lifting for the hypercover-to-Čech comparison

Let `E` be a Kan complex that is `N`-coskeletal, and assume `TruncCechRefine Ω X N`. Write
`P R = π₀ W_R` and `Q R = π₀ Č(A₀ R)` for the rigid hypercover and restricted Čech types, and
`α R : P R ⟶ Q R` for the comparison.

**Theorem** (`absLift`). Let `K ⊆ L` be a subcomplex, `b : P R ⊗ L ⟶ E` and
`a : Q R ⊗ K ⟶ E` with `b|_K = α^* a`. Then after a refinement `h : R' ⟶ R` there are
`c : Q R' ⊗ L ⟶ E` with `c|_K = h^* a` and a homotopy `H : h^* b ⟶ α^* c` which is constant on
`K`.

Proof: choose a truncated map `ν : Č(A₀ T) ⟶ W_R` (truncated Čech refinement). Then `c₀ = ν^* b`.
On `K`, `c₀ = (α ν)^* a`, and the canonical Čech homotopy `α ν ≃ h^*` gives, by homotopy
extension, `c` with `c|_K = h^* a`. On the hypercover side, the homotopy `ν α ≃ h` after a further
refinement (`exists_homotopy_after_refinement`) and the homotopy `c₀ ≃ c` are composed by a
relative horn filling. On `K` the filling is the canonical Čech triangle (`famCech`), whose third
edge is constant, because all homotopies into a Čech nerve are determined by their endpoints
(`Fam_ext_cech`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace ColumnLift

open TruncComparison MapStar Families CechMapHomotopyTrunc KanLift

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}}

/-- The rigid hypercover type at `R`. -/
abbrev Pf (R : PointedRigidHypercover Ω X) : SSet.{u} := (hypPro Ω X).F.obj R
/-- The restricted Čech type at `R`. -/
abbrev Qf (R : PointedRigidHypercover Ω X) : SSet.{u} := (midPro Ω X).F.obj R
/-- The comparison at `R`. -/
abbrev αf (R : PointedRigidHypercover Ω X) : Pf R ⟶ Qf R :=
  (Functor.whiskerLeft (ObjectProperty.ι _) (RigidHypercover.toCech Ω X)).app R

variable [IsLocallyNoetherian X] [IsSepClosed Ω]
  (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω)) {N : ℕ}
  (hT : TruncCechRefine Ω X N)

lemma tr_αf (R : PointedRigidHypercover Ω X) :
    (SimplicialObject.truncation N).map (αf R) =
      piT ((SimplicialObject.truncation N).map R.obj.toCechOver) := rfl

lemma tr_Pmap {R R' : PointedRigidHypercover Ω X} (h : R' ⟶ R) :
    (SimplicialObject.truncation N).map ((hypPro Ω X).F.map h) =
      piT ((SimplicialObject.truncation N).map h.hom.f) := rfl

lemma tr_Qmap {R R' : PointedRigidHypercover Ω X} (h : R' ⟶ R) :
    (SimplicialObject.truncation N).map ((midPro Ω X).F.map h) =
      piT ((SimplicialObject.truncation N).map
        (cechOverHom (B := R.obj.A₀) (B' := R'.obj.A₀) ((RigidWithBase.cover₀P Ω X).map h))) := rfl

omit [IsLocallyNoetherian X] [IsSepClosed Ω] in
lemma starH_eq_starF {E A B K : SSet.{u}} [SimplicialObject.IsCoskeletal E N]
    {u₀ u₁ : (SimplicialObject.truncation N).obj A ⟶ (SimplicialObject.truncation N).obj B}
    (H : TPHomotopy u₀ u₁) (g : B ⊗ K ⟶ E) : starH H g = starF (T := Δ[1]) H.H g := rfl

include hΩ₀ hT in
/-- **Homotopy lifting for the comparison, relative to a subcomplex on which the data agree.** -/
theorem absLift {E : SSet.{u}} [KanComplex E] [SimplicialObject.IsCoskeletal E N] {L : SSet.{u}}
    (K : L.Subcomplex) (R : PointedRigidHypercover Ω X) (b : Pf R ⊗ L ⟶ E)
    (a : Qf R ⊗ (K : SSet.{u}) ⟶ E) (hab : (Pf R ◁ K.ι) ≫ b = (αf R ▷ (K : SSet.{u})) ≫ a) :
    ∃ (R' : PointedRigidHypercover Ω X) (h : R' ⟶ R) (c : Qf R' ⊗ L ⟶ E)
      (H : (Pf R' ⊗ L) ⊗ Δ[1] ⟶ E),
      (Qf R' ◁ K.ι) ≫ c = ((midPro Ω X).F.map h ▷ (K : SSet.{u})) ≫ a ∧
      ι₀ ≫ H = ((hypPro Ω X).F.map h ▷ L) ≫ b ∧
      ι₁ ≫ H = (αf R' ▷ L) ≫ c ∧
      ((Pf R' ◁ K.ι) ▷ Δ[1]) ≫ H = CartesianMonoidalCategory.fst _ _ ≫
        ((hypPro Ω X).F.map h ▷ (K : SSet.{u})) ≫ (Pf R ◁ K.ι) ≫ b := by
  -- the truncated Čech map
  let S := TruncComparison.cS hΩ₀ hT R
  let T := IsCofiltered.min R S
  let t₁ : T ⟶ R := IsCofiltered.minToLeft R S
  let t₂ : T ⟶ S := IsCofiltered.minToRight R S
  let νs : Ct (n := N) T.obj.A₀ ⟶ (SimplicialObject.truncation N).obj R.obj.W :=
    (SimplicialObject.truncation N).map (cechOverHom (B := S.obj.A₀) (B' := T.obj.A₀)
      ((RigidWithBase.cover₀P Ω X).map t₂)) ≫ TruncComparison.cE (TruncComparison.cA hΩ₀ hT R) ≫ TruncComparison.cg hΩ₀ hT R
  let ν : (SimplicialObject.truncation N).obj (Qf T) ⟶ (SimplicialObject.truncation N).obj (Pf R) :=
    piT νs
  let c₀ : Qf T ⊗ L ⟶ E := MapStar.star (A := Qf T) (B := Pf R) ν b
  -- the Čech homotopy and homotopy extension
  let tQ : Ct (n := N) T.obj.A₀ ⟶ Ct (n := N) R.obj.A₀ :=
    (SimplicialObject.truncation N).map (cechOverHom (B := R.obj.A₀) (B' := T.obj.A₀)
      ((RigidWithBase.cover₀P Ω X).map t₁))
  let Ks : TPHomotopy (νs ≫ (SimplicialObject.truncation N).map R.obj.toCechOver) tQ :=
    cechOverTrunc_homotopy (Arrow.mk R.obj.A₀.totalMap) _ _
  let G : (Qf T ⊗ (K : SSet.{u})) ⊗ Δ[1] ⟶ E := starH (A := Qf T) (B := Qf R) (Ks.map ρ) a
  have hF : ν ≫ (SimplicialObject.truncation N).map (αf R) =
      Functor.whiskerRight (νs ≫ (SimplicialObject.truncation N).map R.obj.toCechOver) ρ := by
    rw [tr_αf]
    exact (Functor.whiskerRight_comp νs ((SimplicialObject.truncation N).map R.obj.toCechOver) ρ).symm
  have hG0 : ι₀ ≫ G = (Qf T ◁ K.ι) ≫ c₀ := by
    have e1 : ι₀ ≫ G = MapStar.star (A := Qf T) (B := Qf R) (Functor.whiskerRight
        (νs ≫ (SimplicialObject.truncation N).map R.obj.toCechOver) ρ) a :=
      ι₀_starH (A := Qf T) (B := Qf R) (Ks.map ρ) a
    have e2 : (Qf T ◁ K.ι) ≫ c₀ = MapStar.star (A := Qf T) (B := Pf R) ν ((Pf R ◁ K.ι) ≫ b) :=
      whisker_star (A := Qf T) (B := Pf R) ν K.ι b
    have e3 : (αf R ▷ (K : SSet.{u})) ≫ a =
        MapStar.star (N := N) ((SimplicialObject.truncation N).map (αf R)) a :=
      (star_tr (N := N) (αf R) a).symm
    rw [e1, e2, hab, e3, ← star_comp, hF]
  have hG1 : ι₁ ≫ G = ((midPro Ω X).F.map t₁ ▷ (K : SSet.{u})) ≫ a := by
    have e1 : ι₁ ≫ G = MapStar.star (A := Qf T) (B := Qf R) (Functor.whiskerRight tQ ρ) a :=
      ι₁_starH (A := Qf T) (B := Qf R) (Ks.map ρ) a
    rw [e1, ← star_tr (N := N)]
    rfl
  obtain ⟨L₁, hL0, hLK⟩ := hep_mono (Qf T ◁ K.ι) c₀ G hG0
  let c : Qf T ⊗ L ⟶ E := ι₁ ≫ L₁
  have hcK : (Qf T ◁ K.ι) ≫ c = ((midPro Ω X).F.map t₁ ▷ (K : SSet.{u})) ≫ a := by
    rw [← hG1, ← hLK, ← Category.assoc, ← ι₁_comp, Category.assoc]
  -- the hypercover side: refinement and homotopy
  let u₁ : (SimplicialObject.truncation N).obj T.obj.W ⟶ (SimplicialObject.truncation N).obj R.obj.W :=
    (SimplicialObject.truncation N).map t₁.hom.f
  let u₂ : (SimplicialObject.truncation N).obj T.obj.W ⟶ (SimplicialObject.truncation N).obj R.obj.W :=
    (SimplicialObject.truncation N).map T.obj.toCechOver ≫ νs
  have hK := isPHyper_cosk (R.obj.isPHyper hΩ₀) N
  have := etale_zero_of_isPHyper hK
  have := surjective_zero_of_isPHyper hK
  have : ∀ m, Etale (matchingHom ((SimplicialObject.cosk N).obj R.obj.W) m) := fun m => (hK.2 m).1
  have : ∀ m, Surjective (matchingHom ((SimplicialObject.cosk N).obj R.obj.W) m) :=
    fun m => (hK.2 m).2
  obtain ⟨T', h, hT', ⟨Hs⟩⟩ := RigidHypercover.exists_homotopy_after_refinement hΩ₀ T.property
    ((SimplicialObject.cosk N).obj R.obj.W) (tilde u₁) (tilde u₂)
  let R' : PointedRigidHypercover Ω X := ⟨T', hT'⟩
  let h' : R' ⟶ T := ObjectProperty.homMk h
  let Ms := (PHomotopy.trunc N Hs).postcomp (ε R.obj.W)
  have hMs0 : (SimplicialObject.truncation N).map (h.f ≫ tilde u₁) ≫ ε R.obj.W =
      (SimplicialObject.truncation N).map h.f ≫ u₁ := by
    rw [Functor.map_comp, Category.assoc, tilde_counit]
  have hMs1 : (SimplicialObject.truncation N).map (h.f ≫ tilde u₂) ≫ ε R.obj.W =
      (SimplicialObject.truncation N).map h.f ≫ u₂ := by
    rw [Functor.map_comp, Category.assoc, tilde_counit]
  let e01 : (Pf R' ⊗ L) ⊗ Δ[1] ⟶ E := starH (A := Pf R') (B := Pf R) (Ms.map ρ) b
  let w : Pf R' ⟶ Qf T := (hypPro Ω X).F.map h' ≫ αf T
  have htw : (SimplicialObject.truncation N).map w = Functor.whiskerRight
      ((SimplicialObject.truncation N).map h.f ≫ (SimplicialObject.truncation N).map T.obj.toCechOver) ρ := by
    rw [Functor.map_comp, tr_Pmap, tr_αf]
    exact (Functor.whiskerRight_comp _ _ _).symm
  have hE0 : ι₀ ≫ e01 = ((hypPro Ω X).F.map (h' ≫ t₁) ▷ L) ≫ b := by
    have e1 : ι₀ ≫ e01 = MapStar.star (A := Pf R') (B := Pf R) (Functor.whiskerRight
        ((SimplicialObject.truncation N).map (h.f ≫ tilde u₁) ≫ ε R.obj.W) ρ) b :=
      ι₀_starH (A := Pf R') (B := Pf R) (Ms.map ρ) b
    rw [e1, hMs0, ← star_tr (N := N), tr_Pmap]
    congr 1
  have hE1 : ι₁ ≫ e01 = (w ▷ L) ≫ c₀ := by
    have e1 : ι₁ ≫ e01 = MapStar.star (A := Pf R') (B := Pf R) (Functor.whiskerRight
        ((SimplicialObject.truncation N).map (h.f ≫ tilde u₂) ≫ ε R.obj.W) ρ) b :=
      ι₁_starH (A := Pf R') (B := Pf R) (Ms.map ρ) b
    have key : (Functor.whiskerRight ((SimplicialObject.truncation N).map h.f ≫ u₂) ρ :
        (SimplicialObject.truncation N).obj (Pf R') ⟶ (SimplicialObject.truncation N).obj (Pf R)) =
        (SimplicialObject.truncation N).map w ≫ ν := by
      rw [htw]
      change _ = Functor.whiskerRight _ ρ ≫ Functor.whiskerRight νs ρ
      rw [← Functor.whiskerRight_comp, Category.assoc]
    rw [e1, hMs1]
    calc MapStar.star (A := Pf R') (B := Pf R)
          (Functor.whiskerRight ((SimplicialObject.truncation N).map h.f ≫ u₂) ρ) b
        = MapStar.star (A := Pf R') (B := Pf R) ((SimplicialObject.truncation N).map w ≫ ν) b :=
          congrArg (fun u => MapStar.star (A := Pf R') (B := Pf R) u b) key
      _ = MapStar.star (N := N) ((SimplicialObject.truncation N).map w)
            (MapStar.star (A := Qf T) (B := Pf R) ν b) := star_comp _ _ _
      _ = (w ▷ L) ≫ c₀ := star_tr _ _
  let e12 : (Pf R' ⊗ L) ⊗ Δ[1] ⟶ E := ((w ▷ L) ▷ Δ[1]) ≫ L₁
  have he : ι₁ ≫ e01 = ι₀ ≫ e12 := by
    rw [hE1]
    change _ = ι₀ ≫ ((w ▷ L) ▷ Δ[1]) ≫ L₁
    rw [← Category.assoc, ι₀_comp, Category.assoc, hL0]
  -- the canonical Čech triangle
  let v₀ : (SimplicialObject.truncation N).obj R'.obj.W ⟶ Ct (n := N) R.obj.A₀ :=
    (SimplicialObject.truncation N).map (h.f ≫ t₁.hom.f) ≫
      (SimplicialObject.truncation N).map R.obj.toCechOver
  let v₁ : (SimplicialObject.truncation N).obj R'.obj.W ⟶ Ct (n := N) R.obj.A₀ :=
    (SimplicialObject.truncation N).map h.f ≫ (SimplicialObject.truncation N).map T.obj.toCechOver ≫
      νs ≫ (SimplicialObject.truncation N).map R.obj.toCechOver
  let v₂ : (SimplicialObject.truncation N).obj R'.obj.W ⟶ Ct (n := N) R.obj.A₀ :=
    (SimplicialObject.truncation N).map h.f ≫ (SimplicialObject.truncation N).map T.obj.toCechOver ≫ tQ
  have hv : v₂ = v₀ := by
    change _ = (SimplicialObject.truncation N).map (h.f ≫ t₁.hom.f ≫ R.obj.toCechOver)
    rw [TruncComparisonG.toCechOver_naturality t₁.hom, Functor.map_comp, Functor.map_comp]
    rfl
  let Θs := famCech (Arrow.mk R.obj.A₀.totalMap) (k := 2) ![v₀, v₁, v₂]
  let Θa : (Pf R' ⊗ (K : SSet.{u})) ⊗ Δ[2] ⟶ E :=
    starF (A := Pf R') (B := Qf R) (Fam.map Θs ρ) a
  have hr2 : Θs.restr (SSet.stdSimplex.δ (2 : Fin 3)) =
      famCech (Arrow.mk R.obj.A₀.totalMap) (k := 1) ![v₀, v₁] := by
    refine (famCech_restr (Arrow.mk R.obj.A₀.totalMap) ![v₀, v₁, v₂]
      (SimplexCategory.δ (2 : Fin 3))).trans ?_
    congr 1
    funext j
    fin_cases j <;> rfl
  have hr0 : Θs.restr (SSet.stdSimplex.δ (0 : Fin 3)) =
      famCech (Arrow.mk R.obj.A₀.totalMap) (k := 1) ![v₁, v₂] := by
    refine (famCech_restr (Arrow.mk R.obj.A₀.totalMap) ![v₀, v₁, v₂]
      (SimplexCategory.δ (0 : Fin 3))).trans ?_
    congr 1
  have hr1 : Θs.restr (SSet.stdSimplex.δ (1 : Fin 3)) = Fam.const v₀ Δ[1] := by
    refine (famCech_restr (Arrow.mk R.obj.A₀.totalMap) ![v₀, v₁, v₂]
      (SimplexCategory.δ (1 : Fin 3))).trans ?_
    refine famCech_const (Arrow.mk R.obj.A₀.totalMap) v₀ _ fun j => ?_
    fin_cases j
    · rfl
    · exact hv
  have hedge2 : Fam.map (famCech (Arrow.mk R.obj.A₀.totalMap) (k := 1) ![v₀, v₁]) ρ =
      Fam.postcomp (T := Δ[1]) (Ms.map ρ).H ((SimplicialObject.truncation N).map (αf R)) := by
    have A1 := TPHomotopy_H_eq_famCech (Arrow.mk R.obj.A₀.totalMap)
      (Ms.postcomp ((SimplicialObject.truncation N).map R.obj.toCechOver))
    have A2 : (![((SimplicialObject.truncation N).map (h.f ≫ tilde u₁) ≫ ε R.obj.W) ≫
          (SimplicialObject.truncation N).map R.obj.toCechOver,
        ((SimplicialObject.truncation N).map (h.f ≫ tilde u₂) ≫ ε R.obj.W) ≫
          (SimplicialObject.truncation N).map R.obj.toCechOver] :
          Fin 2 → ((SimplicialObject.truncation N).obj R'.obj.W ⟶ Ct (n := N) R.obj.A₀)) =
        ![v₀, v₁] := by
      funext j
      fin_cases j
      · change _ = (SimplicialObject.truncation N).map (h.f ≫ t₁.hom.f) ≫ _
        rw [hMs0, Functor.map_comp]
        rfl
      · change _ = (SimplicialObject.truncation N).map h.f ≫ _
        rw [hMs1]
        simp only [u₂, Category.assoc]
        rfl
    have B := Fam.map_postcomp (T := Δ[1]) Ms.H
      ((SimplicialObject.truncation N).map R.obj.toCechOver) ρ
    have C : (Ms.postcomp ((SimplicialObject.truncation N).map R.obj.toCechOver)).H =
        famCech (Arrow.mk R.obj.A₀.totalMap) (k := 1) ![v₀, v₁] := A1.trans (by rw [A2])
    rw [← C]
    exact B
  have hedge0 : Fam.map (famCech (Arrow.mk R.obj.A₀.totalMap) (k := 1) ![v₁, v₂]) ρ =
      Fam.precomp (T := Δ[1]) (Ks.map ρ).H ((SimplicialObject.truncation N).map w) := by
    have A1 := TPHomotopy_H_eq_famCech (Arrow.mk R.obj.A₀.totalMap)
      (Ks.precomp ((SimplicialObject.truncation N).map h.f ≫
        (SimplicialObject.truncation N).map T.obj.toCechOver))
    have A2 : (![((SimplicialObject.truncation N).map h.f ≫
          (SimplicialObject.truncation N).map T.obj.toCechOver) ≫
            (νs ≫ (SimplicialObject.truncation N).map R.obj.toCechOver),
        ((SimplicialObject.truncation N).map h.f ≫
          (SimplicialObject.truncation N).map T.obj.toCechOver) ≫ tQ] :
          Fin 2 → ((SimplicialObject.truncation N).obj R'.obj.W ⟶ Ct (n := N) R.obj.A₀)) =
        ![v₁, v₂] := by
      funext j
      fin_cases j
      · simp only [v₁, Category.assoc]
        try rfl
      · simp only [v₂, Category.assoc]
        try rfl
    have B := Fam.map_precomp (T := Δ[1]) Ks.H ((SimplicialObject.truncation N).map h.f ≫
      (SimplicialObject.truncation N).map T.obj.toCechOver) ρ
    have C : (Ks.precomp ((SimplicialObject.truncation N).map h.f ≫
        (SimplicialObject.truncation N).map T.obj.toCechOver)).H =
        famCech (Arrow.mk R.obj.A₀.totalMap) (k := 1) ![v₁, v₂] := A1.trans (by rw [A2])
    rw [← C, htw]
    exact B
  -- the two faces of the triangle
  have hΘ₂ : ((Pf R' ⊗ (K : SSet.{u})) ◁ SSet.stdSimplex.δ (2 : Fin 3)) ≫ Θa =
      ((Pf R' ◁ K.ι) ▷ Δ[1]) ≫ e01 := by
    have e1 : ((Pf R' ⊗ (K : SSet.{u})) ◁ SSet.stdSimplex.δ (2 : Fin 3)) ≫ Θa =
        starF (A := Pf R') (B := Qf R) (Fam.map (Θs.restr (SSet.stdSimplex.δ (2 : Fin 3))) ρ) a :=
      starF_restr (A := Pf R') (B := Qf R) (Fam.map Θs ρ) _ a
    have e2 : ((Pf R' ◁ K.ι) ▷ Δ[1]) ≫ e01 =
        starH (A := Pf R') (B := Pf R) (Ms.map ρ) ((Pf R ◁ K.ι) ≫ b) :=
      whisker_starH (A := Pf R') (B := Pf R) (Ms.map ρ) K.ι b
    rw [e1, e2, hr2, hedge2, hab]
    exact (starF_postcomp (A := Pf R') (B := Pf R) (C := Qf R) (Ms.map ρ).H
      ((SimplicialObject.truncation N).map (αf R)) a).trans
      (congrArg (starF (A := Pf R') (B := Pf R) (Ms.map ρ).H) (star_tr (N := N) (αf R) a))
  have hΘ₀ : ((Pf R' ⊗ (K : SSet.{u})) ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ Θa =
      ((Pf R' ◁ K.ι) ▷ Δ[1]) ≫ e12 := by
    have e1 : ((Pf R' ⊗ (K : SSet.{u})) ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ Θa =
        starF (A := Pf R') (B := Qf R) (Fam.map (Θs.restr (SSet.stdSimplex.δ (0 : Fin 3))) ρ) a :=
      starF_restr (A := Pf R') (B := Qf R) (Fam.map Θs ρ) _ a
    have e2 : ((Pf R' ◁ K.ι) ▷ Δ[1]) ≫ e12 = ((w ▷ (K : SSet.{u})) ▷ Δ[1]) ≫ G := by
      change _ ≫ ((w ▷ L) ▷ Δ[1]) ≫ L₁ = _
      rw [← hLK, ← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight,
        whisker_exchange]
    have e3 : ((w ▷ (K : SSet.{u})) ▷ Δ[1]) ≫ G =
        starF (A := Pf R') (B := Qf R) (Fam.precomp (T := Δ[1]) (Ks.map ρ).H
          ((SimplicialObject.truncation N).map w)) a :=
      whiskerRight_starF (A := Qf T) (B := Qf R) w (Ks.map ρ).H a
    rw [e1, e2, e3, hr0, hedge0]
    rfl
  obtain ⟨e02, h02a, h02b, h02c⟩ := horn_mono (Pf R' ◁ K.ι) e01 e12 he Θa hΘ₂ hΘ₀
  have hδ1 : ((Pf R' ⊗ (K : SSet.{u})) ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫ Θa =
      CartesianMonoidalCategory.fst _ _ ≫ ((hypPro Ω X).F.map (h' ≫ t₁) ▷ (K : SSet.{u})) ≫
        (Pf R ◁ K.ι) ≫ b := by
    have e1 : ((Pf R' ⊗ (K : SSet.{u})) ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫ Θa =
        starF (A := Pf R') (B := Qf R) (Fam.map (Θs.restr (SSet.stdSimplex.δ (1 : Fin 3))) ρ) a :=
      starF_restr (A := Pf R') (B := Qf R) (Fam.map Θs ρ) _ a
    have e2 : (Functor.whiskerRight v₀ ρ : (SimplicialObject.truncation N).obj (Pf R') ⟶
        (SimplicialObject.truncation N).obj (Qf R)) =
        (SimplicialObject.truncation N).map ((hypPro Ω X).F.map (h' ≫ t₁)) ≫
          (SimplicialObject.truncation N).map (αf R) := by
      rw [tr_Pmap, tr_αf]
      exact Functor.whiskerRight_comp _ _ _
    rw [e1, hr1, Fam.const_map]
    refine (starF_const (A := Pf R') (B := Qf R) (Functor.whiskerRight v₀ ρ) a).trans ?_
    congr 1
    refine (congrArg (fun u => MapStar.star (A := Pf R') (B := Qf R) u a) e2).trans ?_
    refine (star_comp _ _ _).trans ?_
    rw [star_tr, star_tr, ← hab]
  refine ⟨R', h' ≫ t₁, ((midPro Ω X).F.map h' ▷ L) ≫ c, e02, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, whisker_exchange, Category.assoc, hcK, ← Category.assoc,
      ← comp_whiskerRight, ← Functor.map_comp]
  · rw [h02a, hE0]
  · rw [h02b]
    change ι₁ ≫ ((w ▷ L) ▷ Δ[1]) ≫ L₁ = _
    have hw : w = αf R' ≫ (midPro Ω X).F.map h' :=
      (Functor.whiskerLeft (ObjectProperty.ι _) (RigidHypercover.toCech Ω X)).naturality h'
    rw [← Category.assoc, ι₁_comp, Category.assoc, hw, comp_whiskerRight, Category.assoc]
  · rw [h02c, hδ1]

omit [IsLocallyNoetherian X] [IsSepClosed Ω] in
lemma whisker_δσ_id {Z E : SSet.{u}} (F : Z ⊗ Δ[1] ⟶ E) (i : Fin 3) (hi : i = 1 ∨ i = 2) :
    (Z ◁ SSet.stdSimplex.δ i) ≫ (Z ◁ SSet.stdSimplex.σ (1 : Fin 2)) ≫ F = F := by
  have e : SSet.stdSimplex.δ i ≫ SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
    change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = 𝟙 _
    rw [← Functor.map_comp, ← SSet.stdSimplex.map_id]
    congr 1
    rcases hi with rfl | rfl
    · exact SimplexCategory.δ_comp_σ_self
    · exact SimplexCategory.δ_comp_σ_succ
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

omit [IsLocallyNoetherian X] [IsSepClosed Ω] in
lemma whisker_δ₀σ {Z E : SSet.{u}} (F : Z ⊗ Δ[1] ⟶ E) :
    (Z ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ (Z ◁ SSet.stdSimplex.σ (1 : Fin 2)) ≫ F =
      CartesianMonoidalCategory.fst Z Δ[1] ≫ ι₁ ≫ F := by
  have e0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
      SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
    change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact SimplexCategory.δ_comp_σ_of_le (i := 0) (j := 0) le_rfl
  have e1 : (Z ◁ SSet.stdSimplex.σ (0 : Fin 1)) = CartesianMonoidalCategory.fst Z Δ[1] ≫ KanLift.toZ0 Z :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have e : (Z ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ (Z ◁ SSet.stdSimplex.σ (1 : Fin 2)) =
      CartesianMonoidalCategory.fst Z Δ[1] ≫ ι₁ := by
    rw [← MonoidalCategory.whiskerLeft_comp, e0, MonoidalCategory.whiskerLeft_comp, e1,
      KanLift.ι₁_eq, Category.assoc]
  rw [← Category.assoc, e, Category.assoc]

include hΩ₀ hT in
/-- **Relative homotopy lifting for the comparison.** Given `b : P R ⊗ L ⟶ E`,
`a : Q R ⊗ K ⟶ E` and a homotopy `HK : b|_K ⟶ α^* a`, after a refinement `h : R' ⟶ R` there are
`c : Q R' ⊗ L ⟶ E` with `c|_K = h^* a` and a homotopy `H : h^* b ⟶ α^* c` with `H|_K = h^* HK`. -/
theorem relLift {E : SSet.{u}} [KanComplex E] [SimplicialObject.IsCoskeletal E N] {L : SSet.{u}}
    (K : L.Subcomplex) (R : PointedRigidHypercover Ω X) (b : Pf R ⊗ L ⟶ E)
    (a : Qf R ⊗ (K : SSet.{u}) ⟶ E) (HK : (Pf R ⊗ (K : SSet.{u})) ⊗ Δ[1] ⟶ E)
    (h0 : ι₀ ≫ HK = (Pf R ◁ K.ι) ≫ b) (h1 : ι₁ ≫ HK = (αf R ▷ (K : SSet.{u})) ≫ a) :
    ∃ (R' : PointedRigidHypercover Ω X) (h : R' ⟶ R) (c : Qf R' ⊗ L ⟶ E)
      (H : (Pf R' ⊗ L) ⊗ Δ[1] ⟶ E),
      (Qf R' ◁ K.ι) ≫ c = ((midPro Ω X).F.map h ▷ (K : SSet.{u})) ≫ a ∧
      ι₀ ≫ H = ((hypPro Ω X).F.map h ▷ L) ≫ b ∧
      ι₁ ≫ H = (αf R' ▷ L) ≫ c ∧
      ((Pf R' ◁ K.ι) ▷ Δ[1]) ≫ H = (((hypPro Ω X).F.map h ▷ (K : SSet.{u})) ▷ Δ[1]) ≫ HK := by
  obtain ⟨H₁, hH₁0, hH₁K⟩ := hep_mono (Pf R ◁ K.ι) b HK h0
  have hb₁ : (Pf R ◁ K.ι) ≫ (ι₁ ≫ H₁) = (αf R ▷ (K : SSet.{u})) ≫ a := by
    rw [← Category.assoc, ← ι₁_comp, Category.assoc, hH₁K, h1]
  obtain ⟨R', h, c, H₂, hc, hH₂0, hH₂1, hH₂K⟩ := absLift hΩ₀ hT K R (ι₁ ≫ H₁) a hb₁
  let p := (hypPro Ω X).F.map h
  let e01 : (Pf R' ⊗ L) ⊗ Δ[1] ⟶ E := ((p ▷ L) ▷ Δ[1]) ≫ H₁
  let Θ : (Pf R' ⊗ (K : SSet.{u})) ⊗ Δ[2] ⟶ E :=
    ((Pf R' ⊗ (K : SSet.{u})) ◁ SSet.stdSimplex.σ (1 : Fin 2)) ≫ ((p ▷ (K : SSet.{u})) ▷ Δ[1]) ≫ HK
  have he : ι₁ ≫ e01 = ι₀ ≫ H₂ := by
    rw [hH₂0]
    change ι₁ ≫ ((p ▷ L) ▷ Δ[1]) ≫ H₁ = _
    rw [← Category.assoc, ι₁_comp, Category.assoc]
  have hΘ₂ : ((Pf R' ⊗ (K : SSet.{u})) ◁ SSet.stdSimplex.δ (2 : Fin 3)) ≫ Θ =
      ((Pf R' ◁ K.ι) ▷ Δ[1]) ≫ e01 := by
    change _ ≫ (_ ◁ SSet.stdSimplex.σ (1 : Fin 2)) ≫ _ = _
    rw [whisker_δσ_id _ _ (Or.inr rfl)]
    change _ = _ ≫ ((p ▷ L) ▷ Δ[1]) ≫ H₁
    rw [← Category.assoc, ← comp_whiskerRight, whisker_exchange, comp_whiskerRight,
      Category.assoc, hH₁K]
  have hΘ₀ : ((Pf R' ⊗ (K : SSet.{u})) ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ Θ =
      ((Pf R' ◁ K.ι) ▷ Δ[1]) ≫ H₂ := by
    change _ ≫ (_ ◁ SSet.stdSimplex.σ (1 : Fin 2)) ≫ _ = _
    rw [whisker_δ₀σ, hH₂K, ι₁_comp_assoc, h1, ← hb₁]
  obtain ⟨H, hH0, hH1, hHK⟩ := horn_mono (Pf R' ◁ K.ι) e01 H₂ he Θ hΘ₂ hΘ₀
  refine ⟨R', h, c, H, hc, ?_, ?_, ?_⟩
  · rw [hH0]
    change ι₀ ≫ ((p ▷ L) ▷ Δ[1]) ≫ H₁ = _
    rw [← Category.assoc, ι₀_comp, Category.assoc, hH₁0]
  · rw [hH1, hH₂1]
  · rw [hHK]
    change _ ≫ (_ ◁ SSet.stdSimplex.σ (1 : Fin 2)) ≫ _ = _
    rw [whisker_δσ_id _ _ (Or.inl rfl)]

end ColumnLift

end StableAdams.EtaleHomotopyType
