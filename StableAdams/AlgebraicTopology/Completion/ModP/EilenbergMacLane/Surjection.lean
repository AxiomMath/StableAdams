module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Integers
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ContractibleTotalSpace
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ResolutionOfSurjection
import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.Surjection
import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.StableRange
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `PCAll` along a surjection of concentrated simplicial modules

For a degreewise surjective map `q : E ⟶ G` of simplicial modules with kernel `K`, all three with
Moore homology concentrated in one degree `m ≥ 1`, `PCAll` for `E` and `K` gives `PCAll` for `G`:

* in degree `m`, `π_m(U G)` is the cokernel of `π_m(U K) ⟶ π_m(U E)`, and likewise after
  completion (the principal fibre comparison `fibComp`), so `Zp.isZpComp_coker` applies;
* in degree `m + 1`, the completed fibre inclusion is injective on `π_m` by flatness of `ℤ_p`
  (`Zp.injective_of_isZpComp`), so `π_{m+1}((U G)^∧_p) = 0`;
* below `m` the completion preserves connectivity, and above `m + 1` everything vanishes.

Main result: **`PCAll.of_surj`**.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra TensorProduct

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
  StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence SSet.modelCategoryQuillen
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

local notation "UU" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### Algebra -/

namespace Zp

variable {p : ℕ} [hp : Fact p.Prime]

/-- A `p`-adic completion map with trivial source has trivial target. -/
lemma subsingleton_of_isZpComp {A H : Type*} [AddCommGroup A] [AddCommGroup H] [Subsingleton A]
    {f : A →+ H} (h : IsZpComp p f) : Subsingleton H := by
  obtain ⟨v, -⟩ := h
  have hs : ∀ t : A ⊗[ℤ] ℤ_[p], t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a z => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun a b => v.symm.injective ((hs _).trans (hs _).symm)⟩

/-- **Injectivity through `p`-adic completion maps** (flatness of `ℤ_p`). -/
theorem injective_of_isZpComp {A₁ A₂ H₁ H₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup H₁] [AddCommGroup H₂] (α : A₁ →+ A₂) (hα : Function.Injective α)
    (α' : H₁ →+ H₂) (f₁ : A₁ →+ H₁) (f₂ : A₂ →+ H₂) (h : ∀ a, f₂ (α a) = α' (f₁ a))
    (hf₁ : IsZpComp p f₁) (hf₂ : IsZpComp p f₂) (hsep : PSep (p := p) H₂) :
    Function.Injective α' := by
  obtain ⟨v₁, hv₁⟩ := hf₁
  obtain ⟨v₂, hv₂⟩ := hf₂
  let αT := LinearMap.rTensor ℤ_[p] α.toIntLinearMap
  have hαT : Function.Injective αT :=
    Module.Flat.rTensor_preserves_injective_linearMap α.toIntLinearMap hα
  have hcomm : v₂.toAddMonoidHom.comp αT.toAddMonoidHom = α'.comp v₁.toAddMonoidHom :=
    tensor_hom_ext_padic hsep _ _ fun a => by
      change v₂ (αT (a ⊗ₜ 1)) = α' (v₁ (a ⊗ₜ 1))
      rw [LinearMap.rTensor_tmul, hv₁]
      exact (hv₂ _).trans (h a)
  intro x y hxy
  obtain ⟨s, rfl⟩ := v₁.surjective x
  obtain ⟨t, rfl⟩ := v₁.surjective y
  have e1 : v₂ (αT s) = α' (v₁ s) := congrArg (fun φ => φ s) hcomm
  have e2 : v₂ (αT t) = α' (v₁ t) := congrArg (fun φ => φ t) hcomm
  rw [← e1, ← e2] at hxy
  exact congrArg v₁ (hαT (v₂.injective hxy))

end Zp

/-! ### The principal structure of a surjection -/

section Surj

variable {S : Type u} [CommRing S] {E G : SimplicialObject (ModuleCat.{u} S)} (q : E ⟶ G)

lemma fibInclAct_surjAct : fibInclAct (surjAct q) = Umap (kerι q) := by
  ext n ω
  change ((SSet.const (zeroV E) : UU (kerObj q) ⟶ UU E).app n ω : E.obj n) + ω.1 = ω.1
  rw [const_zeroV_app, zero_add]

lemma fibInclLift_ι_surjAct :
    fibInclLift (surjAct q) ≫ (fibre (Umap q) ((Umap q).app _ (zeroV E))).ι = Umap (kerι q) :=
  (liftFibre_ι _ _ _).trans (fibInclAct_surjAct q)

end Surj

/-! ### The completed fibre inclusion -/

section FibComp

variable (p : ℕ) [hp : Fact p.Prime] {E B Ω : SSet.{u}} (q : E ⟶ B) (e₀ : E _⦋0⦌) {ω₀ : Ω _⦋0⦌}
  (P : PrincipalAct q e₀ Ω ω₀)

/-- `fibComp ≫ ι = F (fibre inclusion)`. -/
lemma fibComp_ι_gen : fibComp (F := Fp.{u} p) q e₀ P ≫
    (fibre (resQTot (F := Fp.{u} p) q e₀) ((resQTot (F := Fp.{u} p) q e₀).app _
      ((unitAff (Fp.{u} p) E : E ⟶ Tot.obj (RCech (Fp.{u} p) 0 (Eov q e₀)).Z).app _ e₀))).ι =
      (Cp.{u} p).map (fibInclAct P) := by
  have h2 : Tot.map (fibInclRes (R := Fp.{u} p) P).φ ≫
      Tot.map (PtLin.subInc (resQ (Fp.{u} p) q e₀).kerFam) =
      Tot.map (subIncLin (PtLin.topSubFam (resPt (R := Fp.{u} p) Ω ω₀))).φ ≫
        Tot.map (resHom (R := Fp.{u} p) (y₀ := e₀) (fibInclAct P) (fibIncl_pt _)).φ :=
    (Tot.map_comp _ _).symm.trans ((congrArg Tot.map (fibInclRes_inc (R := Fp.{u} p) P)).trans
      (Tot.map_comp _ _))
  rw [fibComp_ι, h2]
  exact (IsIso.inv_hom_id_assoc _ _).trans rfl

end FibComp

/-! ### Small facts -/

/-! ### The four degrees -/

/-- `π_{d+1}((U E)^∧_p)` is `p`-adically separated. -/
def SepAt (p : ℕ) [Fact p.Prime] {S : Type u} [CommRing S] (E : SimplicialObject (ModuleCat.{u} S))
    (d : ℕ) : Prop :=
  letI := commGroupOf ((Cp.{u} p).obj (UU E)) (vC p _ (zeroV E)) d
    (mul_comm_π_completion (Fp.{u} p) E d)
  Zp.PSep (p := p) (Additive (KanCx.π ((Cp.{u} p).obj (UU E)) (d + 1) (vC p _ (zeroV E))))

section Main

variable (p : ℕ) [hp : Fact p.Prime] {S : Type u} [CommRing S]
  {E G : SimplicialObject (ModuleCat.{u} S)} (q : E ⟶ G)
  (hq : ∀ n, Function.Surjective (q.app n).hom) (d : ℕ)
  (hE : ∀ j ≠ d + 1, Subsingleton ((moore E).homology j))
  (hG : ∀ j ≠ d + 1, Subsingleton ((moore G).homology j))
  (hK : ∀ j ≠ d + 1, Subsingleton ((moore (kerObj q)).homology j))

include hE in
omit hp in
lemma conc_π {j : ℕ} (hj : j ≠ d) (x : (UU E) _⦋0⦌) : Subsingleton (KanCx.π (UU E) (j + 1) x) :=
  subsingleton_π_U_of E j (hE (j + 1) (by omega)) x

omit hp in
lemma conc_π₀ {X : SimplicialObject (ModuleCat.{u} S)} (h : Subsingleton ((moore X).homology 0)) :
    Subsingleton (UU X).π₀ :=
  (piZeroEquiv X).subsingleton

/-- `PCAll` gives trivial completed homotopy where the homotopy is trivial. -/
lemma subsingleton_πC_of_pcAll {X : SimplicialObject (ModuleCat.{u} S)} (h : PCAll p X) (j : ℕ)
    (hX : Subsingleton (KanCx.π (UU X) (j + 1) (zeroV X))) :
    Subsingleton (KanCx.π ((Cp.{u} p).obj (UU X)) (j + 1) (vC p _ (zeroV X))) := by
  let _ := commGroupOf (UU X) (zeroV X) j (mul_comm_π_U X j (zeroV X))
  let _ := commGroupOf ((Cp.{u} p).obj (UU X)) _ j (mul_comm_π_completion (Fp.{u} p) X j)
  have : Subsingleton (Additive (KanCx.π (UU X) (j + 1) (zeroV X))) := hX
  have h2 := Zp.subsingleton_of_isZpComp (h j)
  exact h2

include hG in
/-- **Below the degree.** -/
theorem pcAt_surj_low (k : ℕ) (hk : k < d) :
    PCAt p (UU G) (zeroV G) k (mul_comm_π_U G k (zeroV G)) (mul_comm_π_completion (Fp.{u} p) G k) := by
  have hG0 := conc_π₀ (hG 0 (by omega))
  have hc := completion_conn p (UU G) (zeroV G) d hG0 fun j hj x => conc_π d hG (by omega) x
  exact PCAt.of_subsingleton p _ _ _ _ _ (conc_π d hG (by omega) _) (hc.2 k hk _)

include hq hE hG hK in
/-- **Far above the degree.** -/
theorem pcAt_surj_high (pE : PCAll p E) (pK : PCAll p (kerObj q)) (k : ℕ) (hk : d + 2 ≤ k) :
    PCAt p (UU G) (zeroV G) k (mul_comm_π_U G k (zeroV G)) (mul_comm_π_completion (Fp.{u} p) G k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let r := Umap q
  have _ : Fibration r := fibration_Umap_of_surjective _ hq
  let P := surjAct q
  have hE0 := conc_π₀ (hE 0 (by omega))
  have hK0 := conc_π₀ (hK 0 (by omega))
  let _ : KanComplex (Tot.obj (RCech (Fp.{u} p) 0 (Eov r (zeroV E))).Z) :=
    kanComplex_CpUU p E
  let _ : KanComplex (Tot.obj (resPt (R := Fp.{u} p) (UU G) (r.app _ (zeroV E))).Z) :=
    kanComplex_CpUU p G
  let _ : KanComplex (Tot.obj (resPt (R := Fp.{u} p) (UU (kerObj q)) (zeroV (kerObj q))).Z) :=
    kanComplex_CpUU p (kerObj q)
  let _ := fibration_resQTot (F := Fp.{u} p) r (zeroV E) hq
  let eC : (Tot.obj (RCech (Fp.{u} p) 0 (Eov r (zeroV E))).Z) _⦋0⦌ :=
    (unitAff (Fp.{u} p) (UU E) : UU E ⟶ Tot.obj (RCech (Fp.{u} p) 0 (Eov r (zeroV E))).Z).app _
      (zeroV E)
  let Rq := resQTot (F := Fp.{u} p) r (zeroV E)
  have hW := isWeakEquivalence_fibComp (fp_intSurj p) r (zeroV E) hq P hK0 hE0
  have hb : (unitAff (Fp.{u} p) (UU G) : UU G ⟶ Tot.obj (resPt (R := Fp.{u} p) (UU G)
      (r.app _ (zeroV E))).Z).app _ (r.app _ (zeroV E)) = Rq.app _ eC :=
    base_eq (zeroV E) (unitAff_square (F := Fp.{u} p) r (zeroV E))
  -- the completed fibre has trivial `π_{j+1}`
  have hF : Subsingleton (KanCx.π (fibre Rq (Rq.app _ eC) : SSet.{u}) (j + 1) (fibreBase Rq eC)) := by
    have h1 := bijective_mapπ_of_eq _ _ _ (bijective_mapπ_of_isWeakEquivalence _ hW
      ((unitAff (Fp.{u} p) (UU (kerObj q)) : UU (kerObj q) ⟶
        Tot.obj (resPt (R := Fp.{u} p) (UU (kerObj q)) (zeroV _)).Z).app _ (zeroV _)) j) _
      (fibComp_unit_pt r (zeroV E) P)
    have : Subsingleton (KanCx.π (Tot.obj (resPt (R := Fp.{u} p) (UU (kerObj q))
        (zeroV (kerObj q))).Z) (j + 1) ((unitAff (Fp.{u} p) (UU (kerObj q)) : UU (kerObj q) ⟶
          Tot.obj (resPt (R := Fp.{u} p) (UU (kerObj q)) (zeroV _)).Z).app _ (zeroV _))) :=
      subsingleton_πC_of_pcAll p pK j (conc_π d hK (by omega) _)
    exact h1.2.subsingleton
  have hEC := subsingleton_πC_of_pcAll p pE (j + 1) (conc_π d hE (by omega) _)
  have hall : ∀ y : KanCx.π (Tot.obj (resPt (R := Fp.{u} p) (UU G) (r.app _ (zeroV E))).Z)
      (j + 1 + 1) (Rq.app _ eC), y = 1 := by
    intro y
    obtain ⟨z, rfl⟩ := (connecting_eq_one_iff (p := Rq) (e := eC) y).1 (Subsingleton.elim _ _)
    have : Subsingleton (KanCx.π (Tot.obj (RCech (Fp.{u} p) 0 (Eov r (zeroV E))).Z) (j + 1 + 1) eC) :=
      hEC
    rw [Subsingleton.elim z 1, KanCx.mapπ_one]
  have hsub : Subsingleton (KanCx.π (Tot.obj (resPt (R := Fp.{u} p) (UU G) (r.app _ (zeroV E))).Z)
      (j + 1 + 1) (Rq.app _ eC)) := ⟨fun a b => (hall a).trans (hall b).symm⟩
  have hv : Rq.app _ eC = vC p (UU G) (zeroV G) :=
    hb.symm.trans (congrArg _ (Umap_zeroV q))
  refine PCAt.of_subsingleton p _ _ _ _ _ (conc_π d hG (by omega) _) ?_
  exact hv ▸ hsub

set_option maxHeartbeats 2000000 in
include hq hE hG hK in
/-- **One above the degree**: the completed fibre inclusion is injective on `π_{d+1}`. -/
theorem pcAt_surj_succ (pE : PCAll p E) (pK : PCAll p (kerObj q))
    (hsep : SepAt p E d) :
    PCAt p (UU G) (zeroV G) (d + 1) (mul_comm_π_U G (d + 1) (zeroV G))
      (mul_comm_π_completion (Fp.{u} p) G (d + 1)) := by
  let r := Umap q
  have _ : Fibration r := fibration_Umap_of_surjective _ hq
  let P := surjAct q
  have hE0 := conc_π₀ (hE 0 (by omega))
  have hK0 := conc_π₀ (hK 0 (by omega))
  let _ : KanComplex (Tot.obj (RCech (Fp.{u} p) 0 (Eov r (zeroV E))).Z) := kanComplex_CpUU p E
  let _ : KanComplex (Tot.obj (resPt (R := Fp.{u} p) (UU G) (r.app _ (zeroV E))).Z) :=
    kanComplex_CpUU p G
  let _ : KanComplex (Tot.obj (resPt (R := Fp.{u} p) (UU (kerObj q)) (zeroV (kerObj q))).Z) :=
    kanComplex_CpUU p (kerObj q)
  let _ := fibration_resQTot (F := Fp.{u} p) r (zeroV E) hq
  let eC : (Tot.obj (RCech (Fp.{u} p) 0 (Eov r (zeroV E))).Z) _⦋0⦌ :=
    (unitAff (Fp.{u} p) (UU E) : UU E ⟶ Tot.obj (RCech (Fp.{u} p) 0 (Eov r (zeroV E))).Z).app _
      (zeroV E)
  let Rq := resQTot (F := Fp.{u} p) r (zeroV E)
  have hW := isWeakEquivalence_fibComp (fp_intSurj p) r (zeroV E) hq P hK0 hE0
  have hb : (unitAff (Fp.{u} p) (UU G) : UU G ⟶ Tot.obj (resPt (R := Fp.{u} p) (UU G)
      (r.app _ (zeroV E))).Z).app _ (r.app _ (zeroV E)) = Rq.app _ eC :=
    base_eq (zeroV E) (unitAff_square (F := Fp.{u} p) r (zeroV E))
  -- the uncompleted fibre inclusion is injective on `π_{d+1}`
  have hfac : ∀ a : KanCx.π (UU (kerObj q)) (d + 1) (zeroV _),
      KanCx.mapπ (Umap (kerι q)) (Umap_zeroV _) a = KanCx.mapπ (fibre r (r.app _ (zeroV E))).ι rfl
        (KanCx.mapπ (fibInclLift P) (fibInclLift_pt P) a) := fun a => by
    rw [KanCx.mapπ_comp]
    exact StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (fibInclLift_ι_surjAct q).symm _ _ a
  have hI := bijective_mapπ_of_eq _ _ (d + 1)
    (mapπ_bijective_of_iso (asIso (fibInclLift P)) (d + 1) (zeroV _)) _ (fibInclLift_pt P)
  have hιF : Function.Injective (KanCx.mapπ (fibre r (r.app _ (zeroV E))).ι rfl :
      KanCx.π (fibre r (r.app _ (zeroV E)) : SSet.{u}) (d + 1) (fibreBase r (zeroV E)) → _) := by
    refine (injective_iff_map_eq_one (KanCx.mapπHom (n := d) (fibre r (r.app _ (zeroV E))).ι rfl)).2
      fun x hx => ?_
    obtain ⟨b, rfl⟩ := (mapπ_ι_eq_one_iff (p := r) x).1 hx
    have : Subsingleton (KanCx.π (UU G) (d + 1 + 1) (r.app _ (zeroV E))) :=
      conc_π d hG (by omega) _
    rw [Subsingleton.elim b 1, connecting_one]
  have hιU : Function.Injective (KanCx.mapπ (Umap (kerι q)) (Umap_zeroV _) :
      KanCx.π (UU (kerObj q)) (d + 1) (zeroV _) → KanCx.π (UU E) (d + 1) (zeroV E)) := by
    intro a b hab
    rw [hfac, hfac] at hab
    exact hI.1 (hιF hab)
  -- the completed one
  let _ : KanComplex (Tot.obj (resolution (simplicialMonad (Fp.{u} p)) (UU E))) := kanComplex_CpUU p E
  let _ : KanComplex (Tot.obj (resolution (simplicialMonad (Fp.{u} p)) (UU (kerObj q)))) :=
    kanComplex_CpUU p (kerObj q)
  let _ := commGroupOf (UU (kerObj q)) (zeroV _) d (mul_comm_π_U (kerObj q) d (zeroV _))
  let _ := commGroupOf ((Cp.{u} p).obj (UU (kerObj q))) _ d
    (mul_comm_π_completion (Fp.{u} p) (kerObj q) d)
  let _ := commGroupOf (UU E) (zeroV E) d (mul_comm_π_U E d (zeroV E))
  let _ := commGroupOf ((Cp.{u} p).obj (UU E)) _ d (mul_comm_π_completion (Fp.{u} p) E d)
  let α : Additive (KanCx.π (UU (kerObj q)) (d + 1) (zeroV _)) →+
      Additive (KanCx.π (UU E) (d + 1) (zeroV E)) :=
    AddMonoidHom.mk' (fun a => Additive.ofMul (KanCx.mapπ (Umap (kerι q)) (Umap_zeroV _)
      (Additive.toMul a))) fun a b => (KanCx.mapπHom (Umap (kerι q)) (Umap_zeroV _)).map_mul _ _
  let α' : Additive (KanCx.π ((Cp.{u} p).obj (UU (kerObj q))) (d + 1) (vC p _ (zeroV _))) →+
      Additive (KanCx.π ((Cp.{u} p).obj (UU E)) (d + 1) (vC p _ (zeroV E))) :=
    AddMonoidHom.mk' (fun a => Additive.ofMul (KanCx.mapπ ((Cp.{u} p).map (Umap (kerι q)))
      (completion_Umap_vZ (Fp.{u} p) (kerι q)) (Additive.toMul a))) fun a b =>
        (KanCx.mapπHom ((Cp.{u} p).map (Umap (kerι q))) (completion_Umap_vZ (Fp.{u} p) _)).map_mul _ _
  have hnat : ∀ a, unitAdd p (UU E) (zeroV E) d (mul_comm_π_U E d (zeroV E))
      (mul_comm_π_completion (Fp.{u} p) E d) (α a) =
      α' (unitAdd p (UU (kerObj q)) (zeroV _) d (mul_comm_π_U (kerObj q) d (zeroV _))
        (mul_comm_π_completion (Fp.{u} p) (kerObj q) d) a) := fun a => by
    change Additive.ofMul (KanCx.mapπ (unitC p (UU E)) rfl
      (KanCx.mapπ (Umap (kerι q)) (Umap_zeroV _) (Additive.toMul a))) =
      Additive.ofMul (KanCx.mapπ ((Cp.{u} p).map (Umap (kerι q)))
        (completion_Umap_vZ (Fp.{u} p) (kerι q)) (KanCx.mapπ (unitC p (UU (kerObj q))) rfl
          (Additive.toMul a)))
    congr 1
    rw [KanCx.mapπ_comp, KanCx.mapπ_comp]
    exact StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (unitAff_naturality (Fp.{u} p) _) _ _ _
  have hα'inj := Zp.injective_of_isZpComp α (fun a b h => hιU h) α' _ _ hnat (pK d) (pE d) hsep
  -- completed fibre comparison
  have hθC := bijective_mapπ_of_eq _ _ _ (bijective_mapπ_of_isWeakEquivalence _ hW
    ((unitAff (Fp.{u} p) (UU (kerObj q)) : UU (kerObj q) ⟶
      Tot.obj (resPt (R := Fp.{u} p) (UU (kerObj q)) (zeroV _)).Z).app _ (zeroV _)) d) _
    (fibComp_unit_pt r (zeroV E) P)
  have hιC : ∀ z : KanCx.π ((Cp.{u} p).obj (UU (kerObj q))) (d + 1) (vC p _ (zeroV _)), KanCx.mapπ ((Cp.{u} p).map (Umap (kerι q))) (completion_Umap_vZ (Fp.{u} p) _) z =
      KanCx.mapπ (fibre Rq (Rq.app _ eC)).ι rfl
        (KanCx.mapπ (fibComp (F := Fp.{u} p) r (zeroV E) P) (fibComp_unit_pt r (zeroV E) P) z) := by
    intro z
    have e : (Cp.{u} p).map (Umap (kerι q)) = fibComp (F := Fp.{u} p) r (zeroV E) P ≫
        (fibre Rq (Rq.app _ eC)).ι :=
      ((fibComp_ι_gen p r (zeroV E) P).trans (congrArg _ (fibInclAct_surjAct q))).symm
    exact (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr e _ _ z).trans
      (KanCx.mapπ_comp _ _ (fibComp_unit_pt r (zeroV E) P) rfl z).symm
  have hEC := subsingleton_πC_of_pcAll p pE (d + 1) (conc_π d hE (by omega) _)
  have hall : ∀ y : KanCx.π (Tot.obj (resPt (R := Fp.{u} p) (UU G) (r.app _ (zeroV E))).Z)
      (d + 1 + 1) (Rq.app _ eC), y = 1 := by
    intro y
    have h1 : KanCx.mapπ (fibre Rq (Rq.app _ eC)).ι rfl (connecting Rq eC (d + 1) y) = 1 :=
      (mapπ_ι_eq_one_iff (p := Rq) _).2 ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hθC.2 (connecting Rq eC (d + 1) y)
    have h2 : α' (Additive.ofMul z) = 0 := by
      change Additive.ofMul (KanCx.mapπ ((Cp.{u} p).map (Umap (kerι q)))
        (completion_Umap_vZ (Fp.{u} p) (kerι q)) z) = Additive.ofMul 1
      exact congrArg Additive.ofMul ((hιC z).trans ((congrArg _ hz).trans h1))
    have h3 : z = 1 := congrArg Additive.toMul (hα'inj (h2.trans (map_zero α').symm))
    have h4 : connecting Rq eC (d + 1) y = 1 := by
      rw [← hz, h3, KanCx.mapπ_one]
    obtain ⟨w, rfl⟩ := (connecting_eq_one_iff (p := Rq) (e := eC) y).1 h4
    have : Subsingleton (KanCx.π (Tot.obj (RCech (Fp.{u} p) 0 (Eov r (zeroV E))).Z) (d + 1 + 1)
      eC) := hEC
    rw [Subsingleton.elim w 1, KanCx.mapπ_one]
  have hsub : Subsingleton (KanCx.π (Tot.obj (resPt (R := Fp.{u} p) (UU G) (r.app _ (zeroV E))).Z)
      (d + 1 + 1) (Rq.app _ eC)) := ⟨fun a b => (hall a).trans (hall b).symm⟩
  have hv : Rq.app _ eC = vC p (UU G) (zeroV G) :=
    hb.symm.trans (congrArg _ (Umap_zeroV q))
  refine PCAt.of_subsingleton p _ _ _ _ _ (conc_π d hG (by omega) _) ?_
  exact hv ▸ hsub

set_option maxHeartbeats 2000000 in
include hq hE hG hK in
/-- **At the degree**: the cokernel lemma. -/
theorem pcAt_surj_coker (pE : PCAll p E) (pK : PCAll p (kerObj q)) (hsep : SepAt p E d) :
    PCAt p (UU G) (zeroV G) d (mul_comm_π_U G d (zeroV G))
      (mul_comm_π_completion (Fp.{u} p) G d) := by
  let r := Umap q
  have _ : Fibration r := fibration_Umap_of_surjective _ hq
  let P := surjAct q
  have hE0 := conc_π₀ (hE 0 (by omega))
  have hK0 := conc_π₀ (hK 0 (by omega))
  let _ : KanComplex (Tot.obj (RCech (Fp.{u} p) 0 (Eov r (zeroV E))).Z) := kanComplex_CpUU p E
  let _ : KanComplex (Tot.obj (resPt (R := Fp.{u} p) (UU G) (r.app _ (zeroV E))).Z) :=
    kanComplex_CpUU p G
  let _ : KanComplex (Tot.obj (resPt (R := Fp.{u} p) (UU (kerObj q)) (zeroV (kerObj q))).Z) :=
    kanComplex_CpUU p (kerObj q)
  let _ : KanComplex (Tot.obj (resolution (simplicialMonad (Fp.{u} p)) (UU E))) := kanComplex_CpUU p E
  let _ : KanComplex (Tot.obj (resolution (simplicialMonad (Fp.{u} p)) (UU G))) := kanComplex_CpUU p G
  let _ : KanComplex (Tot.obj (resolution (simplicialMonad (Fp.{u} p)) (UU (kerObj q)))) :=
    kanComplex_CpUU p (kerObj q)
  let _ := fibration_resQTot (F := Fp.{u} p) r (zeroV E) hq
  let eC : (Tot.obj (RCech (Fp.{u} p) 0 (Eov r (zeroV E))).Z) _⦋0⦌ :=
    (unitAff (Fp.{u} p) (UU E) : UU E ⟶ Tot.obj (RCech (Fp.{u} p) 0 (Eov r (zeroV E))).Z).app _
      (zeroV E)
  let Rq := resQTot (F := Fp.{u} p) r (zeroV E)
  have hW := isWeakEquivalence_fibComp (fp_intSurj p) r (zeroV E) hq P hK0 hE0
  have hb : (unitAff (Fp.{u} p) (UU G) : UU G ⟶ Tot.obj (resPt (R := Fp.{u} p) (UU G)
      (r.app _ (zeroV E))).Z).app _ (r.app _ (zeroV E)) = Rq.app _ eC :=
    base_eq (zeroV E) (unitAff_square (F := Fp.{u} p) r (zeroV E))
  -- the fibres
  have hfac : ∀ a : KanCx.π (UU (kerObj q)) (d + 1) (zeroV _),
      KanCx.mapπ (Umap (kerι q)) (Umap_zeroV _) a = KanCx.mapπ (fibre r (r.app _ (zeroV E))).ι rfl
        (KanCx.mapπ (fibInclLift P) (fibInclLift_pt P) a) := fun a => by
    rw [KanCx.mapπ_comp]
    exact StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (fibInclLift_ι_surjAct q).symm _ _ a
  have hI := bijective_mapπ_of_eq _ _ (d + 1)
    (mapπ_bijective_of_iso (asIso (fibInclLift P)) (d + 1) (zeroV _)) _ (fibInclLift_pt P)
  have hFd : Subsingleton (KanCx.π (fibre r (r.app _ (zeroV E)) : SSet.{u}) d
      (fibreBase r (zeroV E))) := by
    have hKd : Subsingleton (KanCx.π (UU (kerObj q)) d (zeroV _)) := by
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · subst h0
        exact (Milnor.π0Equiv (zeroV (kerObj q))).subsingleton
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        exact conc_π (d' + 1) hK (by omega) _
    exact (bijective_mapπ_of_eq _ _ d (mapπ_bijective_of_iso (asIso (fibInclLift P)) d (zeroV _))
      _ (fibInclLift_pt P)).2.subsingleton
  have hθC := bijective_mapπ_of_eq _ _ _ (bijective_mapπ_of_isWeakEquivalence _ hW
    ((unitAff (Fp.{u} p) (UU (kerObj q)) : UU (kerObj q) ⟶
      Tot.obj (resPt (R := Fp.{u} p) (UU (kerObj q)) (zeroV _)).Z).app _ (zeroV _)) d) _
    (fibComp_unit_pt r (zeroV E) P)
  have hFCd : Subsingleton (KanCx.π (fibre Rq (Rq.app _ eC) : SSet.{u}) d (fibreBase Rq eC)) := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · subst h0
      have hKW : KanW (fibComp (F := Fp.{u} p) r (zeroV E) P) :=
        (SimplicialModelFunctionComplex.riouW_iff_kanW _).1 ((SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).2 hW)
      have hC0 : Subsingleton (Tot.obj (resPt (R := Fp.{u} p) (UU (kerObj q))
          (zeroV (kerObj q))).Z).π₀ :=
        (completion_conn p (UU (kerObj q)) (zeroV _) 0 hK0 fun j hj => absurd hj (by omega)).1
      have := hKW.1.2.subsingleton
      exact (Milnor.π0Equiv _).subsingleton
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have h1 := bijective_mapπ_of_eq _ _ _ (bijective_mapπ_of_isWeakEquivalence _ hW
        ((unitAff (Fp.{u} p) (UU (kerObj q)) : UU (kerObj q) ⟶
          Tot.obj (resPt (R := Fp.{u} p) (UU (kerObj q)) (zeroV _)).Z).app _ (zeroV _)) d') _
        (fibComp_unit_pt r (zeroV E) P)
      have : Subsingleton (KanCx.π (Tot.obj (resPt (R := Fp.{u} p) (UU (kerObj q))
          (zeroV (kerObj q))).Z) (d' + 1) ((unitAff (Fp.{u} p) (UU (kerObj q)) : UU (kerObj q) ⟶
            Tot.obj (resPt (R := Fp.{u} p) (UU (kerObj q)) (zeroV _)).Z).app _ (zeroV _))) :=
        subsingleton_πC_of_pcAll p pK d' (conc_π (d' + 1) hK (by omega) _)
      exact h1.2.subsingleton
  have hιC : ∀ z : KanCx.π ((Cp.{u} p).obj (UU (kerObj q))) (d + 1) (vC p _ (zeroV _)),
      KanCx.mapπ ((Cp.{u} p).map (Umap (kerι q))) (completion_Umap_vZ (Fp.{u} p) _) z =
      KanCx.mapπ (fibre Rq (Rq.app _ eC)).ι rfl
        (KanCx.mapπ (fibComp (F := Fp.{u} p) r (zeroV E) P) (fibComp_unit_pt r (zeroV E) P) z) := by
    intro z
    have e : (Cp.{u} p).map (Umap (kerι q)) = fibComp (F := Fp.{u} p) r (zeroV E) P ≫
        (fibre Rq (Rq.app _ eC)).ι :=
      ((fibComp_ι_gen p r (zeroV E) P).trans (congrArg _ (fibInclAct_surjAct q))).symm
    exact (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr e _ _ z).trans
      (KanCx.mapπ_comp _ _ (fibComp_unit_pt r (zeroV E) P) rfl z).symm
  -- the base transport
  have hT := Milnor.bijective_mapπ_of_eq_id (n := d + 1)
    (𝟙 (Tot.obj (resPt (R := Fp.{u} p) (UU G) (r.app _ (zeroV E))).Z)) rfl hb.symm
  have hβ'eq : ∀ y : KanCx.π ((Cp.{u} p).obj (UU E)) (d + 1) (vC p _ (zeroV E)),
      KanCx.mapπ ((Cp.{u} p).map r) (unitAff_naturality_app p r (zeroV E)) y =
      KanCx.mapπ (𝟙 _) hb.symm (KanCx.mapπ Rq rfl y) := fun y =>
    (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (Category.comp_id _).symm _ _ y).trans
      (KanCx.mapπ_comp Rq (𝟙 _) rfl hb.symm y).symm
  -- additive forms
  have hCG : ∀ a b : KanCx.π ((Cp.{u} p).obj (UU G)) (d + 1) (vC p _ (r.app _ (zeroV E))),
      a * b = b * a := by
    rw [show r.app _ (zeroV E) = zeroV G from Umap_zeroV q]
    exact mul_comm_π_completion (Fp.{u} p) G d
  let _ := commGroupOf (UU (kerObj q)) (zeroV _) d (mul_comm_π_U (kerObj q) d (zeroV _))
  let _ := commGroupOf ((Cp.{u} p).obj (UU (kerObj q))) _ d
    (mul_comm_π_completion (Fp.{u} p) (kerObj q) d)
  let _ := commGroupOf (UU E) (zeroV E) d (mul_comm_π_U E d (zeroV E))
  let _ := commGroupOf ((Cp.{u} p).obj (UU E)) _ d (mul_comm_π_completion (Fp.{u} p) E d)
  let _ := commGroupOf (UU G) (r.app _ (zeroV E)) d (mul_comm_π_U G d _)
  let _ := commGroupOf ((Cp.{u} p).obj (UU G)) _ d hCG
  let α : Additive (KanCx.π (UU (kerObj q)) (d + 1) (zeroV _)) →+
      Additive (KanCx.π (UU E) (d + 1) (zeroV E)) :=
    AddMonoidHom.mk' (fun a => Additive.ofMul (KanCx.mapπ (Umap (kerι q)) (Umap_zeroV _)
      (Additive.toMul a))) fun a b => (KanCx.mapπHom (Umap (kerι q)) (Umap_zeroV _)).map_mul _ _
  let β : Additive (KanCx.π (UU E) (d + 1) (zeroV E)) →+
      Additive (KanCx.π (UU G) (d + 1) (r.app _ (zeroV E))) :=
    AddMonoidHom.mk' (fun a => Additive.ofMul (KanCx.mapπ r rfl (Additive.toMul a))) fun a b =>
      (KanCx.mapπHom r rfl).map_mul _ _
  let α' : Additive (KanCx.π ((Cp.{u} p).obj (UU (kerObj q))) (d + 1) (vC p _ (zeroV _))) →+
      Additive (KanCx.π ((Cp.{u} p).obj (UU E)) (d + 1) (vC p _ (zeroV E))) :=
    AddMonoidHom.mk' (fun a => Additive.ofMul (KanCx.mapπ ((Cp.{u} p).map (Umap (kerι q)))
      (completion_Umap_vZ (Fp.{u} p) (kerι q)) (Additive.toMul a))) fun a b =>
        (KanCx.mapπHom ((Cp.{u} p).map (Umap (kerι q))) (completion_Umap_vZ (Fp.{u} p) _)).map_mul _ _
  let β' : Additive (KanCx.π ((Cp.{u} p).obj (UU E)) (d + 1) (vC p _ (zeroV E))) →+
      Additive (KanCx.π ((Cp.{u} p).obj (UU G)) (d + 1) (vC p _ (r.app _ (zeroV E)))) :=
    AddMonoidHom.mk' (fun a => Additive.ofMul (KanCx.mapπ ((Cp.{u} p).map r)
      (unitAff_naturality_app p r (zeroV E)) (Additive.toMul a))) fun a b =>
        (KanCx.mapπHom ((Cp.{u} p).map r) (unitAff_naturality_app p r (zeroV E))).map_mul _ _
  -- exactness, uncompleted
  have hab : Function.Exact α β := by
    intro y
    change KanCx.mapπ r rfl (Additive.toMul y) = 1 ↔ _
    rw [mapπ_p_eq_one_iff (p := r)]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := hI.2 x
      exact ⟨Additive.ofMul a, (hfac a).trans hx⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, (hfac (Additive.toMul a)).symm⟩
  have hβ : Function.Surjective β := fun b => by
    obtain ⟨m, hm⟩ := les_surjective r (zeroV E) d hFd (Additive.toMul b)
    exact ⟨Additive.ofMul m, congrArg Additive.ofMul hm⟩
  -- exactness, completed
  have hab' : Function.Exact α' β' := by
    intro y
    change KanCx.mapπ ((Cp.{u} p).map r) (unitAff_naturality_app p r (zeroV E))
      (Additive.toMul y) = 1 ↔ _
    rw [hβ'eq (Additive.toMul y)]
    have hT1 : ∀ w : KanCx.π (Tot.obj (resPt (R := Fp.{u} p) (UU G) (r.app _ (zeroV E))).Z)
        (d + 1) (Rq.app _ eC), KanCx.mapπ (𝟙 (Tot.obj (resPt (R := Fp.{u} p) (UU G)
          (r.app _ (zeroV E))).Z)) hb.symm w = 1 ↔ w = 1 := fun w =>
      ⟨fun h => (injective_iff_map_eq_one (KanCx.mapπHom (n := d) (x := Rq.app _ eC)
          (𝟙 (Tot.obj (resPt (R := Fp.{u} p) (UU G) (r.app _ (zeroV E))).Z)) hb.symm)).1 hT.1 w h,
        fun h => h ▸ KanCx.mapπ_one _ _⟩
    refine (hT1 _).trans ((mapπ_p_eq_one_iff (p := Rq) _).trans ?_)
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨z, rfl⟩ := hθC.2 x
      exact ⟨Additive.ofMul z, congrArg Additive.ofMul ((hιC z).trans hx)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, (hιC (Additive.toMul z)).symm⟩
  have hβ' : Function.Surjective β' := fun b => by
    obtain ⟨b0, hb0⟩ := hT.2 (Additive.toMul b)
    obtain ⟨m, hm⟩ := les_surjective Rq eC d hFCd b0
    refine ⟨Additive.ofMul m, ?_⟩
    change Additive.ofMul (KanCx.mapπ ((Cp.{u} p).map r) (unitAff_naturality_app p r (zeroV E)) m) = b
    exact congrArg Additive.ofMul ((hβ'eq m).trans ((congrArg _ hm).trans hb0))
  -- the squares
  have h₁₂ : ∀ a, unitAdd p (UU E) (zeroV E) d (mul_comm_π_U E d (zeroV E))
      (mul_comm_π_completion (Fp.{u} p) E d) (α a) =
      α' (unitAdd p (UU (kerObj q)) (zeroV _) d (mul_comm_π_U (kerObj q) d (zeroV _))
        (mul_comm_π_completion (Fp.{u} p) (kerObj q) d) a) := fun a => by
    change Additive.ofMul (KanCx.mapπ (unitC p (UU E)) rfl
      (KanCx.mapπ (Umap (kerι q)) (Umap_zeroV _) (Additive.toMul a))) =
      Additive.ofMul (KanCx.mapπ ((Cp.{u} p).map (Umap (kerι q)))
        (completion_Umap_vZ (Fp.{u} p) (kerι q)) (KanCx.mapπ (unitC p (UU (kerObj q))) rfl
          (Additive.toMul a)))
    congr 1
    rw [KanCx.mapπ_comp, KanCx.mapπ_comp]
    exact StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (unitAff_naturality (Fp.{u} p) _) _ _ _
  have h₂₃ : ∀ a, unitAdd p (UU G) (r.app _ (zeroV E)) d (mul_comm_π_U G d _) hCG (β a) =
      β' (unitAdd p (UU E) (zeroV E) d (mul_comm_π_U E d (zeroV E))
        (mul_comm_π_completion (Fp.{u} p) E d) a) := fun a => by
    change Additive.ofMul (KanCx.mapπ (unitC p (UU G)) rfl (KanCx.mapπ r rfl (Additive.toMul a))) =
      Additive.ofMul (KanCx.mapπ ((Cp.{u} p).map r) (unitAff_naturality_app p r (zeroV E))
        (KanCx.mapπ (unitC p (UU E)) rfl (Additive.toMul a)))
    congr 1
    rw [KanCx.mapπ_comp, KanCx.mapπ_comp]
    exact StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (unitAff_naturality (Fp.{u} p) _) _ _ _
  have hres : PCAt p (UU G) (r.app _ (zeroV E)) d (mul_comm_π_U G d _) hCG :=
    Zp.isZpComp_coker α β hab hβ α' β' hab' hβ' _ _ _ h₁₂ h₂₃ (pK d) (pE d) hsep
  exact PCAt.congr_vertex p (UU G) (Umap_zeroV q) d _ _ _ _ hres

include hq hE hG hK in
/-- **`PCAll` along a surjection of concentrated simplicial modules.** -/
theorem PCAll.of_surj (pE : PCAll p E) (pK : PCAll p (kerObj q)) (hsep : SepAt p E d) :
    PCAll p G := by
  intro k
  rcases lt_trichotomy k d with h | rfl | h
  · exact pcAt_surj_low p d hG k h
  · exact pcAt_surj_coker p q hq k hE hG hK pE pK hsep
  · rcases Nat.lt_or_ge k (d + 2) with h' | h'
    · obtain rfl : k = d + 1 := by omega
      exact pcAt_surj_succ p q hq d hE hG hK pE pK hsep
    · exact pcAt_surj_high p q hq d hE hG hK pE pK k h'

end Main

end StableAdams.ArithmeticFractureSquare.ModP
