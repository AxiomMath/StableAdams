module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.DeloopingSquare
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.LoopSpace
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Finite
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `∇(B)` is a positive `Ω`-spectrum for special `B`

BF Theorem 4.2, Segal
Proposition 1.4: for a special Γ-space `B` and `n ≥ 1`, the realized adjoint structure map
`αₙ : |∇(B)ₙ| → Ω|∇(B)ₙ₊₁|` is a weak homotopy equivalence (`realAdjoint_nabla_weak`), i.e.
`∇(B)` is a positive `Ω`-spectrum (`nabla_isPositiveOmegaSpectrum`), in the exact sense of
`SegalSpectrification.IsPositiveOmegaSpectrum` (realized adjoints of the spectrum's own structure maps).

Proof (Segal's). Write `n = m + 1`. In the bisimplicial set `(q, k) ↦ B(P_q ∧ Sⁿ_k)_k`, with
`P = Δ[1]` (`SegalPath`), over `(q, k) ↦ B(S¹_q ∧ Sⁿ_k)_k`, every outer square is homotopy
cartesian (`SegalDeloop.outerHC_proj`: specialness splits `B(P_q ∧ Sⁿ) ≃ B(Sⁿ) × B(S¹_q ∧ Sⁿ)`,
and the base has one vertex). Homotopy-cartesian realization descent
(`ConstantPositiveRunCompletion.vertex_hc`) gives the homotopy cartesian square
`∇(B)ₙ ≅ G(P)₀ → diag G(P)` over `pt = G(S¹)₀ → diag G(S¹) = ∇(B)ₙ₊₁`
(`nablaSquare_hc`), whose upper right corner is weakly contractible (extra degeneracy,
`SegalDeloop.weak_diag_pathAug`). The map `τ : ∇(B)ₙ × Δ[1] → diag G(P)`,
`(b, α) ↦ B(s ↦ α ∧ s)(b)`, is a homotopy from the basepoint to the corner map, and its composite
with `diag G(P) → ∇(B)ₙ₊₁` is the spectrum's structure map `∇(B)ₙ × Δ[1] → ∇(B)ₙ₊₁`
(`tau_comp_proj`). The topological lemma `isWeakHomotopyEquivalence_loop` concludes.
-/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra
open scoped unitInterval

universe u

noncomputable section

open StableAdams.GammaSpaceHomotopyTheory.GammaSpace

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback SegalPath Bisimplicial SegalDeloop RealizationPiZero ProdSimplex

attribute [local instance] KanQuillen.modelCategory

namespace SegalOmega

variable (B : GammaSpace.{u}) (N : ℕ)

/-! ### The maps -/

/-- `∇(B)_N → Dt(A)`, `b ↦ B(s ↦ a ∧ s)(b)`. -/
def smashIn (A : FinPt) (a : A.Elt) :
    PtSSet.toSSet.obj (B.nablaLevel N) ⟶ (Dt B N).obj A where
  app K := TypeCat.ofHom fun b => B.act (FinPt.smashLeft A a ((sphere N).obj K)) K b
  naturality K L θ := by
    ext b
    change B.act (FinPt.smashLeft A a ((sphere N).obj L)) L
        (((B.obj.obj ((sphere N).obj L)).map θ).toFun (B.act ((sphere N).map θ) K b)) =
      ((B.obj.obj (FinPt.smashObj A ((sphere N).obj L))).map θ).toFun
        (B.act (FinPt.smashHom (𝟙 A) ((sphere N).map θ)) K
          (B.act (FinPt.smashLeft A a ((sphere N).obj K)) K b))
    erw [B.act_naturality, ← B.act_comp, ← B.act_comp, FinPt.smashLeft_naturality]
    rfl

/-- The fibre inclusion `∇(B)_N → G(P)₀ = Dt(𝟏)`. -/
abbrev iota : PtSSet.toSSet.obj (B.nablaLevel N) ⟶ (G B N pathObj).obj (op ⦋0⦌) :=
  smashIn B N (pathObj.obj (op ⦋0⦌)) 1

/-- The homotopy `τ : ∇(B)_N × Δ[1] → diag G(P)`, `(b, α) ↦ B(s ↦ α ∧ s)(b)`. -/
def tau : PtSSet.toSSet.obj (B.nablaLevel N) ⊗ (Δ[1] : SSet.{u}) ⟶ diag.obj (G B N pathObj) where
  app K := TypeCat.ofHom fun p =>
    B.act (FinPt.smashLeft (pathObj.obj K) (enc p.2) ((sphere N).obj K)) K p.1
  naturality K L θ := by
    ext ⟨b, α⟩
    change B.act (FinPt.smashLeft (pathObj.obj L) (enc ((Δ[1] : SSet.{u}).map θ α))
        ((sphere N).obj L)) L (((B.obj.obj ((sphere N).obj L)).map θ).toFun
          (B.act ((sphere N).map θ) K b)) =
      ((B.obj.obj (FinPt.smashObj (pathObj.obj L) ((sphere N).obj L))).map θ).toFun
        (B.act (FinPt.smashHom (𝟙 (pathObj.obj L)) ((sphere N).map θ)) K
          (B.act (FinPt.smashHom (pathObj.map θ) (𝟙 ((sphere N).obj K))) K
            (B.act (FinPt.smashLeft (pathObj.obj K) (enc α) ((sphere N).obj K)) K b)))
    erw [B.act_naturality, ← B.act_comp, ← B.act_comp, ← B.act_comp, enc_map,
      smashHom_comp_smashHom, Category.comp_id, Category.id_comp, FinPt.smashLeft_naturality]

/-- The basepoint `Δ[0] → diag G(X)`. -/
def diagBase (X : SimplicialObject FinPt) : (Δ[0] : SSet.{u}) ⟶ diag.obj (G B N X) where
  app K := TypeCat.ofHom fun _ => (((Dfun B N).obj (X.obj K)).obj K).point
  naturality K L θ := by
    ext x
    change _ = (((Dfun B N).obj (X.obj L)).map θ).toFun
      ((((Dfun B N).map (X.map θ)).app K).toFun (((Dfun B N).obj (X.obj K)).obj K).point)
    rw [(((Dfun B N).map (X.map θ)).app K).map_point, (((Dfun B N).obj (X.obj L)).map θ).map_point]
    rfl

/-- The point `Δ[0] → G(S¹)₀`. -/
def ptY : (Δ[0] : SSet.{u}) ⟶ (G B N circle).obj (op ⦋0⦌) where
  app K := TypeCat.ofHom fun _ => (((Dfun B N).obj (circle.obj (op ⦋0⦌))).obj K).point
  naturality K L θ := by
    ext x
    exact ((((Dfun B N).obj (circle.obj (op ⦋0⦌))).map θ).map_point).symm

/-! ### Identities -/

lemma subsingleton_Y0 (K : SimplexCategoryᵒᵖ) :
    Subsingleton (((G B N circle).obj (op ⦋0⦌)).obj K) :=
  subsingleton_Dt_of_n_eq_zero B N _ rfl K

/-- `τ` followed by the projection is the structure map of `∇(B)`. -/
lemma tau_comp_proj :
    tau B N ≫ diag.map (proj B N) ≫ (diagCircleIso B N).hom = B.nabla.structSimplicial N := by
  ext K ⟨b, α⟩
  change B.act (FinPt.smashHom (pathProj.app K) (𝟙 _)) K
      (B.act (FinPt.smashLeft (pathObj.obj K) (enc α) ((sphere N).obj K)) K b) =
    B.act (FinPt.smashLeft (circle.obj K) (CircleQuotient.quot.app K α).down ((sphere N).obj K)) K b
  erw [← B.act_comp, FinPt.smashLeft_naturality, Category.id_comp, pathProj_enc]

/-- `τ` at the vertex `1` (the constant map `0`) is the basepoint. -/
lemma vtx_one_tau :
    lift (𝟙 _) (PtSSet.toStdZero _ ≫ CircleQuotient.vertex 1) ≫ tau B N =
      PtSSet.toStdZero _ ≫ diagBase B N pathObj := by
  ext K b
  change B.act (FinPt.smashLeft (pathObj.obj K) (enc ((CircleQuotient.vertex 1).app K _))
    ((sphere N).obj K)) K b = _
  rw [enc_vertex_one, FinPt.smashLeft_zero]
  exact B.act_zeroHom _ _ K b

lemma pathObj_map_one {K L : SimplexCategoryᵒᵖ} (φ : K ⟶ L) :
    (pathObj.map φ).toFun ((pathIncl.app K).toFun 1) = (pathIncl.app L).toFun 1 :=
  (congrArg (fun f => FinPt.Hom.toFun f 1) (pathIncl.naturality φ)).symm

/-- `τ` at the vertex `0` (the constant map `1`) is the corner map. -/
lemma vtx_zero_tau :
    lift (𝟙 _) (PtSSet.toStdZero _ ≫ CircleQuotient.vertex 0) ≫ tau B N =
      iota B N ≫ ConstantPositiveRunCompletion.vertexChart (G B N pathObj) 0 0 := by
  ext K b
  change (tau B N).app K (b, _) = (ConstantPositiveRunCompletion.vertexChart _ 0 0).app K ((iota B N).app K b)
  rw [ConstantPositiveRunCompletion.vertexChart_app]
  change B.act (FinPt.smashLeft (pathObj.obj K) (enc ((CircleQuotient.vertex 0).app K _))
    ((sphere N).obj K)) K b = B.act (FinPt.smashHom (pathObj.map _) (𝟙 _)) K
      (B.act (FinPt.smashLeft (pathObj.obj (op ⦋0⦌)) 1 ((sphere N).obj K)) K b)
  erw [← B.act_comp, FinPt.smashLeft_naturality, Category.id_comp, enc_vertex_zero]
  congr 2
  exact (pathObj_map_one _).symm

/-! ### The homotopy cartesian square -/

lemma val_smashPair_one {m : ℕ} (s : Fin (m + 1)) :
    (FinPt.smashPair (m := 1) (n := m) 1 s).val = s.val := by
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨t, rfl⟩
  · rw [FinPt.smashPair_zero_right]; rfl
  · rw [show (1 : Fin (1 + 1)) = (0 : Fin 1).succ from rfl, FinPt.smashPair_succ_succ]
    simp [finProdFinEquiv]

lemma smashLeft_one_bijective (Y : FinPt) :
    Function.Bijective (FinPt.smashLeft (FinPt.of 1) 1 Y).toFun := by
  refine ⟨fun s s' h => Fin.ext ?_, fun k => ⟨⟨k.val, ?_⟩, Fin.ext ?_⟩⟩
  · have := congrArg Fin.val h
    rwa [FinPt.smashLeft_toFun, FinPt.smashLeft_toFun, val_smashPair_one, val_smashPair_one]
      at this
  · have := k.isLt
    change k.val < 1 * Y.n + 1 at this
    omega
  · rw [FinPt.smashLeft_toFun, val_smashPair_one]

lemma isIso_smashIn_one :
    IsIso (iota B N) := by
  suffices H : ∀ K, IsIso ((iota B N).app K) from NatIso.isIso_of_isIso_app _
  intro K
  rw [isIso_iff_bijective]
  set S := (sphere N).obj K
  have hbij : Function.Bijective (FinPt.smashLeft (FinPt.of 1) 1 S).toFun :=
    smashLeft_one_bijective S
  let f : S ⟶ FinPt.smashObj (pathObj.obj (op ⦋0⦌)) S := FinPt.smashLeft (FinPt.of 1) 1 S
  let e := Equiv.ofBijective _ hbij
  let ginv : FinPt.smashObj (pathObj.obj (op ⦋0⦌)) S ⟶ S := ⟨e.symm,
    e.symm_apply_eq.2 (FinPt.smashLeft (FinPt.of 1) 1 S).map_zero.symm⟩
  have h1 : f ≫ ginv = 𝟙 _ := FinPt.hom_ext fun s => e.symm_apply_apply s
  have h2 : ginv ≫ f = 𝟙 _ := FinPt.hom_ext fun s => e.apply_symm_apply s
  refine ⟨fun (x : ((B.obj.obj S).obj K).X) (y : ((B.obj.obj S).obj K).X) hxy => ?_,
    fun (y : ((B.obj.obj (FinPt.smashObj (pathObj.obj (op ⦋0⦌)) S)).obj K).X) =>
      ⟨B.act ginv K y, ?_⟩⟩
  · have hxy' : B.act f K x = B.act f K y := hxy
    calc x = B.act (f ≫ ginv) K x := by rw [h1]; exact (B.act_id K x).symm
      _ = B.act ginv K (B.act f K x) := B.act_comp _ _ K x
      _ = B.act ginv K (B.act f K y) := by rw [hxy']
      _ = B.act (f ≫ ginv) K y := (B.act_comp _ _ K y).symm
      _ = y := by rw [h1]; exact B.act_id K y
  · change B.act f K (B.act ginv K y) = y
    calc B.act f K (B.act ginv K y) = B.act (ginv ≫ f) K y := (B.act_comp _ _ K y).symm
      _ = y := by rw [h2]; exact B.act_id K y

lemma isIso_ptY : IsIso (ptY B N) := by
  refine ⟨⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩⟩
  ext K x
  have := subsingleton_Y0 B N K
  exact Subsingleton.elim _ _

lemma base_w : PtSSet.basepoint (B.nablaLevel (N + 1)) ≫ (diagCircleIso B N).inv =
    ptY B N ≫ ConstantPositiveRunCompletion.vertexChart (G B N circle) 0 0 := by
  ext K x
  change (diagCircleIso B N).inv.app K ((PtSSet.basepoint _).app K x) =
    (ConstantPositiveRunCompletion.vertexChart _ 0 0).app K ((ptY B N).app K x)
  rw [ConstantPositiveRunCompletion.vertexChart_app]
  exact ((((Dfun B N).map (circle.map _)).app K).map_point).symm

lemma pt_w : PtSSet.toStdZero _ ≫ ptY B N = iota B N ≫ (proj B N).app (op ⦋0⦌) := by
  ext K x
  have := subsingleton_Y0 B N K
  exact Subsingleton.elim _ _

lemma square_w : PtSSet.toStdZero _ ≫ PtSSet.basepoint (B.nablaLevel (N + 1)) =
    (iota B N ≫ ConstantPositiveRunCompletion.vertexChart (G B N pathObj) 0 0) ≫
      (diag.map (proj B N) ≫ (diagCircleIso B N).hom) := by
  rw [Category.assoc, reassoc_of% (ConstantPositiveRunCompletion.vertexChart_nat 0 0 (proj B N)).symm,
    ← Category.assoc (iota B N), ← pt_w, Category.assoc, ← reassoc_of% base_w,
    Iso.inv_hom_id, Category.comp_id]

/-- **Segal's delooping square**: `∇(B)_N → diag G(P)` over `pt → ∇(B)_{N+1}` is homotopy
cartesian (special `B`, `N ≥ 1`). -/
theorem nablaSquare_hc (hB : B.IsSpecial) (m : ℕ) :
    IsHomotopyCartesian sSetFact (PtSSet.basepoint (B.nablaLevel (m + 1 + 1)))
      (diag.map (proj B (m + 1)) ≫ (diagCircleIso B (m + 1)).hom) (PtSSet.toStdZero _)
      (iota B (m + 1) ≫ ConstantPositiveRunCompletion.vertexChart (G B (m + 1) pathObj) 0 0) (square_w B (m + 1)) := by
  have := isIso_smashIn_one B (m + 1)
  have := isIso_ptY B (m + 1)
  refine (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
    (ptY B (m + 1)) (𝟙 _) (diagCircleIso B (m + 1)).inv (iota B (m + 1)) (base_w B (m + 1))
    (by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
    (pt_w B (m + 1)) (by simp) (SSetW.isWeakEquivalence_of_isIso _)
    (SSetW.isWeakEquivalence_id _) (SSetW.isWeakEquivalence_of_isIso _)
    (SSetW.isWeakEquivalence_of_isIso _)).2 (vertex_hc_proj B hB m)

/-! ### Realization -/

lemma coordEquiv_symm_lift {K M : SSet.{u}} (g : K ⟶ M) (x : |K|) :
    (coordEquiv K M).symm (x, SSet.toTop.map g x) = SSet.toTop.map (lift (𝟙 K) g) x := by
  rw [Equiv.symm_apply_eq, coordEquiv_apply]
  refine Prod.ext ?_ ?_
  · change _ = SSet.toTop.map (fst K M) (SSet.toTop.map (lift (𝟙 K) g) x)
    rw [RestrictedEndRoofComparison.rz_comp_apply, lift_fst]
    show x = RestrictedEndRoofComparison.rz (𝟙 K) x
    simp [RestrictedEndRoofComparison.rz]
  · change _ = SSet.toTop.map (snd K M) (SSet.toTop.map (lift (𝟙 K) g) x)
    rw [RestrictedEndRoofComparison.rz_comp_apply, lift_snd]

/-- The point of `|Δ[0]|`. -/
abbrev z₀ : |(Δ[0] : SSet.{u})| := stdSimplexHomeo 0 (default : stdSimplex ℝ (Fin 1))

lemma intervalHomeo_vertex (i : Fin 2) (t : I)
    (ht : Spectrum.intervalHomeo.{u} t = simplex ((CircleQuotient.vertex.{u} i).app _
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) (default : stdSimplex ℝ (Fin 1)))
    (x : |PtSSet.toSSet.obj (B.nablaLevel N)|) :
    (coordEquiv _ _).symm (x, Spectrum.intervalHomeo t) =
      SSet.toTop.map (lift (𝟙 _) (PtSSet.toStdZero _ ≫ CircleQuotient.vertex i)) x := by
  rw [← coordEquiv_symm_lift]
  congr 2
  rw [ht, ← simplex_naturality, Functor.map_comp, ConcreteCategory.comp_apply]
  congr 1
  exact Subsingleton.elim _ _

/-- **The realized adjoint structure maps of `∇(B)` are weak homotopy equivalences in positive
levels** (special `B`). -/
theorem realAdjoint_nabla_weak (hB : B.IsSpecial) (m : ℕ) :
    IsWeakHomotopyEquivalence (B.nabla.realAdjoint (m + 1)) := by
  set N := m + 1
  have hHC := (RestrictedEndRoofComparison.isHomotopyCartesian_iff_realized _ _ _ _ _).1 (nablaSquare_hc B hB m)
  -- the weakly contractible corner
  set c := diagBase B N pathObj
  set κ := diag.map (pathAugDt B N).hom ≫ (MonadicBarRectification.Cyl.diagConstIso (pathAugDt B N).right).hom
  have hκ : SSetW.IsWeakEquivalence κ := weak_diag_pathAug B N
  have hcκ : IsIso (c ≫ κ) := by
    refine ⟨⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      ?_⟩⟩
    ext K x
    exact @Subsingleton.elim _ (subsingleton_Dt_of_n_eq_zero B N (FinPt.of 0) rfl K) _ _
  have hc : SSetW.IsWeakEquivalence c :=
    SSetW.IsWeakEquivalence.of_comp_left hκ (SSetW.isWeakEquivalence_of_isIso _)
  have hcq : c ≫ diag.map (proj B N) ≫ (diagCircleIso B N).hom =
      PtSSet.basepoint (B.nablaLevel (N + 1)) := by
    ext K x
    exact (((Dfun B N).map (pathProj.app K)).app K).map_point
  -- the homotopy
  let H : C(|PtSSet.toSSet.obj (B.nablaLevel N)| × I, |diag.obj (G B N pathObj)|) :=
    ⟨fun p => RestrictedEndRoofComparison.rz (tau B N) ((productHomeoOfCompact _ _).symm
        (p.1, Spectrum.intervalHomeo p.2)),
      (RestrictedEndRoofComparison.rz (tau B N)).continuous.comp ((productHomeoOfCompact _ _).symm.continuous.comp
        (continuous_fst.prodMk (Spectrum.intervalHomeo.continuous.comp continuous_snd)))⟩
  refine isWeakHomotopyEquivalence_loop _ _ _ _ _ hHC z₀ z₀ (RestrictedEndRoofComparison.rz c) hc rfl ?_ H ?_ ?_ _ ?_
  · change RestrictedEndRoofComparison.rz _ (RestrictedEndRoofComparison.rz c z₀) = _
    rw [RestrictedEndRoofComparison.rz_comp_apply, hcq]
  · intro x
    change RestrictedEndRoofComparison.rz (tau B N) ((coordEquiv _ _).symm (x, Spectrum.intervalHomeo 0)) = _
    rw [intervalHomeo_vertex B N 1 0 Spectrum.intervalHomeo_zero, RestrictedEndRoofComparison.rz_comp_apply,
      vtx_one_tau, ← RestrictedEndRoofComparison.rz_comp_apply]
    exact congrArg _ (Subsingleton.elim _ _)
  · intro x
    change RestrictedEndRoofComparison.rz (tau B N) ((coordEquiv _ _).symm (x, Spectrum.intervalHomeo 1)) = _
    rw [intervalHomeo_vertex B N 0 1 Spectrum.intervalHomeo_one, RestrictedEndRoofComparison.rz_comp_apply,
      vtx_zero_tau]
  · intro x t
    have key := congrArg (fun φ => (SSet.toTop.map φ)
      ((productHomeoOfCompact _ _).symm (x, Spectrum.intervalHomeo t))) (tau_comp_proj B N)
    exact key.symm.trans (RestrictedEndRoofComparison.rz_comp_apply (tau B N) _ _).symm

end SegalOmega

/-- **`∇(B)` is a positive `Ω`-spectrum for special `B`** (BF Theorem 4.2 / Segal
Proposition 1.4). -/
theorem nabla_isPositiveOmegaSpectrum (B : GammaSpace.{u}) (hB : B.IsSpecial) :
    IsPositiveOmegaSpectrum (nablaFunctor.obj B) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact SegalOmega.realAdjoint_nabla_weak B hB m

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
