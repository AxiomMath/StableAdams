module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Surjection
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ContractibleTotalSpace
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Product
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `𝔽_p`-completion of `K(A, n)` for finitely generated `A`

* `pcAll_of_acyclic`: a simplicial module with trivial Moore homology satisfies `PCAll`;
* `emModuleBiprodIso`: `Γ((V ⊞ W)[n]) ≅ Γ(V[n]) ⊞ Γ(W[n])`;
* `pcAll_emFree`: **`K(ℤ^r, n + 1)`**, by products;
* `Zp.psep_padicInt`, `Zp.psep_of_isZpComp_free`: `p`-adic separatedness of `ℤ_p^r`;
* `emH_natural`: `Γ(f[n])` induces `f` on `H_n` (through `emHomologySelf`);
* **`pcAll_emFG`**: **`K(A, n + 1)` for every finitely generated `ℤ`-module `A`**, through a
  surjection `K(ℤ^r, n + 1) ⟶ K(A, n + 1)` with free kernel and `PCAll.of_surj`;
* **`PCAll.of_conc_fg`**: every simplicial module with Moore homology concentrated in one positive
  degree, finitely generated there.
-/

open CategoryTheory Limits Opposite Simplicial TensorProduct

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.ModP.Circle

local notation "UU" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

variable (p : ℕ) [hp : Fact p.Prime]

/-! ### Acyclic modules -/

theorem pcAll_of_acyclic {S : Type u} [CommRing S] (G : SimplicialObject (ModuleCat.{u} S))
    (h : ∀ j, Subsingleton ((moore G).homology j)) : PCAll p G := by
  intro k
  have hU : ∀ (j : ℕ) (x : (UU G) _⦋0⦌), Subsingleton (KanCx.π (UU G) (j + 1) x) := fun j x =>
    subsingleton_π_U_of G j (h (j + 1)) x
  have h0 : Subsingleton (UU G).π₀ := by
    have := h 0
    exact (piZeroEquiv G).subsingleton
  exact PCAt.of_subsingleton p _ _ _ _ _ (hU k _)
    (subsingleton_π_completion_of_contractible p (UU G) h0 hU (zeroV G) k _)

/-! ### Products of Eilenberg–Mac Lane modules -/

section Biprod

variable {S : Type u} [CommRing S]

/-- `Γ((V ⊞ W)[n]) ≅ Γ(V[n]) ⊞ Γ(W[n])`. -/
def emModuleBiprodIso (V W : ModuleCat.{u} S) (n : ℕ) :
    emModule (V ⊞ W) n ≅ emModule V n ⊞ emModule W n :=
  letI F := HomologicalComplex.single (ModuleCat.{u} S) (ComplexShape.down ℕ) n ⋙
    (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} S)).inverse
  haveI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  F.mapBiprod V W

end Biprod

/-- `ℤ^r` as a module. -/
abbrev ZF (r : ℕ) : ModuleCat.{u} Zl.{u} := ModuleCat.of Zl.{u} (Fin r → Zl.{u})

/-- `ℤ^{r+1} ≅ ℤ^r ⊞ ℤ`. -/
def zfSuccIso (r : ℕ) : ZF.{u} (r + 1) ≅ ZF.{u} r ⊞ ZM.{u} :=
  (LinearEquiv.toModuleIso ((Fin.consLinearEquiv Zl.{u} (fun _ : Fin (r + 1) => Zl.{u})).symm.trans
    (LinearEquiv.prodComm Zl.{u} _ _))) ≪≫ (ModuleCat.biprodIsoProd (ZF.{u} r) ZM.{u}).symm

/-- **`K(ℤ^r, n + 1)`.** -/
theorem pcAll_emFree (n r : ℕ) : PCAll p (emModule (ZF.{u} r) (n + 1)) := by
  induction r with
  | zero =>
    refine pcAll_of_acyclic p _ fun j => ?_
    rcases eq_or_ne j (n + 1) with rfl | hj
    · have : Subsingleton (ZF.{u} 0) := inferInstanceAs (Subsingleton (Fin 0 → Zl.{u}))
      exact (emHomologySelf (ZF.{u} 0) (n + 1)).toLinearEquiv.toEquiv.subsingleton
    · exact subsingleton_of_isZero (isZero_emHomology _ hj)
  | succ r ih =>
    have e := (CategoryTheory.Abelian.DoldKan.Γ.mapIso
      ((HomologicalComplex.single (ModuleCat.{u} Zl.{u}) (ComplexShape.down ℕ) (n + 1)).mapIso
        (zfSuccIso r))) ≪≫ emModuleBiprodIso (ZF.{u} r) ZM.{u} (n + 1)
    exact (PCAll.of_iso p e).2 (PCAll.biprod _ _ p ih (pcAll_emZ p n))

/-! ### `p`-adic separatedness of `ℤ_p^r` -/

namespace Zp

variable {p}

lemma psep_padicInt : PSep (p := p) ℤ_[p] := by
  intro x hx
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  obtain ⟨y, rfl⟩ := hx n
  rw [map_nsmul, map_zero, nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

omit hp in
lemma psep_pi {ι : Type*} {H : Type*} [AddCommGroup H] (h : PSep (p := p) H) :
    PSep (p := p) (ι → H) := by
  intro x hx
  funext i
  refine h (x i) fun k => ?_
  obtain ⟨y, hy⟩ := hx k
  exact ⟨y i, by rw [← hy]; rfl⟩

omit hp in
lemma psep_of_addEquiv {H H' : Type*} [AddCommGroup H] [AddCommGroup H'] (e : H ≃+ H')
    (h : PSep (p := p) H) : PSep (p := p) H' := by
  intro x hx
  refine e.symm.injective ((h (e.symm x) fun k => ?_).trans (map_zero e.symm).symm)
  obtain ⟨y, hy⟩ := hx k
  exact ⟨e.symm y, by rw [← map_nsmul, hy]⟩

/-- `(ℤ^r) ⊗ ℤ_p ≅ ℤ_p^r` is `p`-adically separated. -/
lemma psep_tensor_free (r : ℕ) : PSep (p := p) ((Fin r → ℤ) ⊗[ℤ] ℤ_[p]) :=
  psep_of_addEquiv ((TensorProduct.piScalarRight ℤ ℤ ℤ_[p] (Fin r)).toAddEquiv.symm.trans
    (TensorProduct.comm ℤ ℤ_[p] (Fin r → ℤ)).toAddEquiv) (psep_pi psep_padicInt)

/-- **The target of a `p`-adic completion map with free finitely generated source is `p`-adically
separated.** -/
lemma psep_of_isZpComp_free {A H : Type*} [AddCommGroup A] [AddCommGroup H] {f : A →+ H}
    (h : IsZpComp p f) {r : ℕ} (e : A ≃+ (Fin r → ℤ)) : PSep (p := p) H := by
  obtain ⟨v, -⟩ := h
  exact psep_of_addEquiv (((TensorProduct.congr e.toIntLinearEquiv
    (LinearEquiv.refl ℤ ℤ_[p])).toAddEquiv.symm).trans v) (psep_tensor_free r)

end Zp

/-- `ℤ^r ≃+ (Fin r → ℤ)`. -/
def zfAddEquiv (r : ℕ) : ZF.{u} r ≃+ (Fin r → ℤ) := AddEquiv.piCongrRight fun _ => AddEquiv.ulift

/-- `π_{n+1} K(ℤ^r, n+1) ≃+ ℤ^r`. -/
def piEmFree (n r : ℕ) : Additive (KanCx.π (UU (emModule (ZF.{u} r) (n + 1))) (n + 1)
    (zeroV (emModule (ZF.{u} r) (n + 1)))) ≃+ (Fin r → ℤ) :=
  (MulEquiv.toAdditiveLeft (vertexMulEquiv (emModule (ZF.{u} r) (n + 1)) n
    (zeroV (emModule (ZF.{u} r) (n + 1))))).trans
    ((emHomologySelf (ZF.{u} r) (n + 1)).toLinearEquiv.toAddEquiv.trans (zfAddEquiv r))

/-- **`π_{n+1}((K(ℤ^r, n+1))^∧_p)` is `p`-adically separated.** -/
theorem sepAt_emFree (n r : ℕ) : SepAt p (emModule (ZF.{u} r) (n + 1)) n := by
  let _ := commGroupOf (UU (emModule (ZF.{u} r) (n + 1))) (zeroV _) n
    (mul_comm_π_U (emModule (ZF.{u} r) (n + 1)) n (zeroV _))
  let _ := commGroupOf ((Cp.{u} p).obj (UU (emModule (ZF.{u} r) (n + 1)))) _ n
    (mul_comm_π_completion (Fp.{u} p) (emModule (ZF.{u} r) (n + 1)) n)
  exact Zp.psep_of_isZpComp_free (pcAll_emFree p n r n) (piEmFree n r)

/-! ### Naturality of `H_n Γ(V[n]) ≅ V` -/

section Nat

variable {S : Type u} [CommRing S]

/-- `Γ(f[n])`. -/
abbrev emMap {V W : ModuleCat.{u} S} (f : V ⟶ W) (n : ℕ) : emModule V n ⟶ emModule W n :=
  CategoryTheory.Abelian.DoldKan.Γ.map
    ((HomologicalComplex.single (ModuleCat.{u} S) (ComplexShape.down ℕ) n).map f)

/-- **`Γ(f[n])` induces `f` on `H_n`.** -/
lemma emH_natural {V W : ModuleCat.{u} S} (f : V ⟶ W) (n : ℕ) :
    HomologicalComplex.homologyMap ((AlgebraicTopology.normalizedMooreComplex
      (ModuleCat.{u} S)).map (emMap f n)) n ≫ (emHomologySelf W n).hom =
      (emHomologySelf V n).hom ≫ f := by
  have h1 := CategoryTheory.Abelian.DoldKan.equivalence.counitIso.hom.naturality
    ((HomologicalComplex.single (ModuleCat.{u} S) (ComplexShape.down ℕ) n).map f)
  have h2 := congrArg (fun φ => HomologicalComplex.homologyMap φ n) h1
  simp only [HomologicalComplex.homologyMap_comp, Functor.id_map] at h2
  have h3 := HomologicalComplex.singleObjHomologySelfIso_hom_naturality (ComplexShape.down ℕ) n f
  change _ ≫ HomologicalComplex.homologyMap (CategoryTheory.Abelian.DoldKan.equivalence.counitIso.hom.app
      (shiftV W n)) n ≫ (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) n W).hom =
    (HomologicalComplex.homologyMap (CategoryTheory.Abelian.DoldKan.equivalence.counitIso.hom.app
      (shiftV V n)) n ≫ (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) n V).hom) ≫ f
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h3).trans (Category.assoc _ _ _).symm))

end Nat

/-! ### The kernel of `Γ(π[n])` for a surjection `π` -/

section Ker

variable {S : Type u} [CommRing S]

lemma emMap_surjective {V W : ModuleCat.{u} S} (f : V ⟶ W) (hf : Function.Surjective f.hom)
    (n : ℕ) (k : SimplexCategoryᵒᵖ) : Function.Surjective ((emMap f n).app k).hom := by
  have h1 : Epi ((HomologicalComplex.single (ModuleCat.{u} S) (ComplexShape.down ℕ) n).map f) := by
    refine HomologicalComplex.epi_of_epi_f _ fun i => ?_
    rcases eq_or_ne i n with rfl | hi
    · rw [HomologicalComplex.single_map_f_self]
      have : Epi f := (ModuleCat.epi_iff_surjective f).2 hf
      infer_instance
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) n W i hi).epi _
  have h2 : Epi (emMap f n) := by
    change Epi ((CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} S)).inverse.map _)
    infer_instance
  exact (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app _).1 h2 k)

variable {V W : ModuleCat.{u} S} (f : V ⟶ W) (hf : Function.Surjective f.hom) (n : ℕ)

include hf in
/-- The short exact sequence of Moore complexes of `ker Γ(f[n]) → Γ(V[n]) → Γ(W[n])`. -/
lemma emKer_shortExact : (Base.mooreSC (emMap f n)).ShortExact :=
  Base.mooreSC_shortExact (emMap_surjective f hf n)

include hf in
/-- **The kernel is concentrated in degree `n`.** -/
theorem emKer_conc (j : ℕ) (hj : j ≠ n) :
    Subsingleton ((moore (kerObj (emMap f n))).homology j) := by
  have hS := emKer_shortExact f hf n
  have hE : ∀ i ≠ n, Subsingleton ((moore (emModule V n)).homology i) := fun i hi =>
    subsingleton_of_isZero (isZero_emHomology V hi)
  have hW : ∀ i ≠ n, Subsingleton ((moore (emModule W n)).homology i) := fun i hi =>
    subsingleton_of_isZero (isZero_emHomology W hi)
  -- `H_n(Γ f)` is surjective
  have hg : Function.Surjective (HomologicalComplex.homologyMap
      ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} S)).map (emMap f n)) n).hom := by
    have h := emH_natural f n
    intro y
    obtain ⟨x, hx⟩ := hf ((emHomologySelf W n).hom.hom y)
    refine ⟨(emHomologySelf V n).inv.hom x, (emHomologySelf W n).toLinearEquiv.injective ?_⟩
    have h' := congrArg (fun φ => φ.hom ((emHomologySelf V n).inv.hom x)) h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h'
    change (emHomologySelf W n).hom.hom _ = (emHomologySelf W n).hom.hom y
    rw [h', ← hx]
    change f.hom (((emHomologySelf V n).inv ≫ (emHomologySelf V n).hom).hom x) = _
    rw [Iso.inv_hom_id]
    rfl
  have hinj : ∀ i, Subsingleton ((moore (emModule W n)).homology (i + 1)) →
      Function.Injective (HomologicalComplex.homologyMap (Base.mooreSC (emMap f n)).f i).hom := by
    intro i hi
    rw [← LinearMap.ker_eq_bot, Base.ker_homologyMap_f hS, LinearMap.range_eq_bot]
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  rcases Nat.lt_or_ge j n with h | h
  · rcases eq_or_ne (j + 1) n with h1 | h1
    · -- `j + 1 = n`: the connecting map vanishes since `H_n(Γ f)` is onto
      subst h1
      refine ⟨fun a b => ?_⟩
      have hδ : ∀ y, (hS.δ (j + 1) j rfl).hom y = 0 := by
        intro y
        have : y ∈ LinearMap.ker (hS.δ (j + 1) j rfl).hom := by
          rw [Base.ker_δ hS]
          obtain ⟨x, rfl⟩ := hg y
          exact ⟨x, rfl⟩
        exact this
      have hall : ∀ c : (moore (kerObj (emMap f (j + 1)))).homology j, c = 0 := by
        intro c
        have : c ∈ LinearMap.ker (HomologicalComplex.homologyMap (Base.mooreSC (emMap f (j + 1))).f j).hom := by
          have := hE j (by omega)
          exact Subsingleton.elim _ _
        rw [Base.ker_homologyMap_f hS] at this
        obtain ⟨y, rfl⟩ := this
        exact hδ y
      rw [hall a, hall b]
    · have := hE j hj
      exact (hinj j (hW (j + 1) h1)).subsingleton
  · have := hE j hj
    exact (hinj j (hW (j + 1) (by omega))).subsingleton

include hf in
/-- **`H_n` of the kernel is the kernel.** -/
def emKerTop : (moore (kerObj (emMap f n))).homology n ≃ₗ[S] LinearMap.ker f.hom := by
  have hS := emKer_shortExact f hf n
  have hinj : Function.Injective
      (HomologicalComplex.homologyMap (Base.mooreSC (emMap f n)).f n).hom := by
    rw [← LinearMap.ker_eq_bot, Base.ker_homologyMap_f hS, LinearMap.range_eq_bot]
    have := subsingleton_of_isZero (isZero_emHomology W (show n + 1 ≠ n by omega))
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  let g := (HomologicalComplex.homologyMap
    ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} S)).map (emMap f n)) n).hom
  have hnat : ∀ x, (emHomologySelf W n).hom.hom (g x) = f.hom ((emHomologySelf V n).hom.hom x) :=
    fun x => congrArg (fun φ => φ.hom x) (emH_natural f n)
  let eK : LinearMap.ker g ≃ₗ[S] LinearMap.ker f.hom :=
    { toFun := fun x => ⟨(emHomologySelf V n).hom.hom x.1, by
        rw [LinearMap.mem_ker, ← hnat, LinearMap.mem_ker.1 x.2, map_zero]⟩
      invFun := fun y => ⟨(emHomologySelf V n).inv.hom y.1, by
        rw [LinearMap.mem_ker]
        apply (emHomologySelf W n).toLinearEquiv.injective
        change (emHomologySelf W n).hom.hom (g _) = (emHomologySelf W n).hom.hom 0
        rw [hnat, map_zero]
        change f.hom (((emHomologySelf V n).inv ≫ (emHomologySelf V n).hom).hom y.1) = 0
        rw [Iso.inv_hom_id]
        exact y.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun c x => Subtype.ext (map_smul _ _ _)
      left_inv := fun x => Subtype.ext (by
        change (((emHomologySelf V n).hom ≫ (emHomologySelf V n).inv).hom x.1) = x.1
        rw [Iso.hom_inv_id]; rfl)
      right_inv := fun y => Subtype.ext (by
        change (((emHomologySelf V n).inv ≫ (emHomologySelf V n).hom).hom y.1) = y.1
        rw [Iso.inv_hom_id]; rfl) }
  exact ((LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _
    (Base.ker_homologyMap_g hS n).symm)).trans eK

end Ker

/-! ### Submodules of `ℤ^r` are free -/

/-- **A submodule of `ℤ^r` is isomorphic to some `ℤ^{r'}`.** -/
theorem exists_free_of_submodule (r : ℕ) (N : Submodule Zl.{u} (Fin r → Zl.{u})) :
    ∃ r' : ℕ, Nonempty (N ≃ₗ[Zl.{u}] (Fin r' → Zl.{u})) := by
  let Φ := zfAddEquiv.{u} r
  let N' : Submodule ℤ (Fin r → ℤ) := (N.toAddSubgroup.map Φ.toAddMonoidHom).toIntSubmodule
  obtain ⟨r', b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin r)) N'
  let e1 : N ≃+ N' := Φ.addSubgroupMap N.toAddSubgroup
  let e2 : N' ≃+ (Fin r' → ℤ) := b.equivFun.toAddEquiv
  exact ⟨r', ⟨zlLinear ((e1.trans e2).trans (zfAddEquiv.{u} r').symm)⟩⟩

/-! ### Finitely generated groups -/

/-- **`K(A, n + 1)` for a finitely generated `ℤ`-module `A`.** -/
theorem pcAll_emFG (n : ℕ) (A : ModuleCat.{u} Zl.{u}) [Module.Finite Zl.{u} A] :
    PCAll p (emModule A (n + 1)) := by
  obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' Zl.{u} A
  let f : ZF.{u} r ⟶ A := ModuleCat.ofHom π
  have hf : Function.Surjective f.hom := hπ
  have hK := emKer_conc f hf (n + 1)
  obtain ⟨r', ⟨e⟩⟩ := exists_free_of_submodule.{u} r (LinearMap.ker π)
  let iso : ZF.{u} r' ≅ (moore (kerObj (emMap f (n + 1)))).homology (n + 1) :=
    (e.symm.trans (emKerTop f hf (n + 1)).symm).toModuleIso
  have pK := (PCAll.of_conc p (kerObj (emMap f (n + 1))) (n + 1) hK (ZF.{u} r') iso).2
    (pcAll_emFree p n r')
  exact PCAll.of_surj p (emMap f (n + 1)) (emMap_surjective f hf (n + 1)) n
    (fun j hj => subsingleton_of_isZero (isZero_emHomology _ hj))
    (fun j hj => subsingleton_of_isZero (isZero_emHomology _ hj)) hK (pcAll_emFree p n r) pK
    (sepAt_emFree p n r)

/-- **Concentrated, finitely generated simplicial modules**: if `H_j(N G) = 0` for `j ≠ n + 1`
and `H_{n+1}(N G)` is finitely generated, then `PCAll G`. -/
theorem PCAll.of_conc_fg (G : SimplicialObject (ModuleCat.{u} Zl.{u})) (n : ℕ)
    (hG : ∀ j ≠ n + 1, Subsingleton ((moore G).homology j))
    [Module.Finite Zl.{u} ((moore G).homology (n + 1))] : PCAll p G :=
  (PCAll.of_conc p G (n + 1) hG _ (Iso.refl _)).2 (pcAll_emFG p n _)

end StableAdams.ArithmeticFractureSquare.ModP
