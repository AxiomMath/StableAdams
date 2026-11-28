module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Delooping
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.LongExactSequence
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.Additive
public import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.Complete
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.IntegersDegreeOne
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ContractibleTotalSpace
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.LoopShift
public import StableAdams.Algebra.Homology.ConcentratedHomology
public import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.Connectivity
public import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.PrincipalFibration
public import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.StableRange
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
public import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivityPredicate
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `𝔽_p`-completion of `K(ℤ, n)`

* `subsingleton_moore_V_of_conn`, **`completion_conn`**: the completion of a connected Kan complex
  with `π_{j+1} = 1` for `j < c` has one component and `π_{j+1} = 1` for `j < c`;
* `PCAll p G`: for a simplicial module `G`, the unit `U G ⟶ (U G)^∧_p` induces
  `π_{k+1}(U G) ⊗ ℤ_p ≅ π_{k+1}((U G)^∧_p)` in every degree (`PCAt` at the zero vertex);
* `PCAll.of_weq`, `PCAll.of_conc`: invariance under weak equivalences, and for `G` with Moore
  homology concentrated in degree `m` the reduction to `K(A, m) = Γ(A[m])`, `A ≅ H_m(N G)`;
* `PCAll.deloop`: `PCAll` for `Ω G` gives `PCAll` for `G` when `H₀ G = H₁ G = 0`;
* **`pcAll_KZq`**: `K(ℤ, 1)`; **`pcAll_emZ`**: `K(ℤ, n + 1)` for every `n`.
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
  StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence SSet.modelCategoryQuillen StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.ModP.Circle StableAdams.ArithmeticFractureSquare.BKCoefficient
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.BKCompleteness.Base

local notation "UU" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### Connectivity of the completion -/

section Conn

variable (R : Type u) [CommRing R]

/-- **Reduced homology vanishes below the connectivity.** -/
theorem subsingleton_moore_V_of_conn (X : SSet.{u}) [KanComplex X] (x₀ : X _⦋0⦌) (c : ℕ)
    (h0 : Subsingleton X.π₀) (h : ∀ j < c, ∀ x : X _⦋0⦌, Subsingleton (KanCx.π X (j + 1) x))
    (k : ℕ) (hk : k ≤ c) : Subsingleton ((moore (V R X)).homology k) := by
  let f := stdSimplex.isTerminalObj₀.from X
  have hc : IsConnectedMap (c + 1) f :=
    { surjective_π₀ := fun _ => ⟨π₀.mk x₀, Subsingleton.elim _ _⟩
      injective_π₀ := fun _ _ _ _ => Subsingleton.elim _ _
      bijective_π := fun j x hj => by
        have := h j (by omega) x
        have := subsingleton_π_stdSimplex_zero (j + 1) (f.app _ x)
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
      surjective_π := fun j x _ => by
        have := subsingleton_π_stdSimplex_zero (j + 1) (f.app _ x)
        exact fun _ => ⟨1, Subsingleton.elim _ _⟩ }
  have hH := StableAdams.ConnectiveComplexKTheory.Connectivity.ConnectedMapHomologyConnectivity.piToHomologyConnectivity R (c + 1) f hc
  have hiso := (mooreHomology_Vmap R f (x₀ := x₀) rfl k).1 (hH.isIso k (by omega))
  have hZ := (isZero_moore_homology_V_stdSimplex_zero_gen R k).of_iso (asIso
    (HomologicalComplex.homologyMap ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} R)).map
      (Vmap R f)) k))
  exact subsingleton_of_isZero hZ

end Conn

variable (p : ℕ) [hp : Fact p.Prime]

/-- **The completion preserves connectivity**: if `X` is connected with `π_{j+1} = 1` for
`j < c`, so is `X^∧_p`. -/
theorem completion_conn (X : SSet.{u}) [KanComplex X] [KanComplex ((Cp.{u} p).obj X)]
    (x₀ : X _⦋0⦌) (c : ℕ) (h0 : Subsingleton X.π₀)
    (h : ∀ j < c, ∀ x : X _⦋0⦌, Subsingleton (KanCx.π X (j + 1) x)) :
    Subsingleton ((Cp.{u} p).obj X).π₀ ∧
      ∀ j < c, ∀ v, Subsingleton (KanCx.π ((Cp.{u} p).obj X) (j + 1) v) :=
  tot_connected_int (R := Fp.{u} p) (fp_intSurj p) X x₀ c
    (subsingleton_moore_V_of_conn (Fp.{u} p) X x₀ c h0 h)

/-! ### `PCAll` -/

section PCAll

variable {S : Type u} [CommRing S]

/-- **`PCAll p G`**: the unit of `U G` induces `π_{k+1}(U G) ⊗ ℤ_p ≅ π_{k+1}((U G)^∧_p)` for
every `k`, at the zero vertex. -/
def PCAll (G : SimplicialObject (ModuleCat.{u} S)) : Prop :=
  ∀ k : ℕ, PCAt p (UU G) (zeroV G) k (mul_comm_π_U G k (zeroV G))
    (mul_comm_π_completion (Fp.{u} p) G k)

/-- **Invariance under weak equivalences.** -/
theorem PCAll.of_weq {G H : SimplicialObject (ModuleCat.{u} S)} (f : G ⟶ H)
    (hf : SSetW.IsWeakEquivalence (Umap f)) : PCAll p G ↔ PCAll p H := by
  have hv := Umap_zeroV f
  have hC : ∀ k (a b : KanCx.π ((Cp.{u} p).obj (UU H)) (k + 1)
      (vC p _ ((Umap f).app _ (zeroV G)))), a * b = b * a := by
    rw [hv]
    exact mul_comm_π_completion (Fp.{u} p) H
  refine forall_congr' fun k => ?_
  refine (PCAt.of_weq p (Umap f) hf (zeroV G) k _ _ (mul_comm_π_U H k _) (hC k)).trans ?_
  exact ⟨PCAt.congr_vertex p (UU H) hv k _ _ _ _, PCAt.congr_vertex p (UU H) hv.symm k _ _ _ _⟩

/-- Invariance under isomorphisms. -/
theorem PCAll.of_iso {G H : SimplicialObject (ModuleCat.{u} S)} (e : G ≅ H) :
    PCAll p G ↔ PCAll p H :=
  PCAll.of_weq p e.hom (by
    have : IsIso (Umap e.hom) := (Functor.isoWhiskerRight e (forget _)).isIso_hom
    exact SSetW.isWeakEquivalence_of_isIso _)

/-- **Concentrated homology**: if `H_k(N G) = 0` for `k ≠ m` and `A ≅ H_m(N G)`, then
`PCAll G ↔ PCAll K(A, m)`. -/
theorem PCAll.of_conc (G : SimplicialObject (ModuleCat.{u} S)) (m : ℕ)
    (hG : ∀ k ≠ m, Subsingleton ((moore G).homology k)) (A : ModuleCat.{u} S)
    (e : A ≅ (moore G).homology m) : PCAll p G ↔ PCAll p (emModule A m) := by
  have h1 := PCAll.of_weq p (EMC.truncLeg G m)
    (EMC.isWeakEquivalence_truncLeg fun k hk => hG k (by omega))
  have h2 := PCAll.of_weq p (EMC.projLeg G m) (EMC.isWeakEquivalence_projLeg hG)
  have := EMC.isIso_homologyMap_truncι (moore G) m m (fun h => absurd h (lt_irrefl _))
  let e' : (EMC.trunc (moore G) m).homology m ≅ A :=
    asIso (HomologicalComplex.homologyMap (EMC.truncι (moore G) m) m) ≪≫ e.symm
  have h3 := PCAll.of_iso p (CategoryTheory.Abelian.DoldKan.Γ.mapIso
    ((HomologicalComplex.single (ModuleCat.{u} S) (ComplexShape.down ℕ) m).mapIso e'))
  exact h1.symm.trans (h2.trans h3)

end PCAll

/-! ### Delooping -/

section Deloop

variable {S : Type u} [CommRing S] (G : SimplicialObject (ModuleCat.{u} S))

/-- **Delooping `PCAll`**: if `H₀ G = H₁ G = 0`, `PCAll` for `Ω G` gives `PCAll` for `G`. -/
theorem PCAll.deloop (hG0 : Subsingleton ((moore G).homology 0))
    (hG1 : Subsingleton ((moore G).homology 1)) : PCAll p (OG G) → PCAll p G := by
  intro h k
  rcases k with _ | k
  · have hU : ∀ x, Subsingleton (KanCx.π (UU G) (0 + 1) x) := fun x =>
      subsingleton_π_U_of G 0 hG1 x
    have h0 : Subsingleton (UU G).π₀ := (piZeroEquiv G).subsingleton
    have hC := (completion_conn p (UU G) (zeroV G) 1 h0 fun j hj x => by
      obtain rfl : j = 0 := by omega
      exact hU x).2 0 (by omega) (vC p _ (zeroV G))
    exact PCAt.of_subsingleton p _ _ 0 _ _ (hU _) hC
  · exact PCAt.deloopU p G hG0 hG1 k _ _ _ _ (h k)

end Deloop

/-! ### `K(ℤ, 1)` -/

section KZ1

/-- **`PCAt` for `K(ℤ, 1)` on `π_1`.** -/
theorem pcAt_KZq_zero : PCAt p UK.{u} (zeroV KZq.{u}) 0 (mul_comm_π_U KZq.{u} 0 _)
    (mul_comm_π_completion (Fp.{u} p) KZq.{u} 0) := by
  obtain ⟨e, he⟩ := exists_padicEquiv_MZ.{u} p
  let _ := commGroupOf UK.{u} (zeroV KZq.{u}) 0 (mul_comm_π_U KZq.{u} 0 _)
  let _ := commGroupOf ((Cp.{u} p).obj UK.{u}) _ 0 (mul_comm_π_completion (Fp.{u} p) KZq.{u} 0)
  let g : Additive (KanCx.π UK.{u} 1 (zeroV KZq.{u})) ≃+ ℤ :=
    (MulEquiv.toAdditive piOneUK.{u}).trans AddEquiv.ulift
  let e' : ℤ_[p] ≃+ Additive (KanCx.π ((Cp.{u} p).obj UK.{u}) (0 + 1) (vC p _ (zeroV KZq.{u}))) := e
  refine Zp.isZpComp_of_int (unitAdd p UK.{u} (zeroV KZq.{u}) 0 (mul_comm_π_U KZq.{u} 0 _)
    (mul_comm_π_completion (Fp.{u} p) KZq.{u} 0)) g e' ?_
  have hφ : (unitAdd p UK.{u} (zeroV KZq.{u}) 0 (mul_comm_π_U KZq.{u} 0 _)
    (mul_comm_π_completion (Fp.{u} p) KZq.{u} 0)).comp g.symm.toAddMonoidHom =
      e'.toAddMonoidHom.comp (Int.castAddHom ℤ_[p]) := by
    refine AddMonoidHom.ext_int ?_
    change Additive.ofMul (KanCx.mapπ (unitC p UK.{u}) rfl genUK.{u}) = e' ((1 : ℤ) : ℤ_[p])
    rw [Int.cast_one]
    exact he.symm
  intro a
  have := congrArg (fun φ => φ (g a)) hφ
  simpa using this

/-- **`K(ℤ, 1)`**: `PCAll` for the bar model. -/
theorem pcAll_KZq : PCAll p KZq.{u} := by
  intro k
  rcases k with _ | j
  · exact pcAt_KZq_zero p
  · exact PCAt.of_subsingleton p _ _ _ _ _ (subsingleton_π_UK j) (subsingleton_MZ_succ p j)

end KZ1

/-! ### `K(ℤ, n + 1)` -/

section KZn

/-- An additive equivalence of `ℤ`-modules (as `ULift ℤ`-modules) is linear. -/
def zlLinear {M N : Type u} [AddCommGroup M] [Module Zl.{u} M] [AddCommGroup N] [Module Zl.{u} N]
    (f : M ≃+ N) : M ≃ₗ[Zl.{u}] N :=
  { f with
    map_smul' := fun r x => by
      obtain ⟨n⟩ := r
      have h : (⟨n⟩ : Zl.{u}) = ((n : ℤ) : Zl.{u}) := by ext; simp
      simp only [AddEquiv.toFun_eq_coe, RingHom.id_apply]
      rw [h, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul] }

/-- The module `ℤ`. -/
abbrev ZM : ModuleCat.{u} Zl.{u} := ModuleCat.of Zl.{u} Zl.{u}

omit hp in
lemma conc_KZq : ∀ k ≠ 1, Subsingleton ((moore KZq.{u}).homology k) := by
  intro k hk
  rcases k with _ | _ | j
  · have := hEZ.{u}
    exact (piZeroEquiv KZq.{u}).symm.subsingleton
  · exact absurd rfl hk
  · have := subsingleton_π_UK.{u} j
    exact (vertexEquiv KZq.{u} (j + 1) (zeroV KZq.{u})).symm.subsingleton

/-- `H_1(N KZq) ≅ ℤ`. -/
def hOneKZq : ZM.{u} ≅ (moore KZq.{u}).homology 1 :=
  (zlLinear (MulEquiv.toAdditiveRight
    (((vertexMulEquiv KZq.{u} 0 (zeroV KZq.{u})).symm.trans piOneUK.{u})) :
      (moore KZq.{u}).homology 1 ≃+ Zl.{u}).symm).toModuleIso

/-- The loop shift `H_{j+1}(N (Ω G)) ≅ H_{j+2}(N G)`. -/
def loopShiftIso {S : Type u} [CommRing S] (G : SimplicialObject (ModuleCat.{u} S))
    (hG0 : Subsingleton ((moore G).homology 0)) (j : ℕ) :
    (moore G).homology (j + 2) ≅ (moore (OG G)).homology (j + 1) :=
  (LinearEquiv.ofBijective _ (StageTwo.loopShift_bijective G hG0 (j + 1) (by omega))).toModuleIso

/-- **`K(ℤ, n + 1)`**: `PCAll` for `Γ(ℤ[n + 1])`, every `n`. -/
theorem pcAll_emZ (n : ℕ) : PCAll p (emModule ZM.{u} (n + 1)) := by
  induction n with
  | zero => exact (PCAll.of_conc p KZq.{u} 1 conc_KZq ZM hOneKZq).1 (pcAll_KZq p)
  | succ n ih =>
    let G := emModule ZM.{u} (n + 2)
    have hG : ∀ k ≠ n + 2, Subsingleton ((moore G).homology k) := fun k hk =>
      subsingleton_of_isZero (isZero_emHomology ZM hk)
    have hG0 := hG 0 (by omega)
    have hG1 := hG 1 (by omega)
    have hΩ : ∀ k ≠ n + 1, Subsingleton ((moore (OG G)).homology k) := by
      intro k hk
      rcases k with _ | j
      · have := subsingleton_π₀_OG G hG0 hG1
        exact (piZeroEquiv (OG G)).symm.subsingleton
      · have := hG (j + 2) (by omega)
        exact (loopShiftIso G hG0 j).toLinearEquiv.toEquiv.symm.subsingleton
    have e : ZM.{u} ≅ (moore (OG G)).homology (n + 1) :=
      (emHomologySelf ZM (n + 2)).symm ≪≫ loopShiftIso G hG0 n
    exact PCAll.deloop p G hG0 hG1 ((PCAll.of_conc p (OG G) (n + 1) hΩ ZM e).2 ih)

end KZn

end StableAdams.ArithmeticFractureSquare.ModP
