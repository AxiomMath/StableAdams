module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strict naturality of the actual rigid fibre sequences

For actual structure maps of the rigid `GL` bars — rigid retractions `rigidRetrGL S R` and the
singleton projections `d_s = rigidProjGL S s` — the fibre sequences `Sing X_S^I → E_I^S → B_I` of
`RigidGLSphereBundle.HomotopyFiber` are strictly natural (equalities of simplicial maps;
realizations follow by functoriality):

* projection squares: `proj_retr`, `proj_d` (over the base map `dBase s = d_s ≫ π`);
* section squares for the zero section `zsec S = rigidInclGL (∅ ⊆ S)`: `zsec_proj` (it is a
  section), `zsec_retr`;
* base vertices: `dBase_y₀`;
* fibre square with the actual fibre map `fibProj` (the space map `rigidProjX`): `fib_d`.

No naturality is inferred from an objectwise weak equivalence; zero ranks and `S = ∅` are included.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} {I : Fin n → ℕ}

/-- The zero section `B_I = E_I^∅ ⟶ E_I^S`. -/
abbrev zsec (S : Finset (Fin n)) := rigidInclGL (I := I) (Finset.empty_subset S)

/-! ### Projection squares -/

theorem proj_retr (S R : Finset (Fin n)) :
    rigidRetrGL (I := I) S R ≫ rigidRetrGL R ∅ = rigidRetrGL S ∅ :=
  actBar_ext _ _ (fun _ _ _ => Prod.ext (Subsingleton.elim _ _) rfl) (fun _ _ _ => rfl)

/-- The base map of `d_s`: `B_I ⟶ B_{(i_s)}`. -/
abbrev dBase (s : Fin n) := rigidProjGL (I := I) ∅ s ≫ rigidRetrGL Finset.univ ∅

theorem proj_d (S : Finset (Fin n)) (s : Fin n) :
    rigidProjGL (I := I) S s ≫ rigidRetrGL Finset.univ ∅ = rigidRetrGL S ∅ ≫ dBase s :=
  actBar_ext _ _ (fun _ _ _ => Prod.ext (Subsingleton.elim _ _) rfl) (fun _ _ _ => rfl)

/-! ### Section squares -/

theorem zsec_proj (S : Finset (Fin n)) : zsec (I := I) S ≫ rigidRetrGL S ∅ = 𝟙 _ :=
  actBar_ext _ _ (fun _ _ _ => Prod.ext (Subsingleton.elim _ _) rfl) (fun _ _ _ => rfl)

theorem zsec_retr (S R : Finset (Fin n)) : zsec (I := I) S ≫ rigidRetrGL S R = zsec R := by
  refine actBar_ext _ _ (fun m e t => Prod.ext (funext fun s => Subtype.ext ?_) rfl) (fun _ _ _ => rfl)
  have h := fibX_empty_eq n I (x0 e t).1 s
  change (if decide (s ∈ R) then ((x0 e t).1 s).1 else sphBase (I s)) = ((x0 e t).1 s).1
  split_ifs
  · rfl
  · exact h.symm

/-! ### Base vertices -/

theorem dBase_y₀ (s : Fin n) : (dBase (I := I) s).app _ (y₀ n I) = y₀ 1 (singI (I := I) s) :=
  action_ext (ContinuousMap.ext fun _ => Prod.ext (Subsingleton.elim _ _) rfl)
    (bar_ext fun _ => funext fun i => i.elim0)

/-! ### Fibre squares -/

section Fibre

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G] [T2Space G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SequentialSpace H] [T2Space H]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem labs_actMap (α : ContRightAction X G) (β : ContRightAction Y H) (f : X → Y) (hf : Continuous f)
    (φ : G →* H) (hφ : Continuous φ) (hfφ : ∀ x g, f (α.act x g) = β.act (f x) (φ g)) {m : ℕ}
    (e : α.actionCat.singNerve _⦋m⦌) (t : Simp m) :
    labs H ((bundleProj β).app _ ((actMap α β f hf φ hφ hfφ).app _ e)) t =
      fun i => φ (labs G ((bundleProj α).app _ e) t i) := rfl

theorem labs_singBase {m : ℕ} (t : Simp m) : labs G ((barCat G).singBase PUnit.unit (op ⦋m⦌)) t = fun _ => 1 := by
  simp only [labs, ContArrowCat.singBase, sEquiv]
  rfl

end Fibre

variable (n I)

theorem labs_incl_rigid (S : Finset (Fin n)) {k : ℕ} (a : Untwist.singF (FibX n I S) _⦋k⦌) (t : Simp k) :
    labs _ ((bundleProj (rigidGL n I S)).app _ (((rigidUntwist n I S).incl (y₀ n I)).app _ a)) t = fun _ => 1 := by
  rw [bundleProj_incl_rigid, labs_singBase]

/-- The space map of `d_s` on fibres. -/
def fibProj (S : Finset (Fin n)) (s : Fin n) :
    TopCat.of (FibX n I S) ⟶ TopCat.of (FibX 1 (singI (I := I) s) Finset.univ) :=
  TopCat.ofHom ⟨rigidProjX S s, continuous_rigidProjX S s⟩

/-- **The fibre square of the singleton projection `d_s`**, over `dBase s` (which preserves the base vertex). -/
theorem fib_d (S : Finset (Fin n)) (s : Fin n) :
    (rigidUntwist n I S).incl (y₀ n I) ≫ rigidProjGL S s =
      TopCat.toSSet.map (fibProj n I S s) ≫ (rigidUntwist 1 (singI (I := I) s) Finset.univ).incl
        (y₀ 1 (singI (I := I) s)) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_)
  induction k using Opposite.rec with | op k =>
  obtain ⟨k⟩ := k
  refine action_ext (ContinuousMap.ext fun t => ?_) (bar_ext fun t => ?_)
  · exact (congrArg (Prod.map (rigidProjX S s) (fun _ => (1 : GLPlus 1 (singI (I := I) s))))
      (x0_incl_rigid n I S a t)).trans (x0_incl_rigid 1 (singI (I := I) s) Finset.univ ((TopCat.toSSet.map (fibProj n I S s)).app _ a) t).symm
  · refine (labs_actMap _ _ _ _ _ _ _ _ t).trans (funext fun i => ?_)
    exact ((congrArg (rigidProjHomGL s) (congrFun (labs_incl_rigid n I S a t) i)).trans (map_one _)).trans
      (congrFun (labs_incl_rigid 1 (singI (I := I) s) Finset.univ
        ((TopCat.toSSet.map (fibProj n I S s)).app _ a) t) i).symm

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
