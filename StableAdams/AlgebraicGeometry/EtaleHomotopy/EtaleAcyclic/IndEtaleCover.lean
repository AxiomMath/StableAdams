module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.MultiPointedNeighborhood
public import StableAdams.AlgebraicGeometry.Limits.FilteredColimitDescent
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicGeometry.Morphisms.StandardEtaleRefinement
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.Refinement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid acyclic ind-étale cover of an affine scheme

For a ring `A : Type u`, take as geometric points `Ω p = (κ(p))^alg` for every prime `p` of `A`.
The **rigid cover** `Ã := colim_{N} N.R` is the filtered colimit over multi-pointed étale
neighbourhoods `MultiNbhd.Obj A Ω`. These are étale `A`-algebras with a lift of every point.

* every stage `Spec N.R ⟶ Spec A` is étale and **surjective** (`surjective_stage`), since it has a
  point over every prime;
* the points assemble to `χ p : Ã → Ω p`;
* **`isEtaleAcyclic`**: `Spec Ã` is étale acyclic (Hübner–Schmidt, Prop. 7.12, in rigidified form).
  A cover of `Spec Ã` is refined by finitely many standard étale charts
  (`exists_standard_refinement`), and their pairs descend to one stage
  (`ColimitDescent.exists_stage_pair`). The points `χ p` lift to the charts, so the product of the
  descended charts is a multi-pointed neighbourhood. Its colimit map then splits the cover.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace RigidCoverRing

variable (A : Type u) [CommRing A]

/-- The geometric point over `p`. -/
abbrev Ωp (p : PrimeSpectrum A) : Type u := AlgebraicClosure p.asIdeal.ResidueField

/-- Multi-pointed étale neighbourhoods with all primes as points. -/
abbrev Obj := MultiNbhd.Obj A (Ωp A)

/-- The ring diagram. -/
@[simps]
def diagram : Obj A ⥤ CommRingCat.{u} where
  obj N := CommRingCat.of N.R
  map f := CommRingCat.ofHom f.u.toRingHom

/-- **The rigid cover** `Ã`. -/
abbrev Atil : CommRingCat.{u} := ColimitDescent.Col (diagram A)

variable {A}

/-- The stage maps. -/
abbrev toAtil (N : Obj A) : N.R →+* Atil A := ColimitDescent.ιc (diagram A) N

lemma toAtil_map {M N : Obj A} (f : M ⟶ N) (x : M.R) : toAtil N (f.u x) = toAtil M x :=
  ColimitDescent.ιc_map (diagram A) f x

variable (A) in
/-- The point cocone over `p`. -/
def pointCocone (p : PrimeSpectrum A) : Cocone (diagram A) where
  pt := CommRingCat.of (Ωp A p)
  ι := { app := fun N => CommRingCat.ofHom (N.φ p).toRingHom
         naturality := fun M N f => by ext x; exact f.comm p x }

/-- **The points** `χ p : Ã → Ω p`. -/
def χ (p : PrimeSpectrum A) : Atil A →+* Ωp A p :=
  (colimit.desc (diagram A) (pointCocone A p)).hom

@[simp] lemma χ_toAtil (p : PrimeSpectrum A) (N : Obj A) (x : N.R) :
    χ p (toAtil N x) = N.φ p x :=
  congrArg (fun g => g.hom x) (colimit.ι_desc (pointCocone A p) N)

instance : Nonempty (Obj A) := IsFiltered.nonempty

/-- A chosen stage. -/
def N₀ : Obj A := Classical.arbitrary _

instance : Algebra A (Atil A) :=
  ((toAtil (N₀ (A := A))).comp (algebraMap A (N₀ (A := A)).R)).toAlgebra

lemma algebraMap_eq (N : Obj A) (a : A) : algebraMap A (Atil A) a = toAtil N (algebraMap A N.R a) := by
  obtain ⟨L, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs (N₀ (A := A)) N
  change toAtil _ (algebraMap A _ a) = _
  rw [← toAtil_map f, ← toAtil_map g, f.u.commutes, g.u.commutes]

/-- A ring map with a prime over every prime gives a surjective `Spec` map. -/
lemma surjective_spec_of {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (h : ∀ p : PrimeSpectrum R, ∃ q : PrimeSpectrum S, PrimeSpectrum.comap φ.hom q = p) :
    Surjective (Spec.map φ) :=
  ⟨fun z => by obtain ⟨q, hq⟩ := h z; exact ⟨q, hq⟩⟩

lemma ker_point (p : PrimeSpectrum A) :
    RingHom.ker (algebraMap A (Ωp A p)) = p.asIdeal := by
  rw [IsScalarTower.algebraMap_eq A p.asIdeal.ResidueField (Ωp A p), ← RingHom.comap_ker,
    (RingHom.injective_iff_ker_eq_bot _).mp (algebraMap p.asIdeal.ResidueField (Ωp A p)).injective,
    ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]

/-- **Every stage is surjective over `Spec A`.** -/
theorem surjective_stage (N : Obj A) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap A N.R))) := by
  refine surjective_spec_of _ fun p => ⟨⟨RingHom.ker (N.φ p).toRingHom, RingHom.ker_isPrime _⟩, ?_⟩
  ext1
  change Ideal.comap (algebraMap A N.R) (RingHom.ker (N.φ p).toRingHom) = p.asIdeal
  rw [RingHom.comap_ker]
  convert ker_point p using 2
  ext a
  exact (N.φ p).commutes a

instance etale_stage (N : Obj A) : Etale (Spec.map (CommRingCat.ofHom (algebraMap A N.R))) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
/-! ### Acyclicity -/

lemma pair_ext {R : Type u} [CommRing R] {P₁ P₂ : StandardEtalePair R} (hf : P₁.f = P₂.f)
    (hg : P₁.g = P₂.g) : P₁ = P₂ := by
  cases P₁; cases P₂; simp only at hf hg; subst hf hg; rfl

/-- The base-change comparison `Q.Ring → (Q.map φ).Ring`, `X ↦ X`. -/
def bcHom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (Q : StandardEtalePair R) :
    Q.Ring →+* (Q.map φ).Ring :=
  letI : Algebra R S := φ.toAlgebra
  letI : Algebra R (Q.map φ).Ring := ((algebraMap S _).comp (algebraMap R S)).toAlgebra
  haveI : IsScalarTower R S (Q.map φ).Ring :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := S) (A := (Q.map φ).Ring) fun _ => rfl
  have hX := StandardEtalePair.hasMap_X (P := Q.map φ)
  (Q.lift (Q.map φ).X ⟨by
      rw [← Polynomial.aeval_map_algebraMap S]; exact hX.1, by
      rw [← Polynomial.aeval_map_algebraMap S]; exact hX.2⟩).toRingHom

lemma bcHom_algebraMap {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (Q : StandardEtalePair R) (r : R) :
    bcHom φ Q (algebraMap R Q.Ring r) = algebraMap S (Q.map φ).Ring (φ r) := by
  letI : Algebra R S := φ.toAlgebra
  letI : Algebra R (Q.map φ).Ring := ((algebraMap S _).comp (algebraMap R S)).toAlgebra
  exact AlgHom.commutes _ r

/-- The tautological presentation of a standard étale algebra. -/
def tautPres {R : Type u} [CommRing R] (Q : StandardEtalePair R) :
    StandardEtalePresentation R Q.Ring :=
  { Q with
    x := Q.X
    hasMap := Q.hasMap_X
    lift_bijective := by
      change Function.Bijective (Q.lift Q.X Q.hasMap_X)
      rw [StandardEtalePair.lift_X_left]; exact Function.bijective_id }

/-- **The rigid cover is étale acyclic.** -/
theorem isEtaleAcyclic : IsEtaleAcyclic (Spec (Atil A)) := by
  classical
  intro W pW _ _
  obtain ⟨m, P, ψ, hψ, hcov⟩ := exists_standard_refinement pW
  choose j P' hPf hPg using fun k => ColimitDescent.exists_stage_pair (diagram A) (P k)
  obtain ⟨N, hN⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  have a : ∀ k, j k ⟶ N := fun k => (hN (Finset.mem_image_of_mem _ (Finset.mem_univ k))).some
  let Q : Fin m → StandardEtalePair N.R := fun k => (P' k).map ((diagram A).map (a k)).hom
  have heq : ∀ k, (Q k).map (toAtil N) = P k := fun k => pair_ext
    (by simp only [Q, StandardEtalePair.map_f]
        exact (ColimitDescent.map_comp_map (diagram A) (a k) _).trans (hPf k))
    (by simp only [Q, StandardEtalePair.map_g]
        exact (ColimitDescent.map_comp_map (diagram A) (a k) _).trans (hPg k))
  obtain rfl : (fun k => (Q k).map (toAtil N)) = P := funext heq
  -- the charts, indexed in `Type u`
  let ι' := ULift.{u} (Fin m)
  let R' : ι' → CommRingCat.{u} := fun k => CommRingCat.of ((Q k.down).map (toAtil N)).Ring
  -- lifting the points to the charts
  have hlift : ∀ p : PrimeSpectrum A, ∃ (k : ι') (ρ : R' k ⟶ CommRingCat.of (Ωp A p)),
      CommRingCat.ofHom (algebraMap (Atil A) (R' k)) ≫ ρ = CommRingCat.ofHom (χ p) := by
    intro p
    let xp : Spec (CommRingCat.of (Ωp A p)) ⟶ Spec (Atil A) := Spec.map (CommRingCat.ofHom (χ p))
    obtain ⟨k₀, y, hy⟩ := hcov (xp (Classical.arbitrary _))
    let k : ι' := ⟨k₀⟩
    have : Etale (Spec.map (CommRingCat.ofHom (algebraMap (Atil A) (R' k)))) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
    obtain ⟨ℓ, hℓ⟩ := exists_lift_of_etale (Ω := Ωp A p)
      (Spec.map (CommRingCat.ofHom (algebraMap (Atil A) (R' k)))) xp y hy
    refine ⟨k, Spec.preimage ℓ, Spec.map_injective ?_⟩
    rw [Spec.map_comp, Spec.map_preimage, hℓ]
  choose kp ρ hρ using hlift
  -- the product of the descended charts
  let Q' : ι' → StandardEtalePair N.R := fun k => Q k.down
  letI instA : ∀ k, Algebra A (Q' k).Ring := fun k =>
    ((algebraMap N.R (Q' k).Ring).comp (algebraMap A N.R)).toAlgebra
  haveI : ∀ k, IsScalarTower A N.R (Q' k).Ring := fun k =>
    IsScalarTower.of_algebraMap_eq (R := A) (S := N.R) (A := (Q' k).Ring) fun _ => rfl
  let B' := ∀ k, (Q' k).Ring
  haveI : IsScalarTower A N.R B' :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := N.R) (A := B') fun _ => rfl
  haveI : Algebra.Etale A B' := Algebra.Etale.comp A N.R B'
  have hρa : ∀ p (x : Atil A), (ρ p).hom (algebraMap (Atil A) (R' (kp p)) x) = χ p x := fun p x =>
    congrArg (fun g => g.hom x) (hρ p)
  let pt : ∀ p, B' →ₐ[A] Ωp A p := fun p =>
    { toRingHom := (ρ p).hom.comp ((bcHom (toAtil N) (Q' (kp p))).comp
        (Pi.evalRingHom (fun k => (Q' k).Ring) (kp p)))
      commutes' := fun a => by
        change (ρ p).hom (bcHom (toAtil N) (Q' (kp p)) (algebraMap N.R _ (algebraMap A N.R a))) = _
        rw [bcHom_algebraMap, hρa, χ_toAtil, AlgHom.commutes] }
  have hpt : ∀ p (n : N.R), pt p (algebraMap N.R B' n) = N.φ p n := fun p n => by
    change (ρ p).hom (bcHom (toAtil N) (Q' (kp p)) (algebraMap N.R _ n)) = _
    rw [bcHom_algebraMap, hρa, χ_toAtil]
  obtain ⟨M, w, hw⟩ := MultiNbhd.exists_refine A (Ωp A) B' pt
  let g : N ⟶ M := ⟨w.comp (IsScalarTower.toAlgHom A N.R B'), fun p n => by
    change M.φ p (w (algebraMap N.R B' n)) = N.φ p n
    rw [hw, hpt]⟩
  -- the section
  letI : Algebra N.R (Atil A) := (toAtil N).toAlgebra
  let uN : B' →ₐ[N.R] Atil A :=
    { (toAtil M).comp w.toRingHom with
      commutes' := fun n => by
        change toAtil M (w (algebraMap N.R B' n)) = toAtil N n
        exact toAtil_map g n }
  let σt : Atil A ⊗[N.R] B' →ₐ[Atil A] Atil A :=
    Algebra.TensorProduct.lift (AlgHom.id (Atil A) (Atil A)) uN fun _ _ => Commute.all _ _
  let eqv : ∀ k, (Atil A ⊗[N.R] (Q' k).Ring) ≃ₐ[Atil A] ((Q' k).map (toAtil N)).Ring := fun k =>
    ((tautPres (Q' k)).baseChange (T := Atil A)).equivRing
  let s : (∀ k, ((Q' k).map (toAtil N)).Ring) →ₐ[Atil A] Atil A :=
    σt.comp ((Algebra.TensorProduct.piRight N.R (Atil A) (Atil A) (fun k => (Q' k).Ring)).symm.toAlgHom.comp
      (AlgEquiv.piCongrRight fun k => (eqv k).symm).toAlgHom)
  let sR : CommRingCat.of (∀ k, R' k) ⟶ Atil A := CommRingCat.ofHom s.toRingHom
  let ψ' : ∀ k : ι', Spec (R' k) ⟶ W := fun k => ψ k.down
  refine ⟨Spec.map sR ≫ inv (sigmaSpec R') ≫ Sigma.desc ψ', ?_⟩
  have hdesc : Sigma.desc ψ' ≫ pW =
      sigmaSpec R' ≫ Spec.map (CommRingCat.ofHom (algebraMap (Atil A) (∀ k, R' k))) := by
    refine Sigma.hom_ext _ _ fun k => ?_
    rw [Sigma.ι_desc_assoc, hψ, ← Category.assoc, ι_sigmaSpec, ← Spec.map_comp]
    rfl
  have hs : CommRingCat.ofHom (algebraMap (Atil A) (∀ k, R' k)) ≫ sR = 𝟙 _ := by
    ext x
    exact s.commutes x
  rw [Category.assoc, Category.assoc, hdesc, IsIso.inv_hom_id_assoc, ← Spec.map_comp, hs,
    Spec.map_id]
  rfl

/-- The stage maps compose to the structure map of `Ã`. -/
lemma toAtil_comp_algebraMap (N : Obj A) :
    (toAtil N).comp (algebraMap A N.R) = algebraMap A (Atil A) :=
  RingHom.ext fun a => (algebraMap_eq N a).symm

lemma spec_stage_comp (N : Obj A) :
    Spec.map (colimit.ι (diagram A) N) ≫ Spec.map (CommRingCat.ofHom (algebraMap A N.R)) =
      Spec.map (CommRingCat.ofHom (algebraMap A (Atil A))) :=
  (Spec.map_comp (CommRingCat.ofHom (algebraMap A N.R) : CommRingCat.of A ⟶ (diagram A).obj N)
    (colimit.ι (diagram A) N)).symm.trans
    (congrArg Spec.map (CommRingCat.hom_ext (toAtil_comp_algebraMap N)))

lemma spec_transition_comp {M N : Obj A} (f : M ⟶ N) :
    Spec.map ((diagram A).map f) ≫ Spec.map (CommRingCat.ofHom (algebraMap A M.R)) =
      Spec.map (CommRingCat.ofHom (algebraMap A N.R)) :=
  (Spec.map_comp (CommRingCat.ofHom (algebraMap A M.R) : CommRingCat.of A ⟶ (diagram A).obj M)
    ((diagram A).map f)).symm.trans
    (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => f.u.commutes a)))

end RigidCoverRing

end StableAdams.EtaleHomotopyType
