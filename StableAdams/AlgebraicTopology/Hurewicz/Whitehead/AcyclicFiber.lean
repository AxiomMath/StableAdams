module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.BottomRow
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SerreSpectralSequence
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SerreFibrationTransfer
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre of a homology isomorphism over a simply connected base is acyclic, degree by degree

For `p : X ⟶ B` with `Sing p` a Kan fibration, `B` path connected and simply connected, and a path-connected
fibre `F = p⁻¹(b₀)`, on the Fracture Serre spectral sequence (normalized singular chains, base skeletal
filtration):

* `eq_zero_of_next`: on the left edge `a = 0`, a page vanishes if the next one does and the incoming
  differential is zero;
* `drIn_transgression_eq_zero`: if `p_* : H_{n+1}(X) → H_{n+1}(B)` is surjective, the transgression
  `E^{n+1}_{n+1,0} → E^{n+1}_{0,n}` is zero (every bottom-row class is permanent and `rowIncl` is injective);
* `Einf_leftEdge_eq_zero`: if `p_* : H_n(X) → H_n(B)` is injective, `E^∞_{0,n} = F_0 H_n(X) = 0`;
* **`fibre_homology_subsingleton`**: if moreover `H_i(F) = 0` for `0 < i < n` (and `n ≥ 1`), then `H_n(F) = 0`.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.FieldDuality StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ArithmeticFractureSquare.SerreSingularTransport SSet.modelCategoryQuillen HomotopicalAlgebra
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

universe u

namespace StableAdams.ConnectiveComplexKTheory.HZ.Whitehead

section Pages

variable {R : Type u} [CommRing R] {C : ChainComplex (ModuleCat.{u} R) ℕ} (Fl : Filtration C)

/-- **Page descent at a vertex with no outgoing differential.** -/
theorem eq_zero_of_next {r : ℕ} {a : ℤ} {n : ℕ} (hnext : ∀ e : E Fl (r + 1) a n, e = 0)
    (hout : ∀ e : E Fl r (a - (r + 1)) (n - 1), e = 0) (hin : ∀ e', drIn Fl r a n e' = 0)
    (e : E Fl r a n) : e = 0 := by
  have hk : e ∈ LinearMap.ker (dr Fl r a n) := hout _
  have hq : (Submodule.Quotient.mk ⟨e, hk⟩ : pageHomology Fl r a n) = 0 := by
    have := hnext ((nextPageEquiv Fl r a n).symm (Submodule.Quotient.mk ⟨e, hk⟩))
    rw [← (nextPageEquiv Fl r a n).apply_symm_apply (Submodule.Quotient.mk ⟨e, hk⟩), this, map_zero]
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
  obtain ⟨e', he'⟩ := hq
  rw [← show drIn Fl r a n e' = e from he', hin]

end Pages

variable (Λ : Type u) [CommRing Λ] [Fact (AddGroup.FG Λ)]
  {X Bs : TopCat.{u}} (p : X ⟶ Bs) [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace Bs]
  [SimplyConnectedSpace Bs] (b₀ : Bs) [PathConnectedSpace (fiberTop p b₀)]

include b₀ in
/-- **Surjectivity on `H_{n+1}` kills the transgression.** -/
theorem drIn_transgression_eq_zero (n : ℕ) (hn : 1 ≤ n)
    (hsurj : Function.Surjective ((serreProj Λ p).Hmap (n + 1)))
    (e : E (serreFiltration Λ p) n (0 + ((n : ℤ) + 1)) (n + 1)) :
    drIn (serreFiltration Λ p) n 0 n e = 0 := by
  haveI : PathConnectedSpace (p.hom ⁻¹' {b₀}) := (inferInstance : PathConnectedSpace (fiberTop p b₀))
  have hFQ := serreFiltration_firstQuadrant Λ p
  obtain ⟨x, hx, rfl⟩ := mkE_surjective (serreFiltration Λ p) e
  have hcast : (0 : ℤ) + ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have hx' : x ∈ Zr (serreFiltration Λ p) (n + 1) ((n + 1 : ℕ) : ℤ) (n + 1) := by rw [← hcast]; exact hx
  -- the whole bottom row of `E²` in degree `n + 1` is permanent
  obtain ⟨_, hbij, hrange, _⟩ := serre_bottom_row Λ p b₀ (n + 1)
  have hperm : ∀ f : E (serreFiltration Λ p) 1 ((n + 1 : ℕ) : ℤ) (n + 1), f ∈ permPart (serreFiltration Λ p) hFQ (n + 1) := by
    intro f
    obtain ⟨h, hh⟩ := hsurj ((serreBottomRowMap Λ p (n + 1)) f)
    have hmem : (serreBottomRowMap Λ p (n + 1)) f ∈ LinearMap.range ((serreProj Λ p).Hmap (n + 1)) := ⟨h, hh⟩
    rw [hrange] at hmem
    obtain ⟨g, hg, hgf⟩ := hmem
    rw [← hbij.1 hgf]
    exact hg
  obtain ⟨c, hcF, hc0, hce⟩ := (mem_permPart_iff hFQ (n + 1) _).1
    (hperm (rowIncl hFQ (r := 1) (s := n) (n := n + 1) le_rfl hn (mkE (serreFiltration Λ p) x hx')))
  -- compare on page `n + 1` through the injective `rowIncl`
  have hcZ : c ∈ Zr (serreFiltration Λ p) (n + 1) ((n + 1 : ℕ) : ℤ) (n + 1) := mem_Zr_of_cycle hcF hc0
  have heq : mkE (serreFiltration Λ p) x hx' = mkE (serreFiltration Λ p) c hcZ := by
    apply rowIncl_injective hFQ (r := 1) (s := n) (n := n + 1) le_rfl hn
    rw [← hce]
    rfl
  rw [mkE_eq_iff] at heq
  have hB : x - c ∈ Bd (serreFiltration Λ p) n (0 + ((n : ℤ) + 1)) (n + 1) := by rw [hcast]; exact heq
  have hd := dI_Bd (serreFiltration Λ p) n 0 n (x - c) hB
  rw [map_sub, show dI _ n c = 0 from hc0, sub_zero] at hd
  rw [drIn_mkE, mkE_eq_zero]
  exact hd

include b₀ in
/-- **Injectivity on `H_n` kills `E^∞_{0,n}`.** -/
theorem Einf_leftEdge_eq_zero (n : ℕ) (hn : 1 ≤ n) (hinj : Function.Injective ((serreProj Λ p).Hmap n))
    (e : Einf (serreFiltration Λ p) 0 n) : e = 0 := by
  haveI : PathConnectedSpace (p.hom ⁻¹' {b₀}) := (inferInstance : PathConnectedSpace (fiberTop p b₀))
  have hFQ := serreFiltration_firstQuadrant Λ p
  apply (leftEdgeEquiv hFQ n).injective
  rw [LinearEquiv.map_zero]
  apply Subtype.ext
  have hker := (serre_bottom_row Λ p b₀ n).2.2.2
  have hle : FH (serreFiltration Λ p) 0 n ≤ serreFH Λ p ((n : ℤ) - 1) n :=
    FH_mono (Fl := serreFiltration Λ p) (by omega) n
  have hmem : ((leftEdgeEquiv hFQ n e : FH (serreFiltration Λ p) 0 n) : Hc _ n) ∈
      LinearMap.ker ((serreProj Λ p).Hmap n) := by
    rw [hker]; exact hle (leftEdgeEquiv hFQ n e).2
  rw [LinearMap.ker_eq_bot.2 hinj] at hmem
  exact (Submodule.mem_bot _).1 hmem

include b₀ in
/-- **The fibre is acyclic in degree `n`** if it is in degrees `0 < i < n`, `p_*` is injective on `H_n` and
surjective on `H_{n+1}`. -/
theorem fibre_homology_subsingleton (n : ℕ) (hn : 1 ≤ n)
    (hF : ∀ i : ℕ, 0 < i → i < n → Subsingleton (singH Λ (fiberTop p b₀) i))
    (hinj : Function.Injective ((serreProj Λ p).Hmap n))
    (hsurj : Function.Surjective ((serreProj Λ p).Hmap (n + 1))) :
    Subsingleton (singH Λ (fiberTop p b₀) n) := by
  set Fl := serreFiltration Λ p
  have key : ∀ k, k ≤ n → ∀ e : E Fl (n + 1 - k) 0 n, e = 0 := by
    intro k
    induction k with
    | zero => intro _; exact Einf_leftEdge_eq_zero Λ p b₀ n hn hinj
    | succ k ih =>
      intro hk
      have e1 : n + 1 - k = (n - k) + 1 := by omega
      have e2 : n + 1 - (k + 1) = n - k := by omega
      rw [e2]
      have hnext := ih (by omega)
      rw [e1] at hnext
      refine eq_zero_of_next Fl hnext (fun e => serrePage_eq_zero Λ p (Or.inl (by omega)) e) ?_
      intro e'
      rcases lt_or_eq_of_le (show n - k ≤ n by omega) with hlt | heq
      · -- the source lies on a vanishing row
        have hidx : (0 : ℤ) + (((n - k : ℕ) : ℤ) + 1) = ((n - k + 1 : ℕ) : ℤ) := by push_cast; ring
        have hs := subsingleton_E1_row Λ p b₀ (n - k + 1) (k) (hF k (by omega) (by omega))
        have hsrc : ∀ f : E Fl (n - k) ((n - k + 1 : ℕ) : ℤ) (n - k + 1 + k), f = 0 :=
          E_eq_zero_of_le (r := 1) (by omega) (fun f => Subsingleton.elim _ _)
        have : e' = 0 := by
          have h3 : n - k + 1 + k = n + 1 := by omega
          revert e'
          rw [hidx, ← h3]
          exact hsrc
        rw [this, map_zero]
      · -- the transgression
        have hk0 : k = 0 := by omega
        subst hk0
        revert e'
        rw [Nat.sub_zero]
        exact drIn_transgression_eq_zero Λ p b₀ n hn hsurj
  have h1 := key n le_rfl
  rw [show n + 1 - n = 1 by omega] at h1
  have hE : Subsingleton (E Fl 1 0 n) := ⟨fun a b => (h1 a).trans (h1 b).symm⟩
  have hC : Subsingleton (Coinv Λ n p b₀) := (serreLeftEdgeCoinv Λ n p b₀).symm.injective.subsingleton
  have hNH : Subsingleton (NH Λ n (TopCat.toSSet.obj (fiberTop p b₀))) :=
    (Submodule.quotEquivOfEqBot (coinvRel Λ n p b₀) (coinvRel_eq_bot Λ p b₀ n)).symm.injective.subsingleton
  exact (hcEquivHomology (singChains Λ (fiberTop p b₀)) n).injective.subsingleton

end StableAdams.ConnectiveComplexKTheory.HZ.Whitehead
