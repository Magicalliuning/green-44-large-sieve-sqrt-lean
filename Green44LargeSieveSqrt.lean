module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

@[expose] public section

namespace Green44LargeSieveSqrt

open Finset Complex Real

/-! ### Part 1: Additive character and exponential sums -/

private noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * x) * Complex.I)

private lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar]

private lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eChar_sub (x y : ℝ) : eChar (x - y) = eChar x * eChar (-y) := by
  rw [sub_eq_add_neg, eChar_add]

private lemma eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  unfold eChar
  rw [show (↑(2 * Real.pi * (k : ℝ)) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma eChar_nat_mul (k : ℕ) (x : ℝ) : eChar ((k : ℝ) * x) = (eChar x) ^ k := by
  unfold eChar
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma eChar_conj (x : ℝ) : starRingEnd ℂ (eChar x) = eChar (-x) := by
  unfold eChar
  rw [← Complex.exp_conj]
  simp [mul_neg, map_ofNat]

private lemma norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_eChar_sub_one (x : ℝ) : ‖eChar x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h1 : eChar x - 1 = Complex.exp (↑(Real.pi * x) * Complex.I) *
      (Complex.exp (↑(Real.pi * x) * Complex.I) - Complex.exp (-(↑(Real.pi * x) * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    unfold eChar
    congr 2
    push_cast
    ring
  have hsin : Complex.exp (↑(Real.pi * x) * Complex.I) - Complex.exp (-(↑(Real.pi * x) * Complex.I)) =
      2 * Complex.I * ↑(Real.sin (Real.pi * x)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    field_simp [Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]
  rw [h1, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, Complex.norm_ofNat, mul_one]

/-! ### Part 2: Discrete Parseval per prime -/

private lemma sum_eChar_mod_prime {q : ℕ} (hq : 0 < q) (d : ℤ) :
    ∑ b ∈ Finset.range q, eChar ((d : ℝ) * (b : ℝ) / (q : ℝ)) =
      if (q : ℤ) ∣ d then (q : ℂ) else 0 := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let ζ : ℂ := eChar ((d : ℝ) / (q : ℝ))
  have hterm : ∀ b : ℕ, eChar ((d : ℝ) * (b : ℝ) / (q : ℝ)) = ζ ^ b := by
    intro b
    rw [show (d : ℝ) * (b : ℝ) / (q : ℝ) = (b : ℝ) * ((d : ℝ) / (q : ℝ)) by ring]
    exact eChar_nat_mul b _
  simp_rw [hterm]
  by_cases hd : (q : ℤ) ∣ d
  · simp only [hd, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hd
    have hζ : ζ = 1 := by
      dsimp only [ζ]
      rw [show (((q : ℤ) * k : ℤ) : ℝ) / (q : ℝ) = (k : ℝ) by
        push_cast; field_simp [hqR]]
      exact eChar_int k
    simp [hζ]
  · simp only [hd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ, eChar] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2 : (d : ℝ) / (q : ℝ) = (k : ℝ) := by
        have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have h3 : (↑((d : ℝ) / (q : ℝ)) : ℂ) * (2 * Real.pi * Complex.I) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          have : (↑(2 * Real.pi * ((d : ℝ) / (q : ℝ))) : ℂ) * Complex.I =
              (↑((d : ℝ) / (q : ℝ)) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [← this, hk]
        have h4 := mul_right_cancel₀ hI h3
        exact_mod_cast h4
      have h5 : d = (q : ℤ) * k := by
        have h6 : (d : ℝ) = (q : ℝ) * (k : ℝ) := (div_eq_iff hqR).mp h2 |> fun h => by linarith
        exact_mod_cast h6
      exact hd ⟨k, h5⟩
    have hpow : ζ ^ q = 1 := by
      dsimp only [ζ]
      rw [← eChar_nat_mul, show (q : ℝ) * ((d : ℝ) / (q : ℝ)) = (d : ℝ) by field_simp [hqR]]
      exact eChar_int d
    have hgeom : (ζ - 1) * ∑ b ∈ Finset.range q, ζ ^ b = 0 := by
      rw [mul_comm, geom_sum_mul, hpow, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

private noncomputable def expSum (R : Finset ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ R, eChar ((n : ℝ) * θ)

private lemma prime_variance_lower {q : ℕ} (hq : q.Prime) (R : Finset ℕ) (A : Finset (ZMod q))
    (hA : A.card = q / 2) (havoid : ∀ n ∈ R, (n : ZMod q) ∉ A) :
    (1 / 2 : ℝ) * (R.card : ℝ) ^ 2 ≤
      ∑ b ∈ Finset.Ico 1 q, ‖expSum R ((b : ℝ) / (q : ℝ))‖ ^ 2 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hfullC :
      ((∑ b ∈ Finset.range q, ‖expSum R ((b : ℝ) / (q : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      (q : ℂ) * ∑ r : ZMod q, ((R.filter fun (n : ℕ) => (n : ZMod q) = r).card : ℂ) ^ 2 := by
    have hnormsq : ∀ θ : ℝ, ((‖expSum R θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ R, ∑ n ∈ R, eChar (((m : ℤ) - (n : ℤ) : ℤ) * θ) := by
      intro θ
      push_cast
      rw [← Complex.mul_conj', expSum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [eChar_conj, ← eChar_add]
      congr 1
      ring
    push_cast
    simp_rw [← Complex.ofReal_pow, hnormsq]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range q)]
    have hinner : ∀ m ∈ R, ∀ n ∈ R,
        ∑ b ∈ Finset.range q, eChar (((m : ℤ) - (n : ℤ) : ℤ) * ((b : ℝ) / (q : ℝ))) =
          if (m : ZMod q) = (n : ZMod q) then (q : ℂ) else 0 := by
      intro m _ n _
      have hdiv : (q : ℤ) ∣ ((m : ℤ) - (n : ℤ)) ↔ (m : ZMod q) = (n : ZMod q) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simp [eq_comm]
      have hrew : ∀ b : ℕ,
          eChar (((m : ℤ) - (n : ℤ) : ℤ) * ((b : ℝ) / (q : ℝ))) =
            eChar ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * (b : ℝ) / (q : ℝ)) := by
        intro b; congr 1; ring
      simp_rw [hrew]
      rw [sum_eChar_mod_prime hq.pos ((m : ℤ) - (n : ℤ))]
      simp only [hdiv]
    rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => hinner m hm n hn]
    have hcnt : ∑ m ∈ R, ∑ n ∈ R, (if (m : ZMod q) = (n : ZMod q) then (q : ℂ) else 0) =
        (q : ℂ) * ∑ r : ZMod q, ((R.filter fun (n : ℕ) => (n : ZMod q) = r).card : ℂ) ^ 2 := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun (m : ℕ) => (m : ZMod q))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hrow : ∀ m ∈ R.filter fun (n : ℕ) => (n : ZMod q) = r,
          ∑ n ∈ R, (if (m : ZMod q) = (n : ZMod q) then (q : ℂ) else 0) =
            (q : ℂ) * ((R.filter fun (n : ℕ) => (n : ZMod q) = r).card : ℂ) := by
        intro m hm
        have hmr : (m : ZMod q) = r := (Finset.mem_filter.mp hm).2
        simp_rw [hmr, eq_comm (a := r), Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
      ring
    exact hcnt
  have hfull : ∑ b ∈ Finset.range q, ‖expSum R ((b : ℝ) / (q : ℝ))‖ ^ 2 =
      (q : ℝ) * ∑ r : ZMod q, ((R.filter fun (n : ℕ) => (n : ZMod q) = r).card : ℝ) ^ 2 := by
    exact_mod_cast hfullC
  have hsplit : ∑ b ∈ Finset.range q, ‖expSum R ((b : ℝ) / (q : ℝ))‖ ^ 2 =
      (R.card : ℝ) ^ 2 + ∑ b ∈ Finset.Ico 1 q, ‖expSum R ((b : ℝ) / (q : ℝ))‖ ^ 2 := by
    have h0 : ‖expSum R ((0 : ℕ) / (q : ℝ))‖ ^ 2 = (R.card : ℝ) ^ 2 := by
      simp [expSum, eChar_zero]
    have hru : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext b
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := hq.pos
      omega
    rw [hru, Finset.sum_insert (by simp), h0]
  let B : Finset (ZMod q) := Finset.univ \ A
  have hBzero : ∀ r ∈ A, (R.filter fun (n : ℕ) => (n : ZMod q) = r).card = 0 := by
    intro r hr
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n hn hnr
    exact havoid n hn (hnr ▸ hr)
  have hsum_c : ∑ r ∈ B, ((R.filter fun (n : ℕ) => (n : ZMod q) = r).card : ℝ) = (R.card : ℝ) := by
    have htot : ∑ r : ZMod q, (R.filter fun (n : ℕ) => (n : ZMod q) = r).card = R.card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun (n : ℕ) => (n : ZMod q))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hsplitB : ∑ r : ZMod q, (R.filter fun (n : ℕ) => (n : ZMod q) = r).card =
        ∑ r ∈ B, (R.filter fun (n : ℕ) => (n : ZMod q) = r).card +
        ∑ r ∈ A, (R.filter fun (n : ℕ) => (n : ZMod q) = r).card := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ A)]
    have hAz : ∑ r ∈ A, (R.filter fun (n : ℕ) => (n : ZMod q) = r).card = 0 :=
      Finset.sum_eq_zero fun r hr => hBzero r hr
    have hEq : ∑ r ∈ B, (R.filter fun (n : ℕ) => (n : ZMod q) = r).card = R.card := by omega
    exact_mod_cast hEq
  have hcs := _root_.sq_sum_le_card_mul_sum_sq (s := B)
    (f := fun r : ZMod q => ((R.filter fun (n : ℕ) => (n : ZMod q) = r).card : ℝ))
  rw [hsum_c] at hcs
  have hsum_sq_le : ∑ r ∈ B, ((R.filter fun (n : ℕ) => (n : ZMod q) = r).card : ℝ) ^ 2 ≤
      ∑ r : ZMod q, ((R.filter fun (n : ℕ) => (n : ZMod q) = r).card : ℝ) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hBcard : B.card = q - q / 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, hA]
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by
    have : 0 < q - q / 2 := by have := hq.two_le; omega
    exact_mod_cast hBcard ▸ this
  have hqB : (3 : ℝ) * (B.card : ℝ) ≤ 2 * (q : ℝ) := by
    have hnat : 3 * (q - q / 2) ≤ 2 * q := by
      have := hq.two_le
      omega
    exact_mod_cast hBcard ▸ hnat
  have h1 : (q : ℝ) * (R.card : ℝ) ^ 2 ≤
      (B.card : ℝ) * ((R.card : ℝ) ^ 2 +
        ∑ b ∈ Finset.Ico 1 q, ‖expSum R ((b : ℝ) / (q : ℝ))‖ ^ 2) := by
    rw [← hsplit, hfull]
    calc (q : ℝ) * (R.card : ℝ) ^ 2
        ≤ (q : ℝ) * ((B.card : ℝ) * ∑ r ∈ B, ((R.filter fun (n : ℕ) => (n : ZMod q) = r).card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg q)
      _ = (B.card : ℝ) * ((q : ℝ) * ∑ r ∈ B, ((R.filter fun (n : ℕ) => (n : ZMod q) = r).card : ℝ) ^ 2) := by
          ring
      _ ≤ (B.card : ℝ) * ((q : ℝ) * ∑ r : ZMod q, ((R.filter fun (n : ℕ) => (n : ZMod q) = r).card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_sq_le (Nat.cast_nonneg q)) hBpos.le
  nlinarith

/-! ### Part 3: Fejér kernel majorant and separation bound -/

private noncomputable def fejer (M : ℕ) (θ : ℝ) : ℝ :=
  ‖∑ k ∈ Finset.range M, eChar ((k : ℝ) * θ)‖ ^ 2

private lemma fejer_zero (M : ℕ) : fejer M 0 = (M : ℝ) ^ 2 := by
  simp [fejer, eChar_zero]

private lemma fejer_eq_sum (M : ℕ) (θ : ℝ) :
    ((fejer M θ : ℝ) : ℂ) =
      ∑ h ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        (((M : ℤ) - |h| : ℤ) : ℂ) * eChar ((h : ℝ) * θ) := by
  unfold fejer
  push_cast
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
  have hexp : ∑ a ∈ Finset.range M, eChar ((a : ℝ) * θ) *
      ∑ b ∈ Finset.range M, starRingEnd ℂ (eChar ((b : ℝ) * θ)) =
      ∑ ab ∈ Finset.range M ×ˢ Finset.range M, eChar ((((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ℝ) * θ) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [eChar_conj, ← eChar_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  have hmaps : ∀ ab ∈ Finset.range M ×ˢ Finset.range M,
      (ab.1 : ℤ) - (ab.2 : ℤ) ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by
    intro ⟨a, b⟩ hab
    have ha := Finset.mem_range.mp (Finset.mem_product.mp hab).1
    have hb := Finset.mem_range.mp (Finset.mem_product.mp hab).2
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hconst : ∀ ab ∈ (Finset.range M ×ˢ Finset.range M).filter
      (fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = h),
      eChar ((((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ℝ) * θ) = eChar ((h : ℝ) * θ) := by
    intro ab hab
    rw [(Finset.mem_filter.mp hab).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hhh := Finset.mem_Icc.mp hh
  have hcard : (((Finset.range M ×ˢ Finset.range M).filter
      (fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = h)).card : ℤ) = (M : ℤ) - |h| := by
    by_cases h0 : 0 ≤ h
    · lift h to ℕ using h0
      have hM : h < M := by omega
      have hbij : ((Finset.range M ×ˢ Finset.range M).filter
          (fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = (h : ℤ))).card = M - h := by
        rw [← Finset.card_range (M - h)]
        refine Finset.card_bij (fun ab _ => ab.2) ?_ ?_ ?_
        · intro ⟨a, b⟩ hab
          have hf := Finset.mem_filter.mp hab
          have ha := Finset.mem_range.mp (Finset.mem_product.mp hf.1).1
          exact Finset.mem_range.mpr (by omega)
        · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hb
          have hf1 := (Finset.mem_filter.mp h1).2
          have hf2 := (Finset.mem_filter.mp h2).2
          ext <;> omega
        · intro b hb
          have hb' := Finset.mem_range.mp hb
          exact ⟨(b + h, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
      rw [hbij, abs_of_nonneg (Int.natCast_nonneg h)]
      omega
    · have hneg : 0 ≤ -h := by omega
      lift (-h) to ℕ using hneg with k hk
      have hM : k < M := by omega
      have hbij : ((Finset.range M ×ˢ Finset.range M).filter
          (fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = h)).card = M - k := by
        rw [← Finset.card_range (M - k)]
        refine Finset.card_bij (fun ab _ => ab.1) ?_ ?_ ?_
        · intro ⟨a, b⟩ hab
          have hf := Finset.mem_filter.mp hab
          have hb := Finset.mem_range.mp (Finset.mem_product.mp hf.1).2
          exact Finset.mem_range.mpr (by omega)
        · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ha
          have hf1 := (Finset.mem_filter.mp h1).2
          have hf2 := (Finset.mem_filter.mp h2).2
          ext <;> omega
        · intro a ha
          have ha' := Finset.mem_range.mp ha
          exact ⟨(a, a + k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
      rw [hbij, abs_of_neg (by omega), ← hk]
      omega
  exact_mod_cast hcard

private lemma fejer_le_inv_sin_sq (M : ℕ) {θ : ℝ} (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    fejer M θ ≤ 1 / (Real.sin (Real.pi * θ)) ^ 2 := by
  have he_ne : eChar θ - 1 ≠ 0 := by
    intro h0
    have := norm_eChar_sub_one θ
    rw [h0, norm_zero] at this
    exact hsin (abs_eq_zero.mp (by linarith))
  have hgeom : (eChar θ - 1) * ∑ k ∈ Finset.range M, eChar ((k : ℝ) * θ) =
      eChar ((M : ℝ) * θ) - 1 := by
    simp_rw [eChar_nat_mul]
    rw [mul_comm, geom_sum_mul, ← eChar_nat_mul]
  have hnorm : ‖eChar θ - 1‖ * ‖∑ k ∈ Finset.range M, eChar ((k : ℝ) * θ)‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    calc ‖eChar ((M : ℝ) * θ) - 1‖
        ≤ ‖eChar ((M : ℝ) * θ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eChar, norm_one]; norm_num
  rw [norm_eChar_sub_one] at hnorm
  have habs_pos : 0 < |Real.sin (Real.pi * θ)| := abs_pos.mpr hsin
  have h1 : ‖∑ k ∈ Finset.range M, eChar ((k : ℝ) * θ)‖ ≤ 1 / |Real.sin (Real.pi * θ)| := by
    rw [le_div_iff₀ habs_pos]
    linarith
  have h2 := sq_le_sq' (by linarith [norm_nonneg (∑ k ∈ Finset.range M, eChar ((k : ℝ) * θ))]) h1
  unfold fejer
  simpa [div_pow, sq_abs] using h2

private lemma sum_inv_sq_le_two (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m =>
      -- Prove stronger telescoping bound ∑_{k=1}^{m+1} 1/k^2 ≤ 2 - 1/(m+1)
      suffices h : ∀ t : ℕ, 1 ≤ t → ∑ k ∈ Finset.Icc 1 t, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (t : ℝ) by
        have h' := h (m + 2) (by omega)
        have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        linarith [div_pos one_pos hpos]
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ t ht ih' =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
        have ht1pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (t : ℝ) - 1 / ((t + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ htpos.ne' (by positivity : (t : ℝ) + 1 ≠ 0)]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith

private lemma fejer_row_sum_le {ι : Type*} [DecidableEq ι] (Ω : Finset ι) (θ : ι → ℝ)
    (N : ℕ) (hN : 0 < N)
    (hsep : ∀ r ∈ Ω, ∀ s ∈ Ω, r ≠ s → ∀ k : ℤ, (1 : ℝ) / (N : ℝ) ≤ |θ s - θ r - k|)
    (r : ι) (hr : r ∈ Ω) :
    ∑ s ∈ Ω, fejer (2 * N) (θ s - θ r) ≤ 5 * (N : ℝ) ^ 2 := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [← Finset.add_sum_erase _ _ hr, sub_self, fejer_zero]
  let Ω' := Ω.erase r
  let u : ι → ℝ := fun s => Int.fract (θ s - θ r)
  let Ω₁ := Ω'.filter fun s => u s ≤ 1 / 2
  let Ω₂ := Ω'.filter fun s => 1 / 2 < u s
  have hsplit : ∑ s ∈ Ω', fejer (2 * N) (θ s - θ r) =
      ∑ s ∈ Ω₁, fejer (2 * N) (θ s - θ r) + ∑ s ∈ Ω₂, fejer (2 * N) (θ s - θ r) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h1 h2)]
    congr 1
    ext s
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : u s ≤ 1 / 2
    · simp only [h, not_lt.mpr h, and_true, and_false, or_false]
    · simp only [h, lt_of_not_ge h, and_true, and_false, false_or]
  -- Helper: u s is separated from 0 and 1, and pairwise separated by 1/N
  have hu_bounds : ∀ s ∈ Ω', 1 / (N : ℝ) ≤ u s ∧ u s ≤ 1 - 1 / (N : ℝ) := by
    intro s hs
    have hsΩ : s ∈ Ω := Finset.mem_of_mem_erase hs
    have hne : r ≠ s := (Finset.ne_of_mem_erase hs).symm
    have h0 := hsep r hr s hsΩ hne ⌊θ s - θ r⌋
    have h1 := hsep r hr s hsΩ hne (⌊θ s - θ r⌋ + 1)
    have hfr0 : 0 ≤ u s := Int.fract_nonneg _
    have hfr1 : u s < 1 := Int.fract_lt_one _
    have heq0 : θ s - θ r - (⌊θ s - θ r⌋ : ℝ) = u s := rfl
    have heq1 : θ s - θ r - ((⌊θ s - θ r⌋ + 1 : ℤ) : ℝ) = u s - 1 := by
      push_cast; simp only [u, Int.fract]; ring
    rw [heq0, abs_of_nonneg hfr0] at h0
    rw [heq1, abs_of_neg (by linarith)] at h1
    exact ⟨h0, by linarith⟩
  have hu_sep : ∀ s₁ ∈ Ω', ∀ s₂ ∈ Ω', s₁ ≠ s₂ → 1 / (N : ℝ) ≤ |u s₁ - u s₂| := by
    intro s₁ h1 s₂ h2 hne
    have h := hsep s₂ (Finset.mem_of_mem_erase h2) s₁ (Finset.mem_of_mem_erase h1) hne.symm
      (⌊θ s₁ - θ r⌋ - ⌊θ s₂ - θ r⌋)
    have heq : θ s₁ - θ s₂ - ((⌊θ s₁ - θ r⌋ - ⌊θ s₂ - θ r⌋ : ℤ) : ℝ) = u s₁ - u s₂ := by
      push_cast; simp only [u, Int.fract]; ring
    rwa [heq] at h
  have hfejer_u : ∀ s : ι, fejer (2 * N) (θ s - θ r) = fejer (2 * N) (u s) := by
    intro s
    unfold fejer
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq : (k : ℝ) * (θ s - θ r) = (k : ℝ) * u s + ((k * ⌊θ s - θ r⌋ : ℤ) : ℝ) := by
      push_cast; simp only [u, Int.fract]; ring
    rw [heq, eChar_add, eChar_int, mul_one]
  -- Bound Ω₁ via injection s ↦ ⌊N * u s⌋₊ into Icc 1 N
  have hΩ₁ : ∑ s ∈ Ω₁, fejer (2 * N) (θ s - θ r) ≤ (N : ℝ) ^ 2 / 2 := by
    let idx : ι → ℕ := fun s => ⌊(N : ℝ) * u s⌋₊
    have hmaps : ∀ s ∈ Ω₁, idx s ∈ Finset.Icc 1 N := by
      intro s hs
      have hs' := (Finset.mem_filter.mp hs).1
      have hle := (Finset.mem_filter.mp hs).2
      have hbd := hu_bounds s hs'
      rw [Finset.mem_Icc]
      refine ⟨Nat.le_floor ?_, Nat.floor_le_of_le ?_⟩
      · have : (1 : ℝ) ≤ (N : ℝ) * u s := by
          calc (1 : ℝ) = (N : ℝ) * (1 / (N : ℝ)) := by field_simp [hNR.ne']
            _ ≤ (N : ℝ) * u s := mul_le_mul_of_nonneg_left hbd.1 hNR.le
        exact_mod_cast this
      · calc (N : ℝ) * u s ≤ (N : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hle hNR.le
          _ ≤ (N : ℝ) := by linarith
    have hinj : Set.InjOn idx (Ω₁ : Set ι) := by
      intro s₁ h1 s₂ h2 heq
      by_contra hne
      have hs1 := (Finset.mem_filter.mp h1).1
      have hs2 := (Finset.mem_filter.mp h2).1
      have hgap := hu_sep s₁ hs1 s₂ hs2 hne
      have h1nonneg : 0 ≤ (N : ℝ) * u s₁ := mul_nonneg hNR.le (Int.fract_nonneg _)
      have h2nonneg : 0 ≤ (N : ℝ) * u s₂ := mul_nonneg hNR.le (Int.fract_nonneg _)
      have hfl1 := Nat.floor_le h1nonneg
      have hlt1 := Nat.lt_floor_add_one ((N : ℝ) * u s₁)
      have hfl2 := Nat.floor_le h2nonneg
      have hlt2 := Nat.lt_floor_add_one ((N : ℝ) * u s₂)
      have hmul : (1 : ℝ) ≤ |(N : ℝ) * u s₁ - (N : ℝ) * u s₂| := by
        rw [← mul_sub, abs_mul, abs_of_pos hNR]
        calc (1 : ℝ) = (N : ℝ) * (1 / (N : ℝ)) := by field_simp [hNR.ne']
          _ ≤ (N : ℝ) * |u s₁ - u s₂| := mul_le_mul_of_nonneg_left hgap hNR.le
      have hcast : ((idx s₁ : ℕ) : ℝ) = ((idx s₂ : ℕ) : ℝ) := by exact_mod_cast heq
      rcases le_or_gt ((N : ℝ) * u s₁) ((N : ℝ) * u s₂) with hle' | hgt'
      · rw [abs_of_nonpos (by linarith)] at hmul; linarith
      · rw [abs_of_pos (by linarith)] at hmul; linarith
    have hterm : ∀ s ∈ Ω₁, fejer (2 * N) (θ s - θ r) ≤ (N : ℝ) ^ 2 / 4 * (1 / (idx s : ℝ) ^ 2) := by
      intro s hs
      have hs' := (Finset.mem_filter.mp hs).1
      have hle := (Finset.mem_filter.mp hs).2
      have hbd := hu_bounds s hs'
      have hpos_idx : 0 < idx s := (Finset.mem_Icc.mp (hmaps s hs)).1
      have hidx_posR : (0 : ℝ) < (idx s : ℝ) := Nat.cast_pos.mpr hpos_idx
      have hsin_lb : 2 * ((idx s : ℝ) / (N : ℝ)) ≤ Real.sin (Real.pi * u s) := by
        have hfl : (idx s : ℝ) / (N : ℝ) ≤ u s := by
          rw [div_le_iff₀ hNR, mul_comm]
          exact Nat.floor_le (mul_nonneg hNR.le (Int.fract_nonneg _))
        have hml := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (Int.fract_nonneg _))
          (by nlinarith [Real.pi_pos, hle] : Real.pi * u s ≤ Real.pi / 2)
        have hsimp : 2 / Real.pi * (Real.pi * u s) = 2 * u s := by
          field_simp [Real.pi_ne_zero]
        linarith
      have hratio_pos : 0 < 2 * ((idx s : ℝ) / (N : ℝ)) := by positivity
      have hsin_pos : 0 < Real.sin (Real.pi * u s) := lt_of_lt_of_le hratio_pos hsin_lb
      rw [hfejer_u s]
      calc fejer (2 * N) (u s)
          ≤ 1 / (Real.sin (Real.pi * u s)) ^ 2 := fejer_le_inv_sin_sq (2 * N) hsin_pos.ne'
        _ ≤ 1 / (2 * ((idx s : ℝ) / (N : ℝ))) ^ 2 :=
            one_div_le_one_div_of_le (sq_pos_of_pos hratio_pos)
              (sq_le_sq' (by linarith) hsin_lb)
        _ = (N : ℝ) ^ 2 / 4 * (1 / (idx s : ℝ) ^ 2) := by
            field_simp [hNR.ne', hidx_posR.ne']; norm_num
    calc ∑ s ∈ Ω₁, fejer (2 * N) (θ s - θ r)
        ≤ ∑ s ∈ Ω₁, (N : ℝ) ^ 2 / 4 * (1 / (idx s : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (N : ℝ) ^ 2 / 4 * ∑ s ∈ Ω₁, (1 : ℝ) / (idx s : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ = (N : ℝ) ^ 2 / 4 * ∑ k ∈ Ω₁.image idx, (1 : ℝ) / (k : ℝ) ^ 2 := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ (N : ℝ) ^ 2 / 4 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun _ _ _ => by positivity)) (by positivity)
          intro k hk
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
          exact hmaps s hs
      _ ≤ (N : ℝ) ^ 2 / 4 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two N) (by positivity)
      _ = (N : ℝ) ^ 2 / 2 := by ring
  -- Bound Ω₂ symmetrically via v s = 1 - u s ∈ [1/N, 1/2)
  have hΩ₂ : ∑ s ∈ Ω₂, fejer (2 * N) (θ s - θ r) ≤ (N : ℝ) ^ 2 / 2 := by
    let v : ι → ℝ := fun s => 1 - u s
    let idx : ι → ℕ := fun s => ⌊(N : ℝ) * v s⌋₊
    have hmaps : ∀ s ∈ Ω₂, idx s ∈ Finset.Icc 1 N := by
      intro s hs
      have hs' := (Finset.mem_filter.mp hs).1
      have hgt := (Finset.mem_filter.mp hs).2
      have hbd := hu_bounds s hs'
      rw [Finset.mem_Icc]
      refine ⟨Nat.le_floor ?_, Nat.floor_le_of_le ?_⟩
      · have : (1 : ℝ) ≤ (N : ℝ) * v s := by
          calc (1 : ℝ) = (N : ℝ) * (1 / (N : ℝ)) := by field_simp [hNR.ne']
            _ ≤ (N : ℝ) * v s := mul_le_mul_of_nonneg_left (by simp only [v]; linarith) hNR.le
        exact_mod_cast this
      · calc (N : ℝ) * v s ≤ (N : ℝ) * (1 / 2) :=
            mul_le_mul_of_nonneg_left (by simp only [v]; linarith) hNR.le
          _ ≤ (N : ℝ) := by linarith
    have hinj : Set.InjOn idx (Ω₂ : Set ι) := by
      intro s₁ h1 s₂ h2 heq
      by_contra hne
      have hs1 := (Finset.mem_filter.mp h1).1
      have hs2 := (Finset.mem_filter.mp h2).1
      have hgap := hu_sep s₁ hs1 s₂ hs2 hne
      have h1nonneg : 0 ≤ (N : ℝ) * v s₁ :=
        mul_nonneg hNR.le (by simp only [v]; linarith [Int.fract_lt_one (θ s₁ - θ r)])
      have h2nonneg : 0 ≤ (N : ℝ) * v s₂ :=
        mul_nonneg hNR.le (by simp only [v]; linarith [Int.fract_lt_one (θ s₂ - θ r)])
      have hfl1 := Nat.floor_le h1nonneg
      have hlt1 := Nat.lt_floor_add_one ((N : ℝ) * v s₁)
      have hfl2 := Nat.floor_le h2nonneg
      have hlt2 := Nat.lt_floor_add_one ((N : ℝ) * v s₂)
      have hv_diff : |v s₁ - v s₂| = |u s₁ - u s₂| := by
        simp only [v]; rw [show (1 - u s₁) - (1 - u s₂) = -(u s₁ - u s₂) by ring, abs_neg]
      have hmul : (1 : ℝ) ≤ |(N : ℝ) * v s₁ - (N : ℝ) * v s₂| := by
        rw [← mul_sub, abs_mul, abs_of_pos hNR, hv_diff]
        calc (1 : ℝ) = (N : ℝ) * (1 / (N : ℝ)) := by field_simp [hNR.ne']
          _ ≤ (N : ℝ) * |u s₁ - u s₂| := mul_le_mul_of_nonneg_left hgap hNR.le
      have hcast : ((idx s₁ : ℕ) : ℝ) = ((idx s₂ : ℕ) : ℝ) := by exact_mod_cast heq
      rcases le_or_gt ((N : ℝ) * v s₁) ((N : ℝ) * v s₂) with hle' | hgt'
      · rw [abs_of_nonpos (by linarith)] at hmul; linarith
      · rw [abs_of_pos (by linarith)] at hmul; linarith
    have hterm : ∀ s ∈ Ω₂, fejer (2 * N) (θ s - θ r) ≤ (N : ℝ) ^ 2 / 4 * (1 / (idx s : ℝ) ^ 2) := by
      intro s hs
      have hs' := (Finset.mem_filter.mp hs).1
      have hgt := (Finset.mem_filter.mp hs).2
      have hpos_idx : 0 < idx s := (Finset.mem_Icc.mp (hmaps s hs)).1
      have hidx_posR : (0 : ℝ) < (idx s : ℝ) := Nat.cast_pos.mpr hpos_idx
      have hv_nonneg : 0 ≤ v s := by simp only [v]; linarith [Int.fract_lt_one (θ s - θ r)]
      have hsin_eq : Real.sin (Real.pi * u s) = Real.sin (Real.pi * v s) := by
        rw [show Real.pi * u s = Real.pi - Real.pi * v s by simp only [v]; ring,
          Real.sin_pi_sub]
      have hsin_lb : 2 * ((idx s : ℝ) / (N : ℝ)) ≤ Real.sin (Real.pi * u s) := by
        rw [hsin_eq]
        have hfl : (idx s : ℝ) / (N : ℝ) ≤ v s := by
          rw [div_le_iff₀ hNR, mul_comm]
          exact Nat.floor_le (mul_nonneg hNR.le hv_nonneg)
        have hml := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hv_nonneg)
          (by simp only [v]; nlinarith [Real.pi_pos, hgt] : Real.pi * v s ≤ Real.pi / 2)
        have hsimp : 2 / Real.pi * (Real.pi * v s) = 2 * v s := by
          field_simp [Real.pi_ne_zero]
        linarith
      have hratio_pos : 0 < 2 * ((idx s : ℝ) / (N : ℝ)) := by positivity
      have hsin_pos : 0 < Real.sin (Real.pi * u s) := lt_of_lt_of_le hratio_pos hsin_lb
      rw [hfejer_u s]
      calc fejer (2 * N) (u s)
          ≤ 1 / (Real.sin (Real.pi * u s)) ^ 2 := fejer_le_inv_sin_sq (2 * N) hsin_pos.ne'
        _ ≤ 1 / (2 * ((idx s : ℝ) / (N : ℝ))) ^ 2 :=
            one_div_le_one_div_of_le (sq_pos_of_pos hratio_pos)
              (sq_le_sq' (by linarith) hsin_lb)
        _ = (N : ℝ) ^ 2 / 4 * (1 / (idx s : ℝ) ^ 2) := by
            field_simp [hNR.ne', hidx_posR.ne']; norm_num
    calc ∑ s ∈ Ω₂, fejer (2 * N) (θ s - θ r)
        ≤ ∑ s ∈ Ω₂, (N : ℝ) ^ 2 / 4 * (1 / (idx s : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (N : ℝ) ^ 2 / 4 * ∑ s ∈ Ω₂, (1 : ℝ) / (idx s : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ = (N : ℝ) ^ 2 / 4 * ∑ k ∈ Ω₂.image idx, (1 : ℝ) / (k : ℝ) ^ 2 := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ (N : ℝ) ^ 2 / 4 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun _ _ _ => by positivity)) (by positivity)
          intro k hk
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
          exact hmaps s hs
      _ ≤ (N : ℝ) ^ 2 / 4 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two N) (by positivity)
      _ = (N : ℝ) ^ 2 / 2 := by ring
  have hcast : ((2 * N : ℕ) : ℝ) ^ 2 = 4 * (N : ℝ) ^ 2 := by push_cast; ring
  linarith

/-! ### Part 4: Large Sieve inequality via Fejér + Schur's test + 3-line Cauchy–Schwarz -/

private lemma large_sieve_bound {ι : Type*} [DecidableEq ι] (Ω : Finset ι) (θ : ι → ℝ)
    (N : ℕ) (hN : 0 < N) (R : Finset ℕ) (hR : R ⊆ Finset.Icc 1 N)
    (hsep : ∀ r ∈ Ω, ∀ s ∈ Ω, r ≠ s → ∀ k : ℤ, (1 : ℝ) / (N : ℝ) ≤ |θ s - θ r - k|) :
    ∑ r ∈ Ω, ‖expSum R (θ r)‖ ^ 2 ≤ 5 * (N : ℝ) * (R.card : ℝ) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let L : ℝ := ∑ r ∈ Ω, ‖expSum R (θ r)‖ ^ 2
  by_cases hL : L = 0
  · rw [show ∑ r ∈ Ω, ‖expSum R (θ r)‖ ^ 2 = L from rfl, hL]
    positivity
  have hLpos : 0 < L := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hL)
  let c : ι → ℂ := fun r => starRingEnd ℂ (expSum R (θ r))
  -- Step A: Dual bound ∑_{n ∈ Icc 1 N} ‖∑_{r ∈ Ω} c r * e(n * θ r)‖^2 ≤ 5 * N * L
  have hdual : ∑ n ∈ Finset.Icc 1 N, ‖∑ r ∈ Ω, c r * eChar ((n : ℝ) * θ r)‖ ^ 2 ≤ 5 * (N : ℝ) * L := by
    let M := 2 * N
    have hmaj : (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖∑ r ∈ Ω, c r * eChar ((n : ℝ) * θ r)‖ ^ 2 ≤
        ∑ h ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
          (((M : ℤ) - |h| : ℤ) : ℝ) * ‖∑ r ∈ Ω, c r * eChar ((h : ℝ) * θ r)‖ ^ 2 := by
      have hterm_nonneg : ∀ h ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
          0 ≤ (((M : ℤ) - |h| : ℤ) : ℝ) * ‖∑ r ∈ Ω, c r * eChar ((h : ℝ) * θ r)‖ ^ 2 := by
        intro h hh
        have hhh := Finset.mem_Icc.mp hh
        have hle : (0 : ℤ) ≤ (M : ℤ) - |h| := by
          rcases le_or_gt 0 h with h0 | h0
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_neg h0]; omega
        exact mul_nonneg (by exact_mod_cast hle) (sq_nonneg _)
      let emb : Finset ℤ := (Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ))
      have hemb_sub : emb ⊆ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by
        intro h hh
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hh
        have hn' := Finset.mem_Icc.mp hn
        rw [Finset.mem_Icc]
        omega
      calc (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖∑ r ∈ Ω, c r * eChar ((n : ℝ) * θ r)‖ ^ 2
          = ∑ n ∈ Finset.Icc 1 N, (N : ℝ) * ‖∑ r ∈ Ω, c r * eChar ((n : ℝ) * θ r)‖ ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ ∑ n ∈ Finset.Icc 1 N,
              (((M : ℤ) - |(n : ℤ)| : ℤ) : ℝ) * ‖∑ r ∈ Ω, c r * eChar (((n : ℤ) : ℝ) * θ r)‖ ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn' := Finset.mem_Icc.mp hn
            have hw : (N : ℝ) ≤ (((M : ℤ) - |(n : ℤ)| : ℤ) : ℝ) := by
              rw [abs_of_nonneg (Int.natCast_nonneg n)]
              have : (N : ℤ) ≤ (M : ℤ) - (n : ℤ) := by omega
              exact_mod_cast this
            simpa using mul_le_mul_of_nonneg_right hw (sq_nonneg _)
        _ = ∑ h ∈ emb, (((M : ℤ) - |h| : ℤ) : ℝ) * ‖∑ r ∈ Ω, c r * eChar ((h : ℝ) * θ r)‖ ^ 2 := by
            symm
            exact Finset.sum_image (f := fun h : ℤ =>
              (((M : ℤ) - |h| : ℤ) : ℝ) * ‖∑ r ∈ Ω, c r * eChar ((h : ℝ) * θ r)‖ ^ 2)
              (fun _ _ _ _ h => Int.ofNat.inj h)
        _ ≤ ∑ h ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
              (((M : ℤ) - |h| : ℤ) : ℝ) * ‖∑ r ∈ Ω, c r * eChar ((h : ℝ) * θ r)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hemb_sub (fun h hh _ => hterm_nonneg h hh)
    -- Expand RHS in ℂ and take real part
    have hrhsC :
        ((∑ h ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
          (((M : ℤ) - |h| : ℤ) : ℝ) * ‖∑ r ∈ Ω, c r * eChar ((h : ℝ) * θ r)‖ ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ Ω, ∑ s ∈ Ω, c r * starRingEnd ℂ (c s) * ((fejer M (θ r - θ s) : ℝ) : ℂ) := by
      have hexp : ∀ h : ℤ,
          ((‖∑ r ∈ Ω, c r * eChar ((h : ℝ) * θ r)‖ ^ 2 : ℝ) : ℂ) =
            ∑ r ∈ Ω, ∑ s ∈ Ω, c r * starRingEnd ℂ (c s) * eChar ((h : ℝ) * (θ r - θ s)) := by
        intro h
        push_cast
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul, eChar_conj]
        have he : eChar ((h : ℝ) * θ r) * eChar (-((h : ℝ) * θ s)) =
            eChar ((h : ℝ) * (θ r - θ s)) := by
          rw [← eChar_add]; congr 1; ring
        calc c r * eChar ((h : ℝ) * θ r) * (starRingEnd ℂ (c s) * eChar (-((h : ℝ) * θ s)))
            = c r * starRingEnd ℂ (c s) * (eChar ((h : ℝ) * θ r) * eChar (-((h : ℝ) * θ s))) := by ring
          _ = c r * starRingEnd ℂ (c s) * eChar ((h : ℝ) * (θ r - θ s)) := by rw [he]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [fejer_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    have hrhs_le :
        ∑ h ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
          (((M : ℤ) - |h| : ℤ) : ℝ) * ‖∑ r ∈ Ω, c r * eChar ((h : ℝ) * θ r)‖ ^ 2 ≤
        5 * (N : ℝ) ^ 2 * L := by
      have hre :
          ∑ h ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
            (((M : ℤ) - |h| : ℤ) : ℝ) * ‖∑ r ∈ Ω, c r * eChar ((h : ℝ) * θ r)‖ ^ 2 =
          (∑ r ∈ Ω, ∑ s ∈ Ω, c r * starRingEnd ℂ (c s) * ((fejer M (θ r - θ s) : ℝ) : ℂ)).re := by
        rw [← hrhsC, Complex.ofReal_re]
      rw [hre]
      have hbound_re :
          (∑ r ∈ Ω, ∑ s ∈ Ω, c r * starRingEnd ℂ (c s) * ((fejer M (θ r - θ s) : ℝ) : ℂ)).re ≤
          ∑ r ∈ Ω, ∑ s ∈ Ω, ((‖c r‖ ^ 2 + ‖c s‖ ^ 2) / 2) * fejer M (θ r - θ s) := by
        simp only [Complex.re_sum]
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
        have hfejer_nn : 0 ≤ fejer M (θ r - θ s) := sq_nonneg _
        have h1 : (c r * starRingEnd ℂ (c s) * ((fejer M (θ r - θ s) : ℝ) : ℂ)).re ≤
            ‖c r * starRingEnd ℂ (c s) * ((fejer M (θ r - θ s) : ℝ) : ℂ)‖ :=
          Complex.re_le_norm _
        rw [norm_mul, norm_mul, Complex.norm_conj (c s), Complex.norm_real,
          Real.norm_of_nonneg hfejer_nn] at h1
        have ham : ‖c r‖ * ‖c s‖ ≤ (‖c r‖ ^ 2 + ‖c s‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖c r‖ - ‖c s‖)]
        exact h1.trans (mul_le_mul_of_nonneg_right ham hfejer_nn)
      have hsymm : ∀ r s, fejer M (θ r - θ s) = fejer M (θ s - θ r) := by
        intro r s
        unfold fejer
        have hconj : ∑ k ∈ Finset.range M, eChar ((k : ℝ) * (θ r - θ s)) =
            starRingEnd ℂ (∑ k ∈ Finset.range M, eChar ((k : ℝ) * (θ s - θ r))) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [eChar_conj]
          congr 1
          ring
        rw [hconj, Complex.norm_conj]
      calc (∑ r ∈ Ω, ∑ s ∈ Ω, c r * starRingEnd ℂ (c s) * ((fejer M (θ r - θ s) : ℝ) : ℂ)).re
          ≤ ∑ r ∈ Ω, ∑ s ∈ Ω, ((‖c r‖ ^ 2 + ‖c s‖ ^ 2) / 2) * fejer M (θ r - θ s) := hbound_re
        _ = ∑ r ∈ Ω, ‖c r‖ ^ 2 * ∑ s ∈ Ω, fejer M (θ s - θ r) := by
            have h1 : ∑ r ∈ Ω, ∑ s ∈ Ω, ((‖c r‖ ^ 2 + ‖c s‖ ^ 2) / 2) * fejer M (θ r - θ s) =
                (1 / 2) * (∑ r ∈ Ω, ∑ s ∈ Ω, ‖c r‖ ^ 2 * fejer M (θ s - θ r)) +
                (1 / 2) * (∑ r ∈ Ω, ∑ s ∈ Ω, ‖c s‖ ^ 2 * fejer M (θ r - θ s)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [hsymm r s]
              ring
            rw [h1, Finset.sum_comm (s := Ω) (t := Ω) (f := fun r s => ‖c s‖ ^ 2 * fejer M (θ r - θ s))]
            simp_rw [← Finset.mul_sum]
            ring
        _ ≤ ∑ r ∈ Ω, ‖c r‖ ^ 2 * (5 * (N : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun r hr =>
              mul_le_mul_of_nonneg_left (fejer_row_sum_le Ω θ N hN hsep r hr) (sq_nonneg _)
        _ = 5 * (N : ℝ) ^ 2 * L := by
            rw [← Finset.sum_mul]
            have hcnorm : ∑ r ∈ Ω, ‖c r‖ ^ 2 = L := by
              refine Finset.sum_congr rfl fun r _ => ?_
              simp [c]
            rw [hcnorm]
            ring
    have hmul := hmaj.trans hrhs_le
    nlinarith
  -- Step B: 3-line Cauchy–Schwarz duality: L^2 ≤ R.card * (5 * N * L)
  have hLC : (L : ℂ) = ∑ n ∈ R, ∑ r ∈ Ω, c r * eChar ((n : ℝ) * θ r) := by
    have h1 : (L : ℂ) = ∑ r ∈ Ω, c r * expSum R (θ r) := by
      dsimp only [L, c]
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_comm, Complex.mul_conj']
    rw [h1]
    simp_rw [expSum, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hLle : L ≤ ∑ n ∈ R, ‖∑ r ∈ Ω, c r * eChar ((n : ℝ) * θ r)‖ := by
    have h1 : L = ‖(L : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hLpos.le]
    rw [h1, hLC]
    exact norm_sum_le _ _
  have hLsq : L ^ 2 ≤ (R.card : ℝ) * ∑ n ∈ R, ‖∑ r ∈ Ω, c r * eChar ((n : ℝ) * θ r)‖ ^ 2 := by
    calc L ^ 2 ≤ (∑ n ∈ R, ‖∑ r ∈ Ω, c r * eChar ((n : ℝ) * θ r)‖) ^ 2 :=
          sq_le_sq' (by linarith) hLle
      _ ≤ (R.card : ℝ) * ∑ n ∈ R, ‖∑ r ∈ Ω, c r * eChar ((n : ℝ) * θ r)‖ ^ 2 :=
          _root_.sq_sum_le_card_mul_sum_sq
  have hRsub : ∑ n ∈ R, ‖∑ r ∈ Ω, c r * eChar ((n : ℝ) * θ r)‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, ‖∑ r ∈ Ω, c r * eChar ((n : ℝ) * θ r)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => sq_nonneg _)
  have hfinal : L ^ 2 ≤ 5 * (N : ℝ) * (R.card : ℝ) * L := by
    calc L ^ 2 ≤ (R.card : ℝ) * ∑ n ∈ R, ‖∑ r ∈ Ω, c r * eChar ((n : ℝ) * θ r)‖ ^ 2 := hLsq
      _ ≤ (R.card : ℝ) * (5 * (N : ℝ) * L) :=
          mul_le_mul_of_nonneg_left (hRsub.trans hdual) (Nat.cast_nonneg _)
      _ = 5 * (N : ℝ) * (R.card : ℝ) * L := by ring
  nlinarith

/-! ### Part 5: Main theorem -/

private lemma main_gen {m : ℕ} (hm : 1000 ≤ m) (N : ℕ) (p : Fin m → ℕ)
    (A : (i : Fin m) → Finset (ZMod (p i)))
    (hp : ∀ i, (p i).Prime)
    (hmono : StrictMono p)
    (hN : (p ⟨m - 1, by omega⟩) ^ 2 < N)
    (hA : ∀ i, (A i).card = (p i) / 2) :
    10 * ((Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)).card ≤ N := by
  set remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
  by_cases hR0 : remaining.card = 0
  · omega
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  have hNpos : 0 < N := by
    have : 0 < (p lastIdx) ^ 2 := by have := (hp lastIdx).pos; positivity
    omega
  have hp_le : ∀ i : Fin m, p i ≤ p lastIdx := fun i => by
    have hi : i ≤ lastIdx := Fin.le_def.mpr (by dsimp [lastIdx]; omega)
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact le_rfl
    · exact (hmono hlt).le
  let Ω : Finset (Fin m × ℕ) :=
    (Finset.univ : Finset (Fin m)).biUnion fun i =>
      (Finset.Ico 1 (p i)).map ⟨fun b => (i, b), fun _ _ h => (Prod.mk.inj h).2⟩
  let θ : Fin m × ℕ → ℝ := fun ib => (ib.2 : ℝ) / (p ib.1 : ℝ)
  have hlb : 500 * (remaining.card : ℝ) ^ 2 ≤
      ∑ r ∈ Ω, ‖expSum remaining (θ r)‖ ^ 2 := by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
        (fun i => (Finset.Ico 1 (p i)).map ⟨fun b => (i, b), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨i, b⟩ h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_map.mp h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    rw [Finset.sum_biUnion hdisj]
    have hprime : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        (1 / 2 : ℝ) * (remaining.card : ℝ) ^ 2 ≤
          ∑ r ∈ (Finset.Ico 1 (p i)).map ⟨fun b => (i, b), fun _ _ h => (Prod.mk.inj h).2⟩,
            ‖expSum remaining (θ r)‖ ^ 2 := by
      intro i _
      rw [Finset.sum_map]
      exact prime_variance_lower (hp i) remaining (A i) (hA i)
        (fun n hn => (Finset.mem_filter.mp hn).2 i)
    have hmR : (1000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    calc 500 * (remaining.card : ℝ) ^ 2
        ≤ (m : ℝ) * ((1 / 2 : ℝ) * (remaining.card : ℝ) ^ 2) := by nlinarith [sq_nonneg (remaining.card : ℝ)]
      _ = ∑ _i ∈ (Finset.univ : Finset (Fin m)), (1 / 2 : ℝ) * (remaining.card : ℝ) ^ 2 := by
          simp
      _ ≤ _ := Finset.sum_le_sum hprime
  have hsep : ∀ r ∈ Ω, ∀ s ∈ Ω, r ≠ s → ∀ k : ℤ, (1 : ℝ) / (N : ℝ) ≤ |θ s - θ r - k| := by
    intro ⟨i₁, b₁⟩ h1 ⟨i₂, b₂⟩ h2 hne k
    obtain ⟨j₁, _, hm1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨b₁', hb1', heq1⟩ := Finset.mem_map.mp hm1
    have hi1 : i₁ = j₁ := (Prod.mk.inj heq1).1.symm
    have hb1 : b₁ = b₁' := (Prod.mk.inj heq1).2.symm
    subst hi1 hb1
    obtain ⟨j₂, _, hm2⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨b₂', hb2', heq2⟩ := Finset.mem_map.mp hm2
    have hi2 : i₂ = j₂ := (Prod.mk.inj heq2).1.symm
    have hb2 : b₂ = b₂' := (Prod.mk.inj heq2).2.symm
    subst hi2 hb2
    have hb1_bounds := Finset.mem_Ico.mp hb1'
    have hb2_bounds := Finset.mem_Ico.mp hb2'
    have hp1_pos : (0 : ℝ) < (p i₁ : ℝ) := Nat.cast_pos.mpr (hp i₁).pos
    have hp2_pos : (0 : ℝ) < (p i₂ : ℝ) := Nat.cast_pos.mpr (hp i₂).pos
    let M : ℤ := (b₂ : ℤ) * (p i₁ : ℤ) - (b₁ : ℤ) * (p i₂ : ℤ) - k * (p i₁ : ℤ) * (p i₂ : ℤ)
    have hM_ne : M ≠ 0 := by
      intro hM0
      by_cases hi : i₁ = i₂
      · subst hi
        have hbb : b₁ ≠ b₂ := fun h => hne (by rw [h])
        have hdvd : (p i₁ : ℤ) ∣ ((b₂ : ℤ) - (b₁ : ℤ)) := by
          refine ⟨k, ?_⟩
          have : ((b₂ : ℤ) - (b₁ : ℤ)) * (p i₁ : ℤ) = k * (p i₁ : ℤ) * (p i₁ : ℤ) := by
            dsimp only [M] at hM0; linarith
          have hpz : (p i₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (hp i₁).ne_zero
          exact mul_right_cancel₀ hpz (by linarith)
        obtain ⟨c, hc⟩ := hdvd
        rcases lt_trichotomy c 0 with hlt | rfl | hgt
        · nlinarith
        · omega
        · nlinarith
      · have hpne : p i₁ ≠ p i₂ := fun h => hi (hmono.injective h)
        have hcop : Nat.Coprime (p i₁) (p i₂) := (Nat.coprime_primes (hp i₁) (hp i₂)).mpr hpne
        have hdvdZ : (p i₁ : ℤ) ∣ (b₁ : ℤ) * (p i₂ : ℤ) := by
          refine ⟨(b₂ : ℤ) - k * (p i₂ : ℤ), ?_⟩
          dsimp only [M] at hM0; linarith
        have hdvdN : p i₁ ∣ b₁ * p i₂ := by exact_mod_cast hdvdZ
        have hdvd_b1 : p i₁ ∣ b₁ := hcop.dvd_of_dvd_mul_right hdvdN
        have hle := Nat.le_of_dvd hb1_bounds.1 hdvd_b1
        omega
    have hMabs : (1 : ℝ) ≤ |(M : ℝ)| := by
      have : (1 : ℤ) ≤ |M| := Int.one_le_abs hM_ne
      exact_mod_cast this
    have heq : θ (i₂, b₂) - θ (i₁, b₁) - (k : ℝ) = (M : ℝ) / ((p i₁ : ℝ) * (p i₂ : ℝ)) := by
      dsimp only [θ, M]
      push_cast
      field_simp [hp1_pos.ne', hp2_pos.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hp1_pos hp2_pos)]
    have hprod_le : (p i₁ : ℝ) * (p i₂ : ℝ) ≤ (N : ℝ) := by
      have hnat : p i₁ * p i₂ ≤ N := by
        calc p i₁ * p i₂ ≤ p lastIdx * p lastIdx := Nat.mul_le_mul (hp_le i₁) (hp_le i₂)
          _ = (p lastIdx) ^ 2 := by ring
          _ ≤ N := hN.le
      exact_mod_cast hnat
    calc (1 : ℝ) / (N : ℝ)
        ≤ 1 / ((p i₁ : ℝ) * (p i₂ : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hp1_pos hp2_pos) hprod_le
      _ ≤ |(M : ℝ)| / ((p i₁ : ℝ) * (p i₂ : ℝ)) :=
          div_le_div_of_nonneg_right hMabs (mul_pos hp1_pos hp2_pos).le
  have hub := large_sieve_bound Ω θ N hNpos remaining (Finset.filter_subset _ _) hsep
  have hRpos : (0 : ℝ) < (remaining.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR0)
  have hineq : (10 * remaining.card : ℝ) ≤ (N : ℝ) := by nlinarith
  exact_mod_cast hineq

theorem main :
    ∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
      (∀ i, (p i).Prime) →
      StrictMono p →
      (p 999) ^ 2 < N →
      (∀ i, (A i).card = (p i) / 2) →
      10 * remaining.card ≤ N :=
  fun N p A hp hmono hN hA => main_gen (m := 1000) le_rfl N p A hp hmono hN hA

end Green44LargeSieveSqrt
