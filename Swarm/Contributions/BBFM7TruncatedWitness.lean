import Swarm.Contributions.BBFM7TruncatedCounter

open Polynomial
namespace Swarm.BBFM7.TruncatedCounter

def triple (R m k : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  (alt (computedGeom R m) (k-1), alt (computedGeom R m) k,
   alt (computedGeom R m) (k+1), alt (computedSmooth R m) (k-1),
   alt (computedSmooth R m) k, alt (computedSmooth R m) (k+1))

theorem triple_source (R m k : ℕ) (hk : k+1≤R) (hc : k+1<m+1) :
    triple R m k =
      ((residualGeom m).coeff (k-1), (residualGeom m).coeff k,
       (residualGeom m).coeff (k+1), (residualSmooth m).coeff (k-1),
       (residualSmooth m).coeff k, (residualSmooth m).coeff (k+1)) := by
  unfold triple
  rw [← residualGeom_coeff R m (k-1) (by omega) (by omega),
      ← residualGeom_coeff R m k (by omega) (by omega),
      ← residualGeom_coeff R m (k+1) hk hc,
      ← residualSmooth_coeff R m (k-1) (by omega),
      ← residualSmooth_coeff R m k (by omega),
      ← residualSmooth_coeff R m (k+1) hk]

/-- The remaining finite equality is explicitly stated as a hypothesis. -/
theorem residual_mixed_of_certificate
    (h : triple 15 2457 14 =
      (22451523035669781510091127945267667633265443575981688,
       7530490991786080510975610036060559524379351722419952776,
       2362009001369916116728444322952010546649243115104750522776,
       199087576616182893124205687973386877036948908599944,
       69873018424379794167236815089727733350435549710446264,
       22887686394149014692786323490786304563541830005137195688)) :
    mixed 4914
      ((residualGeom 2457).coeff 13) ((residualGeom 2457).coeff 14)
      ((residualGeom 2457).coeff 15) ((residualSmooth 2457).coeff 13)
      ((residualSmooth 2457).coeff 14) ((residualSmooth 2457).coeff 15) < 0 := by
  have he := (triple_source 15 2457 14 (by decide) (by decide)).symm.trans h
  simp only [Prod.mk.injEq] at he
  obtain ⟨ha,hb,hc,hA,hB,hC⟩ := he
  rw [ha,hb,hc,hA,hB,hC]
  exact arithmetic_residual_mixed

theorem geometric_margin_of_certificate
    (h : triple 12 795 11 =
      (580978286506395310727710991945960192,
       79326336423615464931851117872446184048,
       9957975065418633042487941894127655907392,
       12805342068933796142962034785631106,
       1850591620238512750953101908998165454,
       245136348339285410591015543248485594278)) :
    margin 1590 ((residualGeom 795).coeff 10) ((residualGeom 795).coeff 11)
      ((residualGeom 795).coeff 12) ((residualSmooth 795).coeff 10)
      ((residualSmooth 795).coeff 11) < 0 := by
  have he := (triple_source 12 795 11 (by decide) (by decide)).symm.trans h
  simp only [Prod.mk.injEq] at he
  obtain ⟨ha,hb,hc,hA,hB,_⟩ := he
  rw [ha,hb,hc,hA,hB]
  exact arithmetic_geometric_margin

end Swarm.BBFM7.TruncatedCounter
