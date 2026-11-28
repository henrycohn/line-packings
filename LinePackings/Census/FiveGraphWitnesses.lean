module

public import LinePackings.Census.FiveGraphs

/-! Explicit witnesses and a complete check of all 3^6 normalized signed graphs.
No external enumeration result is assumed: the final theorem checks every input.
-/

@[expose] public section

namespace LinePackings.Census

private def graphWitnesses : List GraphWitness :=
  [
    ⟨some 4, ⟨(![0, 1, 2, 4, 3] : Fin 5 → Fin 5), ![0, 1, 2, 4, 3],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 1, ⟨(![3, 2, 1, 0, 4] : Fin 5 → Fin 5), ![3, 2, 1, 0, 4],
      by decide, by decide⟩, ![false, true, false, false, true]⟩,
    ⟨some 0, ⟨(![1, 0, 3, 4, 2] : Fin 5 → Fin 5), ![1, 0, 4, 2, 3],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![3, 0, 1, 2, 4] : Fin 5 → Fin 5), ![1, 2, 3, 0, 4],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 4, ⟨(![0, 1, 2, 3, 4] : Fin 5 → Fin 5), ![0, 1, 2, 3, 4],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 1, ⟨(![3, 1, 2, 0, 4] : Fin 5 → Fin 5), ![3, 1, 2, 0, 4],
      by decide, by decide⟩, ![false, true, false, false, true]⟩,
    ⟨some 0, ⟨(![1, 0, 4, 3, 2] : Fin 5 → Fin 5), ![1, 0, 4, 3, 2],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![3, 1, 0, 2, 4] : Fin 5 → Fin 5), ![2, 1, 3, 0, 4],
      by decide, by decide⟩, ![false, true, false, false, false]⟩,
    ⟨some 0, ⟨(![2, 0, 3, 4, 1] : Fin 5 → Fin 5), ![1, 4, 0, 2, 3],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![3, 0, 2, 1, 4] : Fin 5 → Fin 5), ![1, 3, 2, 0, 4],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 0, ⟨(![2, 0, 4, 3, 1] : Fin 5 → Fin 5), ![1, 4, 0, 3, 2],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![3, 2, 0, 1, 4] : Fin 5 → Fin 5), ![2, 3, 1, 0, 4],
      by decide, by decide⟩, ![false, true, false, false, false]⟩,
    ⟨some 3, ⟨(![0, 1, 2, 3, 4] : Fin 5 → Fin 5), ![0, 1, 2, 3, 4],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨none, ⟨(![0, 1, 2, 3, 4] : Fin 5 → Fin 5), ![0, 1, 2, 3, 4],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 4, ⟨(![0, 1, 3, 4, 2] : Fin 5 → Fin 5), ![0, 1, 4, 2, 3],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 0, ⟨(![1, 0, 2, 4, 3] : Fin 5 → Fin 5), ![1, 0, 2, 4, 3],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![2, 3, 1, 0, 4] : Fin 5 → Fin 5), ![3, 2, 0, 1, 4],
      by decide, by decide⟩, ![false, true, false, false, true]⟩,
    ⟨some 1, ⟨(![2, 0, 1, 3, 4] : Fin 5 → Fin 5), ![1, 2, 0, 3, 4],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![1, 4, 2, 0, 3] : Fin 5 → Fin 5), ![3, 0, 2, 4, 1],
      by decide, by decide⟩, ![false, true, false, false, true]⟩,
    ⟨some 1, ⟨(![1, 0, 2, 4, 3] : Fin 5 → Fin 5), ![1, 0, 2, 4, 3],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![1, 4, 3, 0, 2] : Fin 5 → Fin 5), ![3, 0, 4, 2, 1],
      by decide, by decide⟩, ![false, true, false, false, true]⟩,
    ⟨none, ⟨(![1, 2, 3, 4, 0] : Fin 5 → Fin 5), ![4, 0, 1, 2, 3],
      by decide, by decide⟩, ![false, false, false, true, false]⟩,
    ⟨some 2, ⟨(![0, 1, 3, 4, 2] : Fin 5 → Fin 5), ![0, 1, 4, 2, 3],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 1, ⟨(![1, 0, 3, 4, 2] : Fin 5 → Fin 5), ![1, 0, 4, 2, 3],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 2, ⟨(![0, 1, 2, 4, 3] : Fin 5 → Fin 5), ![0, 1, 2, 4, 3],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 4, ⟨(![0, 1, 4, 3, 2] : Fin 5 → Fin 5), ![0, 1, 4, 3, 2],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 0, ⟨(![1, 0, 2, 3, 4] : Fin 5 → Fin 5), ![1, 0, 2, 3, 4],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![2, 4, 1, 0, 3] : Fin 5 → Fin 5), ![3, 2, 0, 4, 1],
      by decide, by decide⟩, ![false, true, false, false, true]⟩,
    ⟨some 1, ⟨(![2, 0, 1, 4, 3] : Fin 5 → Fin 5), ![1, 2, 0, 4, 3],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![1, 3, 2, 0, 4] : Fin 5 → Fin 5), ![3, 0, 2, 1, 4],
      by decide, by decide⟩, ![false, true, false, false, true]⟩,
    ⟨some 1, ⟨(![1, 0, 2, 3, 4] : Fin 5 → Fin 5), ![1, 0, 2, 3, 4],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![1, 3, 4, 0, 2] : Fin 5 → Fin 5), ![3, 0, 4, 1, 2],
      by decide, by decide⟩, ![false, true, false, false, true]⟩,
    ⟨none, ⟨(![1, 2, 3, 4, 0] : Fin 5 → Fin 5), ![4, 0, 1, 2, 3],
      by decide, by decide⟩, ![false, false, true, false, false]⟩,
    ⟨some 2, ⟨(![0, 1, 4, 3, 2] : Fin 5 → Fin 5), ![0, 1, 4, 3, 2],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 1, ⟨(![1, 0, 4, 3, 2] : Fin 5 → Fin 5), ![1, 0, 4, 3, 2],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 2, ⟨(![0, 1, 2, 3, 4] : Fin 5 → Fin 5), ![0, 1, 2, 3, 4],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨none, ⟨(![0, 1, 2, 4, 3] : Fin 5 → Fin 5), ![0, 1, 2, 4, 3],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 1, ⟨(![1, 3, 0, 4, 2] : Fin 5 → Fin 5), ![2, 0, 4, 1, 3],
      by decide, by decide⟩, ![false, true, false, false, false]⟩,
    ⟨some 2, ⟨(![0, 2, 1, 4, 3] : Fin 5 → Fin 5), ![0, 2, 1, 4, 3],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 1, ⟨(![1, 4, 0, 3, 2] : Fin 5 → Fin 5), ![2, 0, 4, 3, 1],
      by decide, by decide⟩, ![false, true, false, false, false]⟩,
    ⟨some 2, ⟨(![0, 2, 1, 3, 4] : Fin 5 → Fin 5), ![0, 2, 1, 3, 4],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 4, ⟨(![0, 1, 3, 2, 4] : Fin 5 → Fin 5), ![0, 1, 3, 2, 4],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 1, ⟨(![2, 1, 3, 0, 4] : Fin 5 → Fin 5), ![3, 1, 0, 2, 4],
      by decide, by decide⟩, ![false, true, false, false, true]⟩,
    ⟨some 0, ⟨(![1, 0, 4, 2, 3] : Fin 5 → Fin 5), ![1, 0, 3, 4, 2],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![2, 1, 0, 3, 4] : Fin 5 → Fin 5), ![2, 1, 0, 3, 4],
      by decide, by decide⟩, ![false, true, false, false, false]⟩,
    ⟨some 0, ⟨(![2, 0, 3, 1, 4] : Fin 5 → Fin 5), ![1, 3, 0, 2, 4],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![2, 0, 3, 1, 4] : Fin 5 → Fin 5), ![1, 3, 0, 2, 4],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 0, ⟨(![3, 0, 4, 2, 1] : Fin 5 → Fin 5), ![1, 4, 3, 0, 2],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 3, ⟨(![0, 1, 3, 2, 4] : Fin 5 → Fin 5), ![0, 1, 3, 2, 4],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 1, ⟨(![2, 3, 0, 1, 4] : Fin 5 → Fin 5), ![2, 3, 0, 1, 4],
      by decide, by decide⟩, ![false, true, false, false, false]⟩,
    ⟨some 4, ⟨(![0, 1, 4, 2, 3] : Fin 5 → Fin 5), ![0, 1, 3, 4, 2],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 0, ⟨(![1, 0, 3, 2, 4] : Fin 5 → Fin 5), ![1, 0, 3, 2, 4],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![2, 1, 4, 0, 3] : Fin 5 → Fin 5), ![3, 1, 0, 4, 2],
      by decide, by decide⟩, ![false, true, false, false, true]⟩,
    ⟨some 1, ⟨(![2, 1, 0, 4, 3] : Fin 5 → Fin 5), ![2, 1, 0, 4, 3],
      by decide, by decide⟩, ![false, true, false, false, false]⟩,
    ⟨some 1, ⟨(![1, 2, 3, 0, 4] : Fin 5 → Fin 5), ![3, 0, 1, 2, 4],
      by decide, by decide⟩, ![false, true, false, false, true]⟩,
    ⟨some 1, ⟨(![1, 0, 3, 2, 4] : Fin 5 → Fin 5), ![1, 0, 3, 2, 4],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![1, 2, 4, 0, 3] : Fin 5 → Fin 5), ![3, 0, 1, 4, 2],
      by decide, by decide⟩, ![false, true, false, false, true]⟩,
    ⟨none, ⟨(![1, 2, 3, 4, 0] : Fin 5 → Fin 5), ![4, 0, 1, 2, 3],
      by decide, by decide⟩, ![false, true, false, false, false]⟩,
    ⟨some 2, ⟨(![0, 1, 4, 2, 3] : Fin 5 → Fin 5), ![0, 1, 3, 4, 2],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 1, ⟨(![1, 0, 4, 2, 3] : Fin 5 → Fin 5), ![1, 0, 3, 4, 2],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 2, ⟨(![0, 1, 3, 2, 4] : Fin 5 → Fin 5), ![0, 1, 3, 2, 4],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨none, ⟨(![0, 1, 3, 4, 2] : Fin 5 → Fin 5), ![0, 1, 4, 2, 3],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 1, ⟨(![1, 2, 0, 4, 3] : Fin 5 → Fin 5), ![2, 0, 1, 4, 3],
      by decide, by decide⟩, ![false, true, false, false, false]⟩,
    ⟨some 2, ⟨(![0, 2, 4, 1, 3] : Fin 5 → Fin 5), ![0, 3, 1, 4, 2],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 1, ⟨(![1, 4, 0, 2, 3] : Fin 5 → Fin 5), ![2, 0, 3, 4, 1],
      by decide, by decide⟩, ![false, true, false, false, false]⟩,
    ⟨some 2, ⟨(![0, 3, 1, 2, 4] : Fin 5 → Fin 5), ![0, 2, 3, 1, 4],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 0, ⟨(![2, 0, 4, 1, 3] : Fin 5 → Fin 5), ![1, 3, 0, 4, 2],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 0, ⟨(![3, 0, 4, 1, 2] : Fin 5 → Fin 5), ![1, 3, 4, 0, 2],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 3, ⟨(![0, 1, 4, 2, 3] : Fin 5 → Fin 5), ![0, 1, 3, 4, 2],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 1, ⟨(![2, 0, 4, 1, 3] : Fin 5 → Fin 5), ![1, 3, 0, 4, 2],
      by decide, by decide⟩, ![false, false, true, true, false]⟩,
    ⟨some 1, ⟨(![2, 4, 0, 1, 3] : Fin 5 → Fin 5), ![2, 3, 0, 4, 1],
      by decide, by decide⟩, ![false, true, false, false, false]⟩,
    ⟨some 1, ⟨(![1, 2, 0, 3, 4] : Fin 5 → Fin 5), ![2, 0, 1, 3, 4],
      by decide, by decide⟩, ![false, true, false, false, false]⟩,
    ⟨some 1, ⟨(![1, 3, 0, 2, 4] : Fin 5 → Fin 5), ![2, 0, 3, 1, 4],
      by decide, by decide⟩, ![false, true, false, false, false]⟩,
    ⟨some 2, ⟨(![0, 2, 3, 1, 4] : Fin 5 → Fin 5), ![0, 3, 1, 2, 4],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨some 2, ⟨(![0, 3, 2, 1, 4] : Fin 5 → Fin 5), ![0, 3, 2, 1, 4],
      by decide, by decide⟩, ![false, false, false, false, false]⟩,
    ⟨none, ⟨(![0, 2, 3, 4, 1] : Fin 5 → Fin 5), ![0, 4, 1, 2, 3],
      by decide, by decide⟩, ![false, false, false, false, false]⟩
  ]

private def witnessIndices : List ℕ :=
  [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 3, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 5, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 10, 11, 0, 12, 0, 13,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 16, 17, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 19, 20, 21, 22, 23, 24, 13,
    0, 0, 0, 0, 0, 0, 0, 25, 26, 0, 0, 0, 0, 0, 0, 0, 27, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 29, 30, 0, 0, 0, 0, 0, 0, 31, 32, 33, 0, 0, 0, 0, 0, 0, 34, 35, 36,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 38, 13, 0, 0, 0, 39, 40, 36, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, 0, 0, 42, 0, 0, 0, 0, 0, 43, 0, 0, 44, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45, 0, 0, 46, 0, 0, 0, 0, 47, 48, 0, 49, 0, 0, 0, 13,
    0, 0, 0, 0, 0, 50, 0, 0, 51, 0, 0, 0, 0, 0, 52, 0, 0, 53, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 54, 0, 0, 55, 0, 0, 56, 0, 0, 57, 0, 0, 58, 0, 0, 59, 0, 0, 60, 0, 0, 61,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 0, 0, 63, 0, 0, 13, 0, 64, 0, 0, 65, 0, 0, 61, 0,
    0, 0, 0, 0, 0, 66, 0, 67, 68, 0, 0, 0, 0, 0, 69, 0, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36,
    0, 0, 0, 0, 0, 71, 0, 72, 0, 0, 0, 0, 0, 0, 73, 0, 74, 0, 0, 0, 0, 0, 0, 36, 0, 61, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 75, 0, 75, 0, 0, 0, 36, 0, 75, 0, 61, 0, 13
  ]

private def digit : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

private def code (s : Fin 6 → Option Bool) : ℕ :=
  digit (s 0) + 3*digit (s 1) + 9*digit (s 2) + 27*digit (s 3) +
    81*digit (s 4) + 243*digit (s 5)

private def witnessFor (s : Fin 6 → Option Bool) : GraphWitness :=
  graphWitnesses.getD (witnessIndices.getD (code s) 0)
    ⟨none, Equiv.refl _, fun _ => false⟩

private theorem normalized_checked : ∀ s : Fin 6 → Option Bool,
    DegreeAtLeastThree (fullStarMatrix s) → NoDominatedStar (fullStarMatrix s) →
      (witnessFor s).Matches (fullStarMatrix s) := by
  decide +kernel

/-- Every normalized full-star graph satisfying the two elementary star tests
has a negative tetrahedron or one of five explicitly given signed patterns. -/
theorem normalized_graph_classification (s : Fin 6 → Option Bool)
    (hdeg : DegreeAtLeastThree (fullStarMatrix s)) (hstar : NoDominatedStar (fullStarMatrix s)) :
    ∃ w : GraphWitness, w.Matches (fullStarMatrix s) :=
  ⟨witnessFor s, normalized_checked s hdeg hstar⟩

end LinePackings.Census
