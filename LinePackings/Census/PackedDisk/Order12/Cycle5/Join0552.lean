module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2208
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2209
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2210
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2211
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0551

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a88320 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2208.g88320 ⟨trivial, a88319, trivial, trivial, trivial⟩

theorem a88321 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2208.g88321 ⟨trivial, a88320, trivial⟩

theorem a88322 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2208.g88322 ⟨trivial, a88321, trivial⟩

theorem a88323 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2208.g88323 ⟨trivial, trivial, trivial⟩

theorem a88324 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2208.g88324 ⟨a88323, trivial⟩

theorem a88325 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block2208.g88325 ⟨a88324, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88326 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2208.g88326 ⟨a88325, a88322, a88315, a88306, trivial, trivial, a88305, trivial⟩

theorem a88327 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2208.g88327 ⟨a88326, trivial, trivial, a88304, trivial⟩

theorem a88328 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2208.g88328 ⟨a88327, a88299, trivial⟩

theorem a88329 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2208.g88329 ⟨trivial, trivial, trivial, trivial⟩

theorem a88330 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2208.g88330 ⟨a88329, trivial⟩

theorem a88331 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2208.g88331 ⟨trivial, a88330, trivial, trivial, trivial, trivial⟩

theorem a88332 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2208.g88332 ⟨a88331, trivial, trivial, trivial⟩

theorem a88333 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2208.g88333 ⟨trivial, a88332, trivial⟩

theorem a88334 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2208.g88334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88335 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2208.g88335 ⟨a88334, trivial, trivial, trivial, trivial⟩

theorem a88336 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2208.g88336 ⟨a88335, a88333, trivial, trivial⟩

theorem a88337 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2208.g88337 ⟨trivial, a88336, trivial⟩

theorem a88338 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2208.g88338 ⟨trivial, trivial, trivial⟩

theorem a88339 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2208.g88339 ⟨trivial, a88338, trivial, trivial⟩

theorem a88340 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2208.g88340 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88341 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2208.g88341 ⟨a88340, a88339, trivial⟩

theorem a88342 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2208.g88342 ⟨trivial, a88341, trivial⟩

theorem a88343 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2208.g88343 ⟨trivial, trivial, trivial, trivial⟩

theorem a88344 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2208.g88344 ⟨trivial, trivial, trivial, trivial⟩

theorem a88345 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2208.g88345 ⟨trivial, a88344, trivial⟩

theorem a88346 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2208.g88346 ⟨trivial, a88345, trivial, trivial, trivial, a88343, trivial⟩

theorem a88347 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2208.g88347 ⟨a88346, a88342, a88337, trivial⟩

theorem a88348 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2208.g88348 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88349 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2208.g88349 ⟨trivial, a88348, trivial⟩

theorem a88350 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2208.g88350 ⟨trivial, a88349, trivial, trivial, trivial, trivial⟩

theorem a88351 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2208.g88351 ⟨a88350, trivial, trivial, trivial⟩

theorem a88352 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2208.g88352 ⟨trivial, a88351, trivial⟩

theorem a88353 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2208.g88353 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88354 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2208.g88354 ⟨trivial, a88353, trivial⟩

theorem a88355 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2208.g88355 ⟨trivial, a88354, trivial⟩

theorem a88356 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2208.g88356 ⟨trivial, a88355, trivial, trivial, trivial, trivial⟩

theorem a88357 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2208.g88357 ⟨a88356, a88352, trivial⟩

theorem a88358 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2208.g88358 ⟨trivial, a88357, trivial⟩

theorem a88359 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2208.g88359 ⟨trivial, trivial, trivial, trivial⟩

theorem a88360 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2209.g88360 ⟨trivial, trivial, trivial, trivial⟩

theorem a88361 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2209.g88361 ⟨trivial, a88360, trivial⟩

theorem a88362 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2209.g88362 ⟨trivial, a88361, trivial, a88359, trivial⟩

theorem a88363 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2209.g88363 ⟨trivial, trivial, trivial, trivial⟩

theorem a88364 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2209.g88364 ⟨trivial, a88363, trivial⟩

theorem a88365 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2209.g88365 ⟨trivial, a88364, trivial, trivial⟩

theorem a88366 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2209.g88366 ⟨trivial, trivial, trivial, a88365, trivial⟩

theorem a88367 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2209.g88367 ⟨trivial, trivial, trivial, trivial⟩

theorem a88368 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2209.g88368 ⟨trivial, a88367, trivial⟩

theorem a88369 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2209.g88369 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88370 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 110 Block2209.g88370 ⟨a88369, a88368, trivial, trivial, a88366, trivial, trivial, trivial, a88362, trivial⟩

theorem a88371 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2209.g88371 ⟨a88370, a88358, trivial, trivial, a88347, trivial⟩

theorem a88372 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2209.g88372 ⟨a88371, a88328, trivial⟩

theorem a88373 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2209.g88373 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88374 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2209.g88374 ⟨a88373, trivial, trivial⟩

theorem a88375 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2209.g88375 ⟨trivial, trivial, trivial⟩

theorem a88376 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2209.g88376 ⟨trivial, a88375, trivial, trivial, trivial, trivial⟩

theorem a88377 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2209.g88377 ⟨a88376, a88374, trivial⟩

theorem a88378 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2209.g88378 ⟨trivial, trivial, trivial⟩

theorem a88379 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2209.g88379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88380 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2209.g88380 ⟨a88379, trivial, trivial, trivial⟩

theorem a88381 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2209.g88381 ⟨trivial, a88380, trivial⟩

theorem a88382 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2209.g88382 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88383 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2209.g88383 ⟨trivial, a88382, trivial⟩

theorem a88384 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2209.g88384 ⟨trivial, a88383, trivial, trivial, trivial, trivial, trivial⟩

theorem a88385 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2209.g88385 ⟨a88384, a88381, trivial, trivial, trivial⟩

theorem a88386 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2209.g88386 ⟨a88385, a88378, trivial⟩

theorem a88387 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2209.g88387 ⟨trivial, trivial, trivial, trivial⟩

theorem a88388 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2209.g88388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88389 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2209.g88389 ⟨a88388, a88387, trivial⟩

theorem a88390 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2209.g88390 ⟨trivial, trivial, trivial, trivial⟩

theorem a88391 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2209.g88391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88392 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2209.g88392 ⟨a88391, trivial, trivial, trivial⟩

theorem a88393 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2209.g88393 ⟨trivial, a88392, trivial⟩

theorem a88394 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2209.g88394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88395 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2209.g88395 ⟨a88394, a88393, a88390, trivial⟩

theorem a88396 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2209.g88396 ⟨trivial, a88395, trivial⟩

theorem a88397 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2209.g88397 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88398 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2209.g88398 ⟨trivial, a88397, trivial⟩

theorem a88399 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2209.g88399 ⟨trivial, a88398, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88400 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2210.g88400 ⟨a88399, a88396, trivial, trivial, a88389, trivial⟩

theorem a88401 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2210.g88401 ⟨a88400, a88386, trivial⟩

theorem a88402 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2210.g88402 ⟨trivial, trivial, trivial⟩

theorem a88403 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2210.g88403 ⟨trivial, trivial, trivial, trivial⟩

theorem a88404 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2210.g88404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88405 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2210.g88405 ⟨a88404, a88403, trivial⟩

theorem a88406 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2210.g88406 ⟨trivial, a88405, trivial⟩

theorem a88407 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2210.g88407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88408 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2210.g88408 ⟨a88407, a88406, a88402, trivial⟩

theorem a88409 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2210.g88409 ⟨trivial, trivial, trivial, trivial⟩

theorem a88410 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2210.g88410 ⟨trivial, a88409, trivial⟩

theorem a88411 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2210.g88411 ⟨trivial, a88410, trivial, trivial⟩

theorem a88412 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2210.g88412 ⟨trivial, trivial, trivial, trivial⟩

theorem a88413 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2210.g88413 ⟨trivial, trivial, trivial, trivial⟩

theorem a88414 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2210.g88414 ⟨trivial, a88413, trivial⟩

theorem a88415 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2210.g88415 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88416 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2210.g88416 ⟨a88415, a88414, a88412, trivial⟩

theorem a88417 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2210.g88417 ⟨trivial, a88416, trivial⟩

theorem a88418 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2210.g88418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88419 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2210.g88419 ⟨a88418, a88417, a88411, trivial⟩

theorem a88420 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2210.g88420 ⟨trivial, a88419, trivial⟩

theorem a88421 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2210.g88421 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88422 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2210.g88422 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88423 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2210.g88423 ⟨trivial, a88422, trivial⟩

theorem a88424 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2210.g88424 ⟨trivial, a88423, trivial, trivial, trivial, trivial, a88421, trivial⟩

theorem a88425 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2210.g88425 ⟨a88424, a88420, trivial, trivial, a88408, trivial⟩

theorem a88426 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2210.g88426 ⟨a88425, a88401, trivial⟩

theorem a88427 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2210.g88427 ⟨trivial, trivial, trivial⟩

theorem a88428 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2210.g88428 ⟨trivial, a88427, trivial⟩

theorem a88429 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2210.g88429 ⟨a88428, a88426, trivial⟩

theorem a88430 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2210.g88430 ⟨trivial, trivial, trivial⟩

theorem a88431 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2210.g88431 ⟨trivial, trivial, trivial⟩

theorem a88432 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2210.g88432 ⟨trivial, a88431, trivial⟩

theorem a88433 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2210.g88433 ⟨trivial, a88432, a88430, trivial⟩

theorem a88434 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2210.g88434 ⟨a88433, a88429, a88377, trivial⟩

theorem a88435 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2210.g88435 ⟨trivial, trivial, trivial⟩

theorem a88436 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2210.g88436 ⟨a88435, trivial⟩

theorem a88437 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2210.g88437 ⟨trivial, a88436, trivial, trivial⟩

theorem a88438 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2210.g88438 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88439 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2210.g88439 ⟨a88438, a88437, trivial⟩

theorem a88440 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2211.g88440 ⟨trivial, trivial, trivial⟩

theorem a88441 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2211.g88441 ⟨a88440, trivial⟩

theorem a88442 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2211.g88442 ⟨trivial, a88441, trivial, trivial⟩

theorem a88443 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2211.g88443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88444 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2211.g88444 ⟨trivial, trivial, a88443, trivial⟩

theorem a88445 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2211.g88445 ⟨a88444, trivial⟩

theorem a88446 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2211.g88446 ⟨trivial, a88445, trivial, trivial, trivial, trivial⟩

theorem a88447 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2211.g88447 ⟨a88446, a88442, trivial, trivial⟩

theorem a88448 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2211.g88448 ⟨a88447, a88439, trivial⟩

theorem a88449 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2211.g88449 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88450 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2211.g88450 ⟨a88449, trivial⟩

theorem a88451 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2211.g88451 ⟨trivial, a88450, trivial, trivial⟩

theorem a88452 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2211.g88452 ⟨trivial, a88451, trivial⟩

theorem a88453 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2211.g88453 ⟨trivial, trivial, trivial, trivial⟩

theorem a88454 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2211.g88454 ⟨trivial, a88453, trivial⟩

theorem a88455 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2211.g88455 ⟨trivial, a88454, trivial, trivial, trivial⟩

theorem a88456 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2211.g88456 ⟨trivial, a88455, trivial⟩

theorem a88457 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2211.g88457 ⟨trivial, a88456, trivial, trivial, trivial, trivial, trivial⟩

theorem a88458 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2211.g88458 ⟨a88457, a88452, trivial, trivial⟩

theorem a88459 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2211.g88459 ⟨a88458, a88448, trivial⟩

theorem a88460 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2211.g88460 ⟨trivial, trivial, trivial, trivial⟩

theorem a88461 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2211.g88461 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88462 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2211.g88462 ⟨a88461, a88460, trivial⟩

theorem a88463 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2211.g88463 ⟨trivial, trivial, trivial, trivial⟩

theorem a88464 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2211.g88464 ⟨trivial, trivial, trivial, trivial⟩

theorem a88465 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2211.g88465 ⟨trivial, a88464, trivial⟩

theorem a88466 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2211.g88466 ⟨trivial, a88465, trivial, trivial⟩

theorem a88467 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2211.g88467 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88468 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2211.g88468 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88469 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2211.g88469 ⟨trivial, a88468, trivial⟩

theorem a88470 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2211.g88470 ⟨trivial, a88469, a88467, trivial⟩

theorem a88471 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2211.g88471 ⟨trivial, a88470, trivial⟩

theorem a88472 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2211.g88472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88473 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2211.g88473 ⟨a88472, a88471, a88466, trivial, trivial, trivial, a88463, trivial⟩

theorem a88474 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2211.g88474 ⟨a88473, trivial, trivial, a88462, trivial⟩

theorem a88475 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2211.g88475 ⟨a88474, a88459, trivial⟩

theorem a88476 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2211.g88476 ⟨trivial, trivial, trivial, trivial⟩

theorem a88477 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2211.g88477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88478 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2211.g88478 ⟨a88477, a88476, trivial⟩

theorem a88479 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2211.g88479 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
