module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0808
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0809
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0810
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0811
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0201

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a32320 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0808.g32320 ⟨a32319, a32317, trivial, trivial, a32315, trivial⟩

theorem a32321 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0808.g32321 ⟨a32320, a32313, a32310, trivial, trivial⟩

theorem a32322 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0808.g32322 ⟨a32321, a32307, a32305, trivial⟩

theorem a32323 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0808.g32323 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32324 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0808.g32324 ⟨a32323, trivial, trivial⟩

theorem a32325 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0808.g32325 ⟨trivial, trivial, trivial, trivial⟩

theorem a32326 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0808.g32326 ⟨a32325, a32324, trivial⟩

theorem a32327 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0808.g32327 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32328 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0808.g32328 ⟨a32327, trivial, trivial⟩

theorem a32329 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0808.g32329 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32330 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0808.g32330 ⟨trivial, a32329, trivial⟩

theorem a32331 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0808.g32331 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32332 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0808.g32332 ⟨trivial, trivial, a32331, trivial⟩

theorem a32333 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0808.g32333 ⟨trivial, a32332, trivial⟩

theorem a32334 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0808.g32334 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32335 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0808.g32335 ⟨trivial, a32334, trivial⟩

theorem a32336 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0808.g32336 ⟨trivial, a32335, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32337 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0808.g32337 ⟨a32336, a32333, trivial, trivial, trivial, a32330, trivial⟩

theorem a32338 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0808.g32338 ⟨a32337, a32328, a32326, trivial⟩

theorem a32339 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0808.g32339 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32340 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0808.g32340 ⟨a32339, trivial, trivial, trivial, trivial⟩

theorem a32341 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0808.g32341 ⟨trivial, a32340, trivial⟩

theorem a32342 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0808.g32342 ⟨trivial, a32341, trivial⟩

theorem a32343 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0808.g32343 ⟨trivial, trivial, trivial⟩

theorem a32344 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0808.g32344 ⟨trivial, trivial, trivial, trivial⟩

theorem a32345 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0808.g32345 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32346 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0808.g32346 ⟨trivial, a32345, trivial⟩

theorem a32347 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0808.g32347 ⟨trivial, a32346, trivial⟩

theorem a32348 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0808.g32348 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32349 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0808.g32349 ⟨a32348, a32347, a32344, a32343, trivial⟩

theorem a32350 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0808.g32350 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32351 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0808.g32351 ⟨trivial, a32350, trivial⟩

theorem a32352 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0808.g32352 ⟨trivial, a32351, trivial⟩

theorem a32353 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0808.g32353 ⟨trivial, trivial, trivial⟩

theorem a32354 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0808.g32354 ⟨trivial, a32353, trivial⟩

theorem a32355 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0808.g32355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32356 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0808.g32356 ⟨a32355, a32354, trivial, trivial, trivial, trivial⟩

theorem a32357 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0808.g32357 ⟨trivial, a32356, trivial⟩

theorem a32358 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0808.g32358 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32359 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0808.g32359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32360 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0809.g32360 ⟨trivial, a32359, trivial⟩

theorem a32361 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0809.g32361 ⟨trivial, a32360, trivial, trivial, trivial, a32358, trivial⟩

theorem a32362 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0809.g32362 ⟨a32361, a32357, a32352, trivial, trivial, a32349, trivial⟩

theorem a32363 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0809.g32363 ⟨a32362, a32342, trivial, a32338, trivial⟩

theorem a32364 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0809.g32364 ⟨a32363, a32322, trivial⟩

theorem a32365 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0809.g32365 ⟨trivial, trivial, trivial, trivial⟩

theorem a32366 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0809.g32366 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32367 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0809.g32367 ⟨a32366, a32365, trivial⟩

theorem a32368 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0809.g32368 ⟨trivial, a32367, trivial⟩

theorem a32369 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0809.g32369 ⟨a32368, a32364, trivial⟩

theorem a32370 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0809.g32370 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32371 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0809.g32371 ⟨a32370, trivial, trivial⟩

theorem a32372 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0809.g32372 ⟨trivial, trivial, trivial, trivial⟩

theorem a32373 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0809.g32373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32374 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0809.g32374 ⟨a32373, trivial, trivial, trivial, trivial⟩

theorem a32375 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0809.g32375 ⟨a32374, a32372, trivial⟩

theorem a32376 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0809.g32376 ⟨trivial, a32375, trivial⟩

theorem a32377 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0809.g32377 ⟨trivial, trivial, trivial, trivial⟩

theorem a32378 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0809.g32378 ⟨a32377, a32376, a32371, trivial⟩

theorem a32379 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0809.g32379 ⟨a32378, a32369, trivial⟩

theorem a32380 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0809.g32380 ⟨trivial, trivial, trivial⟩

theorem a32381 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0809.g32381 ⟨trivial, a32380, trivial⟩

theorem a32382 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0809.g32382 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32383 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0809.g32383 ⟨a32382, a32381, trivial, trivial⟩

theorem a32384 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0809.g32384 ⟨trivial, trivial, trivial, trivial⟩

theorem a32385 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0809.g32385 ⟨a32384, trivial, a32383, trivial⟩

theorem a32386 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0809.g32386 ⟨trivial, trivial, trivial⟩

theorem a32387 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0809.g32387 ⟨trivial, a32386, trivial⟩

theorem a32388 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0809.g32388 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32389 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0809.g32389 ⟨a32388, a32387, trivial, trivial⟩

theorem a32390 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0809.g32390 ⟨trivial, a32389, trivial⟩

theorem a32391 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0809.g32391 ⟨trivial, trivial, trivial, trivial⟩

theorem a32392 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0809.g32392 ⟨trivial, trivial, a32391, trivial, trivial⟩

theorem a32393 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0809.g32393 ⟨a32392, a32390, a32385, trivial⟩

theorem a32394 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0809.g32394 ⟨trivial, trivial, trivial, trivial⟩

theorem a32395 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0809.g32395 ⟨trivial, a32394, trivial⟩

theorem a32396 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0809.g32396 ⟨trivial, trivial, trivial, trivial⟩

theorem a32397 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0809.g32397 ⟨a32396, a32395, trivial⟩

theorem a32398 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0809.g32398 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32399 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0809.g32399 ⟨trivial, a32398, trivial⟩

theorem a32400 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0810.g32400 ⟨trivial, a32399, trivial⟩

theorem a32401 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0810.g32401 ⟨trivial, trivial, trivial, trivial⟩

theorem a32402 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0810.g32402 ⟨trivial, a32401, trivial⟩

theorem a32403 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0810.g32403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32404 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0810.g32404 ⟨a32403, a32402, trivial, trivial, a32400, trivial⟩

theorem a32405 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0810.g32405 ⟨a32404, a32397, trivial⟩

theorem a32406 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0810.g32406 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32407 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0810.g32407 ⟨a32406, trivial, trivial, trivial⟩

theorem a32408 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0810.g32408 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32409 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0810.g32409 ⟨a32408, trivial, a32407, trivial⟩

theorem a32410 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0810.g32410 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32411 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0810.g32411 ⟨a32410, trivial, trivial, trivial⟩

theorem a32412 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0810.g32412 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32413 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0810.g32413 ⟨trivial, a32412, trivial⟩

theorem a32414 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0810.g32414 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32415 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0810.g32415 ⟨trivial, trivial, trivial, trivial, trivial, a32414, trivial⟩

theorem a32416 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0810.g32416 ⟨a32415, a32413, trivial, trivial, trivial, trivial⟩

theorem a32417 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0810.g32417 ⟨a32416, a32411, a32409, trivial⟩

theorem a32418 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0810.g32418 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32419 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0810.g32419 ⟨a32418, trivial, trivial, trivial⟩

theorem a32420 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0810.g32420 ⟨trivial, trivial, trivial, trivial⟩

theorem a32421 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0810.g32421 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32422 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0810.g32422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32423 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0810.g32423 ⟨a32422, trivial, a32421, trivial⟩

theorem a32424 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0810.g32424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32425 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0810.g32425 ⟨trivial, a32424, trivial⟩

theorem a32426 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0810.g32426 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32427 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0810.g32427 ⟨trivial, trivial, trivial, trivial, trivial, a32426, trivial⟩

theorem a32428 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0810.g32428 ⟨a32427, a32425, trivial, trivial, trivial, a32423, trivial⟩

theorem a32429 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0810.g32429 ⟨a32428, a32420, a32419, trivial⟩

theorem a32430 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0810.g32430 ⟨trivial, a32429, trivial⟩

theorem a32431 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0810.g32431 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32432 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0810.g32432 ⟨trivial, trivial, a32431, trivial⟩

theorem a32433 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0810.g32433 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32434 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0810.g32434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32435 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0810.g32435 ⟨trivial, trivial, a32434, trivial⟩

theorem a32436 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0810.g32436 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32437 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0810.g32437 ⟨trivial, a32436, trivial⟩

theorem a32438 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0810.g32438 ⟨trivial, a32437, trivial, trivial, trivial, trivial, a32435, trivial⟩

theorem a32439 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0810.g32439 ⟨a32438, a32433, a32432, trivial⟩

theorem a32440 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0811.g32440 ⟨trivial, trivial, trivial, trivial⟩

theorem a32441 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0811.g32441 ⟨trivial, trivial, trivial, trivial⟩

theorem a32442 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0811.g32442 ⟨trivial, trivial, trivial, trivial⟩

theorem a32443 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0811.g32443 ⟨trivial, a32442, trivial⟩

theorem a32444 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0811.g32444 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32445 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0811.g32445 ⟨a32444, a32443, trivial, a32441, trivial⟩

theorem a32446 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0811.g32446 ⟨trivial, a32445, trivial⟩

theorem a32447 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0811.g32447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32448 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0811.g32448 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32449 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0811.g32449 ⟨trivial, a32448, trivial⟩

theorem a32450 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0811.g32450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32451 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0811.g32451 ⟨a32450, a32449, trivial, trivial, trivial, trivial, a32447, trivial⟩

theorem a32452 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 10 Block0811.g32452 ⟨a32451, a32446, trivial, a32440, trivial, a32439, trivial⟩

theorem a32453 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0811.g32453 ⟨a32452, a32430, a32417, trivial⟩

theorem a32454 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0811.g32454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32455 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0811.g32455 ⟨a32454, trivial, trivial, trivial⟩

theorem a32456 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0811.g32456 ⟨trivial, a32455, trivial⟩

theorem a32457 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0811.g32457 ⟨a32456, a32453, trivial⟩

theorem a32458 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0811.g32458 ⟨trivial, trivial, trivial, trivial⟩

theorem a32459 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0811.g32459 ⟨trivial, trivial, trivial, trivial⟩

theorem a32460 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0811.g32460 ⟨trivial, a32459, trivial⟩

theorem a32461 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0811.g32461 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32462 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0811.g32462 ⟨a32461, a32460, trivial, trivial⟩

theorem a32463 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0811.g32463 ⟨trivial, a32462, trivial⟩

theorem a32464 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0811.g32464 ⟨trivial, a32463, a32458, trivial⟩

theorem a32465 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0811.g32465 ⟨a32464, a32457, a32405, trivial⟩

theorem a32466 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0811.g32466 ⟨trivial, trivial, trivial⟩

theorem a32467 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0811.g32467 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32468 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0811.g32468 ⟨trivial, trivial, trivial, trivial, a32467, trivial⟩

theorem a32469 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0811.g32469 ⟨a32468, a32466, trivial, trivial, trivial⟩

theorem a32470 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0811.g32470 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32471 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0811.g32471 ⟨trivial, a32470, trivial⟩

theorem a32472 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0811.g32472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32473 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0811.g32473 ⟨a32472, a32471, trivial, trivial, trivial, trivial⟩

theorem a32474 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0811.g32474 ⟨a32473, trivial, a32469, trivial⟩

theorem a32475 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0811.g32475 ⟨trivial, trivial, trivial, trivial⟩

theorem a32476 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0811.g32476 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32477 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0811.g32477 ⟨trivial, a32476, trivial⟩

theorem a32478 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0811.g32478 ⟨trivial, a32477, trivial⟩

theorem a32479 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0811.g32479 ⟨trivial, trivial, trivial, a32478, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
