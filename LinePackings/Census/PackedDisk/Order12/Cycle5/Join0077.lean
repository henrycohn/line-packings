module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0308
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0309
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0310
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0311
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0076

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a12320 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0308.g12320 ⟨a12319, a12241, a12201, trivial⟩

theorem a12321 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0308.g12321 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12322 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0308.g12322 ⟨trivial, trivial, trivial, trivial, a12321, trivial⟩

theorem a12323 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0308.g12323 ⟨trivial, trivial, a12322, trivial⟩

theorem a12324 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0308.g12324 ⟨a12323, trivial⟩

theorem a12325 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0308.g12325 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12326 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0308.g12326 ⟨trivial, trivial, a12325, trivial⟩

theorem a12327 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0308.g12327 ⟨a12326, trivial⟩

theorem a12328 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0308.g12328 ⟨a12327, a12324, trivial, trivial, trivial⟩

theorem a12329 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0308.g12329 ⟨a12328, trivial, trivial⟩

theorem a12330 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0308.g12330 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12331 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0308.g12331 ⟨a12330, trivial⟩

theorem a12332 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0308.g12332 ⟨trivial, a12331, trivial, trivial, trivial, trivial⟩

theorem a12333 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0308.g12333 ⟨a12332, trivial, trivial, trivial⟩

theorem a12334 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0308.g12334 ⟨a12333, a12329, trivial⟩

theorem a12335 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0308.g12335 ⟨trivial, a12334, trivial⟩

theorem a12336 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0308.g12336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12337 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0308.g12337 ⟨a12336, trivial, trivial, trivial⟩

theorem a12338 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0308.g12338 ⟨trivial, a12337, trivial⟩

theorem a12339 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0308.g12339 ⟨trivial, a12338, trivial⟩

theorem a12340 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0308.g12340 ⟨trivial, trivial, trivial, trivial⟩

theorem a12341 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0308.g12341 ⟨trivial, a12340, trivial⟩

theorem a12342 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0308.g12342 ⟨trivial, a12341, trivial⟩

theorem a12343 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0308.g12343 ⟨trivial, a12342, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12344 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0308.g12344 ⟨a12343, trivial, trivial, a12339, trivial⟩

theorem a12345 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0308.g12345 ⟨a12344, a12335, trivial⟩

theorem a12346 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0308.g12346 ⟨trivial, trivial, trivial, trivial⟩

theorem a12347 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0308.g12347 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12348 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0308.g12348 ⟨a12347, trivial, trivial, trivial, a12346, trivial⟩

theorem a12349 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0308.g12349 ⟨a12348, a12345, trivial⟩

theorem a12350 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0308.g12350 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12351 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0308.g12351 ⟨trivial, a12350, trivial⟩

theorem a12352 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0308.g12352 ⟨a12351, trivial⟩

theorem a12353 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0308.g12353 ⟨trivial, a12352, trivial, trivial, trivial⟩

theorem a12354 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0308.g12354 ⟨a12353, trivial, trivial⟩

theorem a12355 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0308.g12355 ⟨trivial, a12354, trivial⟩

theorem a12356 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0308.g12356 ⟨trivial, trivial, trivial, trivial⟩

theorem a12357 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0308.g12357 ⟨trivial, a12356, trivial⟩

theorem a12358 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0308.g12358 ⟨trivial, a12357, trivial, trivial, trivial, trivial, trivial⟩

theorem a12359 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0308.g12359 ⟨a12358, trivial, trivial, trivial⟩

theorem a12360 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0309.g12360 ⟨a12359, a12355, trivial⟩

theorem a12361 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0309.g12361 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12362 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0309.g12362 ⟨a12361, trivial, trivial, trivial⟩

theorem a12363 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0309.g12363 ⟨trivial, a12362, trivial⟩

theorem a12364 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0309.g12364 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12365 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0309.g12365 ⟨a12364, a12363, trivial⟩

theorem a12366 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0309.g12366 ⟨trivial, trivial, trivial⟩

theorem a12367 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0309.g12367 ⟨trivial, a12366, trivial⟩

theorem a12368 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0309.g12368 ⟨trivial, a12367, trivial⟩

theorem a12369 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0309.g12369 ⟨trivial, trivial, trivial, trivial⟩

theorem a12370 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0309.g12370 ⟨trivial, a12369, trivial⟩

theorem a12371 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0309.g12371 ⟨trivial, a12370, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12372 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0309.g12372 ⟨a12371, a12368, trivial, trivial, a12365, trivial⟩

theorem a12373 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0309.g12373 ⟨a12372, a12360, trivial⟩

theorem a12374 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0309.g12374 ⟨trivial, trivial, trivial⟩

theorem a12375 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0309.g12375 ⟨trivial, a12374, trivial⟩

theorem a12376 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0309.g12376 ⟨trivial, a12375, trivial, trivial⟩

theorem a12377 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0309.g12377 ⟨trivial, trivial, trivial⟩

theorem a12378 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0309.g12378 ⟨trivial, a12377, trivial⟩

theorem a12379 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0309.g12379 ⟨trivial, a12378, trivial, trivial⟩

theorem a12380 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0309.g12380 ⟨trivial, a12379, trivial⟩

theorem a12381 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0309.g12381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12382 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0309.g12382 ⟨a12381, a12380, trivial, trivial, a12376, trivial⟩

theorem a12383 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0309.g12383 ⟨a12382, a12373, trivial⟩

theorem a12384 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0309.g12384 ⟨trivial, a12383, trivial⟩

theorem a12385 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0309.g12385 ⟨trivial, trivial, trivial, trivial⟩

theorem a12386 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0309.g12386 ⟨a12385, trivial⟩

theorem a12387 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0309.g12387 ⟨trivial, a12386, trivial, trivial, trivial, trivial⟩

theorem a12388 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0309.g12388 ⟨a12387, trivial, trivial⟩

theorem a12389 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0309.g12389 ⟨trivial, a12388, trivial⟩

theorem a12390 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0309.g12390 ⟨trivial, a12389, trivial⟩

theorem a12391 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0309.g12391 ⟨trivial, a12390, trivial⟩

theorem a12392 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0309.g12392 ⟨trivial, trivial, a12391, trivial⟩

theorem a12393 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0309.g12393 ⟨trivial, trivial, trivial, trivial⟩

theorem a12394 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0309.g12394 ⟨trivial, a12393, trivial⟩

theorem a12395 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0309.g12395 ⟨a12394, trivial⟩

theorem a12396 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0309.g12396 ⟨trivial, trivial, trivial, trivial⟩

theorem a12397 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0309.g12397 ⟨a12396, trivial⟩

theorem a12398 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0309.g12398 ⟨a12397, trivial⟩

theorem a12399 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0309.g12399 ⟨trivial, a12398, a12395, trivial⟩

theorem a12400 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0310.g12400 ⟨trivial, trivial, a12399, trivial⟩

theorem a12401 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0310.g12401 ⟨trivial, trivial, trivial, trivial⟩

theorem a12402 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0310.g12402 ⟨trivial, trivial, trivial⟩

theorem a12403 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0310.g12403 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12404 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0310.g12404 ⟨a12403, a12402, trivial⟩

theorem a12405 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0310.g12405 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12406 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0310.g12406 ⟨trivial, a12405, trivial⟩

theorem a12407 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0310.g12407 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12408 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0310.g12408 ⟨a12407, a12406, trivial⟩

theorem a12409 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0310.g12409 ⟨trivial, a12408, trivial⟩

theorem a12410 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0310.g12410 ⟨trivial, trivial, trivial⟩

theorem a12411 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0310.g12411 ⟨trivial, trivial, trivial, trivial⟩

theorem a12412 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0310.g12412 ⟨trivial, a12411, trivial⟩

theorem a12413 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0310.g12413 ⟨trivial, a12412, trivial, trivial, trivial, a12410, trivial⟩

theorem a12414 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0310.g12414 ⟨a12413, a12409, a12404, trivial⟩

theorem a12415 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0310.g12415 ⟨trivial, trivial, trivial⟩

theorem a12416 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0310.g12416 ⟨trivial, a12415, trivial⟩

theorem a12417 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0310.g12417 ⟨trivial, a12416, trivial, trivial⟩

theorem a12418 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0310.g12418 ⟨trivial, a12417, trivial⟩

theorem a12419 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0310.g12419 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12420 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0310.g12420 ⟨trivial, trivial, trivial, trivial, trivial, a12419, trivial⟩

theorem a12421 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0310.g12421 ⟨a12420, a12418, a12414, trivial⟩

theorem a12422 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0310.g12422 ⟨trivial, a12421, trivial⟩

theorem a12423 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0310.g12423 ⟨trivial, trivial, trivial, trivial⟩

theorem a12424 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0310.g12424 ⟨trivial, trivial, trivial, a12423, trivial⟩

theorem a12425 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0310.g12425 ⟨trivial, trivial, trivial⟩

theorem a12426 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0310.g12426 ⟨trivial, a12425, trivial⟩

theorem a12427 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0310.g12427 ⟨trivial, a12426, trivial, trivial, trivial⟩

theorem a12428 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0310.g12428 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12429 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0310.g12429 ⟨trivial, a12428, trivial⟩

theorem a12430 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0310.g12430 ⟨trivial, a12429, trivial, a12427, trivial⟩

theorem a12431 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0310.g12431 ⟨trivial, a12430, trivial⟩

theorem a12432 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0310.g12432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12433 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0310.g12433 ⟨a12432, a12431, trivial, trivial, trivial, trivial, trivial, a12424, trivial⟩

theorem a12434 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0310.g12434 ⟨a12433, a12422, a12401, a12400, trivial, trivial, a12392, trivial⟩

theorem a12435 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0310.g12435 ⟨a12434, a12384, trivial, trivial, a12349, trivial⟩

theorem a12436 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0310.g12436 ⟨a12435, trivial, trivial⟩

theorem a12437 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0310.g12437 ⟨trivial, trivial, trivial⟩

theorem a12438 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0310.g12438 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12439 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0310.g12439 ⟨a12438, a12437, trivial⟩

theorem a12440 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0311.g12440 ⟨trivial, trivial, a12439, trivial⟩

theorem a12441 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0311.g12441 ⟨trivial, trivial, trivial⟩

theorem a12442 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0311.g12442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12443 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0311.g12443 ⟨a12442, trivial, trivial, trivial⟩

theorem a12444 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0311.g12444 ⟨a12443, a12441, trivial⟩

theorem a12445 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0311.g12445 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12446 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0311.g12446 ⟨a12445, a12444, trivial⟩

theorem a12447 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0311.g12447 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12448 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0311.g12448 ⟨a12447, a12446, trivial⟩

theorem a12449 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0311.g12449 ⟨trivial, a12448, trivial⟩

theorem a12450 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0311.g12450 ⟨trivial, trivial, trivial, trivial⟩

theorem a12451 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0311.g12451 ⟨trivial, trivial, trivial, a12450, trivial⟩

theorem a12452 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0311.g12452 ⟨trivial, trivial, trivial, trivial⟩

theorem a12453 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0311.g12453 ⟨trivial, a12452, trivial⟩

theorem a12454 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0311.g12454 ⟨a12453, trivial⟩

theorem a12455 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0311.g12455 ⟨trivial, a12454, trivial⟩

theorem a12456 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0311.g12456 ⟨trivial, a12455, trivial⟩

theorem a12457 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0311.g12457 ⟨trivial, a12456, trivial⟩

theorem a12458 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0311.g12458 ⟨trivial, trivial, trivial⟩

theorem a12459 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0311.g12459 ⟨trivial, a12458, trivial⟩

theorem a12460 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0311.g12460 ⟨trivial, a12459, trivial⟩

theorem a12461 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0311.g12461 ⟨trivial, a12460, trivial⟩

theorem a12462 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0311.g12462 ⟨trivial, trivial, trivial, trivial⟩

theorem a12463 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0311.g12463 ⟨trivial, trivial, a12462, trivial⟩

theorem a12464 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0311.g12464 ⟨trivial, a12463, trivial⟩

theorem a12465 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0311.g12465 ⟨trivial, trivial, trivial, trivial⟩

theorem a12466 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0311.g12466 ⟨trivial, trivial, a12465, trivial⟩

theorem a12467 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0311.g12467 ⟨trivial, a12466, trivial⟩

theorem a12468 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0311.g12468 ⟨trivial, a12467, trivial⟩

theorem a12469 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 447 Block0311.g12469 ⟨trivial, trivial, a12468, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12470 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0311.g12470 ⟨a12469, a12464, a12461, a12457, trivial, trivial, trivial, a12451, trivial⟩

theorem a12471 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0311.g12471 ⟨a12470, a12449, trivial, trivial, a12440, trivial⟩

theorem a12472 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0311.g12472 ⟨a12471, trivial, trivial⟩

theorem a12473 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0311.g12473 ⟨trivial, trivial, trivial⟩

theorem a12474 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0311.g12474 ⟨a12473, a12472, trivial⟩

theorem a12475 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0311.g12475 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12476 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0311.g12476 ⟨trivial, trivial, a12475, trivial⟩

theorem a12477 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0311.g12477 ⟨a12476, trivial⟩

theorem a12478 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0311.g12478 ⟨a12477, trivial, trivial, trivial⟩

theorem a12479 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0311.g12479 ⟨a12478, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
