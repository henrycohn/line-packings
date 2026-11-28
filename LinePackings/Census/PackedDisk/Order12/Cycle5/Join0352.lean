module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1408
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1409
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1410
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1411
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0351

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a56320 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1408.g56320 ⟨trivial, a56319, trivial⟩

theorem a56321 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1408.g56321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56322 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1408.g56322 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56323 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1408.g56323 ⟨trivial, a56322, trivial⟩

theorem a56324 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1408.g56324 ⟨trivial, a56323, trivial, a56321, trivial⟩

theorem a56325 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1408.g56325 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56326 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1408.g56326 ⟨trivial, a56325, trivial⟩

theorem a56327 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1408.g56327 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56328 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1408.g56328 ⟨a56327, a56326, trivial, trivial, trivial, trivial, a56324, trivial⟩

theorem a56329 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1408.g56329 ⟨a56328, a56320, trivial, trivial, trivial, a56314, trivial⟩

theorem a56330 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1408.g56330 ⟨a56329, trivial, a56300, trivial⟩

theorem a56331 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1408.g56331 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56332 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1408.g56332 ⟨a56331, trivial, trivial, trivial⟩

theorem a56333 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1408.g56333 ⟨trivial, trivial, trivial⟩

theorem a56334 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1408.g56334 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56335 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1408.g56335 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56336 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1408.g56336 ⟨a56335, trivial, trivial, trivial, a56334, trivial⟩

theorem a56337 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1408.g56337 ⟨a56336, a56333, a56332, trivial⟩

theorem a56338 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1408.g56338 ⟨trivial, a56337, trivial⟩

theorem a56339 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1408.g56339 ⟨trivial, trivial, trivial, trivial⟩

theorem a56340 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1408.g56340 ⟨a56339, a56338, trivial⟩

theorem a56341 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1408.g56341 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56342 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1408.g56342 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56343 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1408.g56343 ⟨trivial, trivial, trivial, trivial, a56342, trivial⟩

theorem a56344 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1408.g56344 ⟨a56343, trivial, a56341, trivial⟩

theorem a56345 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1408.g56345 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56346 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1408.g56346 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56347 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1408.g56347 ⟨trivial, a56346, trivial⟩

theorem a56348 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1408.g56348 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56349 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1408.g56349 ⟨a56348, a56347, trivial, a56345, trivial⟩

theorem a56350 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1408.g56350 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56351 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1408.g56351 ⟨trivial, a56350, trivial⟩

theorem a56352 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1408.g56352 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56353 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1408.g56353 ⟨trivial, trivial, trivial, trivial, trivial, a56352, trivial⟩

theorem a56354 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1408.g56354 ⟨a56353, a56351, trivial, trivial, a56349, trivial⟩

theorem a56355 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1408.g56355 ⟨a56354, a56344, trivial⟩

theorem a56356 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1408.g56356 ⟨trivial, trivial, trivial⟩

theorem a56357 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1408.g56357 ⟨trivial, a56356, trivial⟩

theorem a56358 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1408.g56358 ⟨a56357, a56355, trivial⟩

theorem a56359 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1408.g56359 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56360 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1409.g56360 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56361 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1409.g56361 ⟨a56360, trivial, trivial, trivial, a56359, trivial⟩

theorem a56362 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1409.g56362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56363 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1409.g56363 ⟨trivial, a56362, trivial⟩

theorem a56364 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1409.g56364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56365 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1409.g56365 ⟨trivial, trivial, trivial, trivial, trivial, a56364, trivial⟩

theorem a56366 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1409.g56366 ⟨a56365, a56363, a56361, trivial⟩

theorem a56367 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1409.g56367 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56368 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1409.g56368 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56369 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1409.g56369 ⟨trivial, a56368, trivial⟩

theorem a56370 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1409.g56370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56371 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1409.g56371 ⟨a56370, a56369, a56367, trivial⟩

theorem a56372 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1409.g56372 ⟨trivial, a56371, trivial⟩

theorem a56373 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1409.g56373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56374 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1409.g56374 ⟨trivial, trivial, trivial⟩

theorem a56375 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1409.g56375 ⟨trivial, a56374, trivial, a56373, trivial⟩

theorem a56376 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1409.g56376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56377 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1409.g56377 ⟨trivial, a56376, trivial⟩

theorem a56378 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1409.g56378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56379 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1409.g56379 ⟨a56378, a56377, trivial, trivial, trivial, trivial, a56375, trivial⟩

theorem a56380 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1409.g56380 ⟨a56379, a56372, trivial, a56366, trivial⟩

theorem a56381 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1409.g56381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56382 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1409.g56382 ⟨a56381, trivial, trivial, trivial, trivial⟩

theorem a56383 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1409.g56383 ⟨trivial, a56382, trivial⟩

theorem a56384 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1409.g56384 ⟨trivial, a56383, trivial⟩

theorem a56385 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1409.g56385 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56386 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1409.g56386 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56387 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1409.g56387 ⟨trivial, a56386, trivial⟩

theorem a56388 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1409.g56388 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56389 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1409.g56389 ⟨trivial, trivial, trivial, trivial, trivial, a56388, trivial⟩

theorem a56390 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1409.g56390 ⟨a56389, a56387, a56385, trivial⟩

theorem a56391 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1409.g56391 ⟨trivial, a56390, trivial⟩

theorem a56392 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1409.g56392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56393 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1409.g56393 ⟨trivial, trivial, trivial, a56392, trivial⟩

theorem a56394 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1409.g56394 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56395 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1409.g56395 ⟨trivial, a56394, trivial⟩

theorem a56396 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1409.g56396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56397 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1409.g56397 ⟨a56396, a56395, trivial, trivial, a56393, trivial⟩

theorem a56398 : GoodAt (mkPar 12 5) tab12 [3, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1409.g56398 ⟨trivial, trivial, trivial⟩

theorem a56399 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1409.g56399 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56400 : GoodAt (mkPar 12 5) tab12 [4, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1410.g56400 ⟨trivial, a56399, trivial⟩

theorem a56401 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1410.g56401 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56402 : GoodAt (mkPar 12 5) tab12 [5, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1410.g56402 ⟨trivial, trivial, trivial, trivial, a56401, trivial⟩

theorem a56403 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1410.g56403 ⟨a56402, a56400, a56398, trivial, trivial, a56397, trivial⟩

theorem a56404 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1410.g56404 ⟨a56403, a56391, a56384, trivial, trivial, a56380, trivial⟩

theorem a56405 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1410.g56405 ⟨a56404, a56358, a56340, trivial, trivial, a56330, trivial⟩

theorem a56406 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1410.g56406 ⟨a56405, a56283, trivial, trivial⟩

theorem a56407 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1410.g56407 ⟨trivial, trivial, trivial⟩

theorem a56408 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1410.g56408 ⟨trivial, a56407, trivial⟩

theorem a56409 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1410.g56409 ⟨trivial, a56408, trivial⟩

theorem a56410 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1410.g56410 ⟨trivial, trivial, trivial⟩

theorem a56411 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1410.g56411 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56412 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1410.g56412 ⟨a56411, trivial, a56410, trivial⟩

theorem a56413 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1410.g56413 ⟨trivial, trivial, trivial⟩

theorem a56414 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1410.g56414 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56415 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1410.g56415 ⟨trivial, trivial, trivial, trivial, trivial, a56414, trivial⟩

theorem a56416 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 22 Block1410.g56416 ⟨a56415, trivial, a56413, trivial, trivial, a56412, trivial⟩

theorem a56417 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1410.g56417 ⟨a56416, a56409, trivial, trivial⟩

theorem a56418 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1410.g56418 ⟨trivial, a56417, trivial⟩

theorem a56419 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1410.g56419 ⟨a56418, a56406, trivial⟩

theorem a56420 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1410.g56420 ⟨trivial, trivial, trivial⟩

theorem a56421 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1410.g56421 ⟨trivial, trivial, trivial⟩

theorem a56422 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1410.g56422 ⟨trivial, a56421, trivial⟩

theorem a56423 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1410.g56423 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56424 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1410.g56424 ⟨a56423, a56422, trivial, a56420, trivial⟩

theorem a56425 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1410.g56425 ⟨trivial, trivial, trivial⟩

theorem a56426 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1410.g56426 ⟨trivial, a56425, trivial⟩

theorem a56427 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1410.g56427 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56428 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1410.g56428 ⟨trivial, a56427, trivial⟩

theorem a56429 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1410.g56429 ⟨trivial, a56428, trivial⟩

theorem a56430 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1410.g56430 ⟨trivial, a56429, trivial⟩

theorem a56431 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1410.g56431 ⟨trivial, trivial, trivial, trivial, a56430, trivial⟩

theorem a56432 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1410.g56432 ⟨a56431, a56426, a56424, trivial⟩

theorem a56433 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1410.g56433 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56434 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1410.g56434 ⟨a56433, trivial, trivial, trivial, trivial, trivial⟩

theorem a56435 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1410.g56435 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56436 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1410.g56436 ⟨trivial, a56435, trivial⟩

theorem a56437 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1410.g56437 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56438 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1410.g56438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a56437, trivial⟩

theorem a56439 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1410.g56439 ⟨a56438, a56436, trivial, trivial, a56434, trivial⟩

theorem a56440 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1411.g56440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56441 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1411.g56441 ⟨trivial, trivial, trivial, trivial, trivial, a56440, trivial⟩

theorem a56442 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1411.g56442 ⟨a56441, a56439, trivial⟩

theorem a56443 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1411.g56443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56444 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1411.g56444 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56445 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1411.g56445 ⟨trivial, a56444, trivial⟩

theorem a56446 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1411.g56446 ⟨trivial, a56445, a56443, trivial⟩

theorem a56447 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1411.g56447 ⟨trivial, trivial, trivial, trivial⟩

theorem a56448 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1411.g56448 ⟨trivial, a56447, trivial⟩

theorem a56449 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1411.g56449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56450 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1411.g56450 ⟨a56449, a56448, trivial, trivial, trivial, a56446, trivial⟩

theorem a56451 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1411.g56451 ⟨a56450, trivial, a56442, trivial⟩

theorem a56452 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1411.g56452 ⟨trivial, trivial, trivial, trivial⟩

theorem a56453 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1411.g56453 ⟨trivial, trivial, trivial, a56452, trivial⟩

theorem a56454 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1411.g56454 ⟨trivial, trivial, trivial⟩

theorem a56455 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1411.g56455 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56456 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1411.g56456 ⟨a56455, a56454, a56453, trivial⟩

theorem a56457 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1411.g56457 ⟨trivial, trivial, trivial⟩

theorem a56458 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1411.g56458 ⟨trivial, trivial, trivial⟩

theorem a56459 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1411.g56459 ⟨trivial, a56458, trivial⟩

theorem a56460 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1411.g56460 ⟨trivial, a56459, trivial, a56457, trivial⟩

theorem a56461 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1411.g56461 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56462 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1411.g56462 ⟨trivial, trivial, trivial, trivial, a56461, trivial⟩

theorem a56463 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1411.g56463 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56464 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1411.g56464 ⟨trivial, a56463, trivial⟩

theorem a56465 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1411.g56465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56466 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1411.g56466 ⟨a56465, a56464, a56462, trivial⟩

theorem a56467 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1411.g56467 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56468 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1411.g56468 ⟨trivial, trivial, trivial, trivial, a56467, trivial⟩

theorem a56469 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1411.g56469 ⟨a56468, a56466, trivial⟩

theorem a56470 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1411.g56470 ⟨trivial, a56469, trivial⟩

theorem a56471 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1411.g56471 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56472 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1411.g56472 ⟨trivial, trivial, trivial, trivial, trivial, a56471, trivial⟩

theorem a56473 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1411.g56473 ⟨trivial, trivial, a56472, trivial⟩

theorem a56474 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1411.g56474 ⟨trivial, trivial, trivial, trivial⟩

theorem a56475 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1411.g56475 ⟨trivial, a56474, trivial⟩

theorem a56476 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1411.g56476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56477 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1411.g56477 ⟨a56476, a56475, trivial, a56473, trivial⟩

theorem a56478 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1411.g56478 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56479 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1411.g56479 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
