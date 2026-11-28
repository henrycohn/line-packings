module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0608
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0609
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0610
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0611
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0151

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a24320 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0608.g24320 ⟨a24319, trivial⟩

theorem a24321 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0608.g24321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24322 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0608.g24322 ⟨a24321, a24320, trivial, trivial, a24318, trivial⟩

theorem a24323 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0608.g24323 ⟨a24322, a24314, trivial⟩

theorem a24324 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0608.g24324 ⟨trivial, trivial, trivial, trivial⟩

theorem a24325 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24325 ⟨trivial, a24324, trivial⟩

theorem a24326 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24326 ⟨trivial, a24325, trivial⟩

theorem a24327 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0608.g24327 ⟨a24326, trivial⟩

theorem a24328 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0608.g24328 ⟨trivial, trivial, trivial, trivial⟩

theorem a24329 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24329 ⟨trivial, a24328, trivial⟩

theorem a24330 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0608.g24330 ⟨trivial, trivial, trivial, trivial⟩

theorem a24331 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24331 ⟨trivial, a24330, trivial⟩

theorem a24332 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24332 ⟨trivial, a24331, trivial⟩

theorem a24333 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0608.g24333 ⟨trivial, a24332, a24329, trivial⟩

theorem a24334 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0608.g24334 ⟨a24333, a24327, a24323, trivial⟩

theorem a24335 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0608.g24335 ⟨trivial, trivial, trivial⟩

theorem a24336 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0608.g24336 ⟨trivial, trivial, trivial, trivial⟩

theorem a24337 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0608.g24337 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24338 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block0608.g24338 ⟨a24337, trivial, trivial, trivial, trivial, a24336, trivial⟩

theorem a24339 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0608.g24339 ⟨a24338, trivial, a24335, trivial⟩

theorem a24340 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0608.g24340 ⟨trivial, trivial, trivial⟩

theorem a24341 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0608.g24341 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24342 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0608.g24342 ⟨a24341, trivial, trivial, trivial, a24340, trivial⟩

theorem a24343 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0608.g24343 ⟨a24342, trivial, trivial, trivial⟩

theorem a24344 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0608.g24344 ⟨trivial, trivial, trivial⟩

theorem a24345 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24345 ⟨trivial, a24344, trivial⟩

theorem a24346 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0608.g24346 ⟨trivial, trivial, trivial⟩

theorem a24347 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0608.g24347 ⟨trivial, trivial, trivial⟩

theorem a24348 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0608.g24348 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24349 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0608.g24349 ⟨a24348, a24347, trivial, a24346, trivial⟩

theorem a24350 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0608.g24350 ⟨trivial, trivial, trivial⟩

theorem a24351 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0608.g24351 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24352 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24352 ⟨trivial, a24351, trivial⟩

theorem a24353 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0608.g24353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24354 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0608.g24354 ⟨trivial, trivial, trivial, trivial, trivial, a24353, trivial⟩

theorem a24355 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0608.g24355 ⟨a24354, a24352, a24350, trivial, trivial, a24349, trivial⟩

theorem a24356 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0608.g24356 ⟨a24355, a24345, a24343, trivial⟩

theorem a24357 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0608.g24357 ⟨trivial, trivial, trivial, trivial⟩

theorem a24358 : GoodAt (mkPar 10 4) tab10 [1, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24358 ⟨trivial, a24357, trivial⟩

theorem a24359 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0608.g24359 ⟨a24358, a24356, trivial⟩

theorem a24360 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0609.g24360 ⟨trivial, trivial, trivial, trivial⟩

theorem a24361 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0609.g24361 ⟨trivial, trivial, trivial, trivial⟩

theorem a24362 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0609.g24362 ⟨trivial, a24361, trivial⟩

theorem a24363 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0609.g24363 ⟨trivial, a24362, a24360, trivial⟩

theorem a24364 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0609.g24364 ⟨a24363, a24359, a24339, trivial⟩

theorem a24365 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0609.g24365 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24366 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0609.g24366 ⟨trivial, trivial, a24365, trivial⟩

theorem a24367 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0609.g24367 ⟨trivial, trivial, trivial⟩

theorem a24368 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0609.g24368 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24369 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0609.g24369 ⟨a24368, a24367, a24366, trivial⟩

theorem a24370 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0609.g24370 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24371 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0609.g24371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24372 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0609.g24372 ⟨a24371, trivial, a24370, trivial⟩

theorem a24373 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0609.g24373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24374 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0609.g24374 ⟨trivial, trivial, a24373, trivial⟩

theorem a24375 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0609.g24375 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24376 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block0609.g24376 ⟨trivial, trivial, a24375, a24374, trivial⟩

theorem a24377 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0609.g24377 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24378 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0609.g24378 ⟨trivial, trivial, a24377, trivial⟩

theorem a24379 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0609.g24379 ⟨trivial, a24378, trivial⟩

theorem a24380 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0609.g24380 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24381 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block0609.g24381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a24380, trivial⟩

theorem a24382 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0609.g24382 ⟨a24381, a24379, trivial, trivial, trivial, trivial, a24376, trivial⟩

theorem a24383 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0609.g24383 ⟨a24382, a24372, a24369, trivial⟩

theorem a24384 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0609.g24384 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24385 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0609.g24385 ⟨trivial, trivial, a24384, trivial⟩

theorem a24386 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0609.g24386 ⟨trivial, trivial, trivial, trivial⟩

theorem a24387 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0609.g24387 ⟨trivial, a24386, trivial⟩

theorem a24388 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0609.g24388 ⟨trivial, a24387, a24385, trivial⟩

theorem a24389 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0609.g24389 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24390 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0609.g24390 ⟨a24389, trivial, trivial, trivial, trivial⟩

theorem a24391 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 3, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0609.g24391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24392 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0609.g24392 ⟨a24391, trivial, trivial, trivial, trivial⟩

theorem a24393 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 3, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0609.g24393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24394 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 3, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0609.g24394 ⟨a24393, trivial, trivial, trivial, trivial⟩

theorem a24395 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0609.g24395 ⟨trivial, a24394, trivial⟩

theorem a24396 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 3, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0609.g24396 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24397 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 3, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0609.g24397 ⟨trivial, trivial, trivial⟩

theorem a24398 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 3, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0609.g24398 ⟨trivial, a24397, trivial, trivial, trivial, trivial, a24396, trivial⟩

theorem a24399 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0609.g24399 ⟨a24398, a24395, trivial, a24392, trivial⟩

theorem a24400 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0610.g24400 ⟨trivial, a24399, trivial⟩

theorem a24401 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0610.g24401 ⟨trivial, trivial, trivial, trivial⟩

theorem a24402 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0610.g24402 ⟨a24401, a24400, a24390, trivial⟩

theorem a24403 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0610.g24403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24404 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0610.g24404 ⟨a24403, trivial, trivial, trivial⟩

theorem a24405 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0610.g24405 ⟨trivial, trivial, trivial, trivial⟩

theorem a24406 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0610.g24406 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24407 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0610.g24407 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24408 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0610.g24408 ⟨trivial, a24407, trivial⟩

theorem a24409 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0610.g24409 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24410 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0610.g24410 ⟨a24409, a24408, trivial, trivial, trivial, trivial, a24406, trivial⟩

theorem a24411 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0610.g24411 ⟨a24410, a24405, a24404, trivial⟩

theorem a24412 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0610.g24412 ⟨trivial, a24411, trivial⟩

theorem a24413 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0610.g24413 ⟨trivial, trivial, trivial, trivial⟩

theorem a24414 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0610.g24414 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24415 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0610.g24415 ⟨trivial, trivial, trivial, trivial⟩

theorem a24416 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0610.g24416 ⟨trivial, a24415, trivial⟩

theorem a24417 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0610.g24417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24418 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0610.g24418 ⟨a24417, a24416, a24414, a24413, trivial⟩

theorem a24419 : GoodAt (mkPar 10 4) tab10 [2, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0610.g24419 ⟨trivial, trivial, trivial, trivial⟩

theorem a24420 : GoodAt (mkPar 10 4) tab10 [0, 3, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0610.g24420 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24421 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0610.g24421 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24422 : GoodAt (mkPar 10 4) tab10 [1, 3, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0610.g24422 ⟨trivial, a24421, trivial⟩

theorem a24423 : GoodAt (mkPar 10 4) tab10 [3, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0610.g24423 ⟨trivial, a24422, a24420, trivial⟩

theorem a24424 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0610.g24424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24425 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0610.g24425 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24426 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0610.g24426 ⟨trivial, a24425, trivial⟩

theorem a24427 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0610.g24427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24428 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0610.g24428 ⟨a24427, a24426, trivial, a24424, trivial⟩

theorem a24429 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0610.g24429 ⟨trivial, a24428, trivial⟩

theorem a24430 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0610.g24430 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24431 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0610.g24431 ⟨trivial, trivial, trivial, trivial, a24430, trivial⟩

theorem a24432 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0610.g24432 ⟨a24431, a24429, a24423, a24419, trivial, a24418, trivial⟩

theorem a24433 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0610.g24433 ⟨a24432, a24412, a24402, a24388, trivial, a24383, trivial⟩

theorem a24434 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0610.g24434 ⟨a24433, a24364, trivial, trivial⟩

theorem a24435 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0610.g24435 ⟨trivial, trivial, trivial⟩

theorem a24436 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0610.g24436 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24437 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0610.g24437 ⟨a24436, trivial, trivial, trivial, a24435, trivial⟩

theorem a24438 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0610.g24438 ⟨a24437, trivial, trivial, trivial⟩

theorem a24439 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0610.g24439 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24440 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0611.g24440 ⟨a24439, trivial, trivial, trivial, trivial⟩

theorem a24441 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0611.g24441 ⟨trivial, trivial, trivial⟩

theorem a24442 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0611.g24442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24443 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0611.g24443 ⟨a24442, a24441, trivial, trivial, trivial, a24440, trivial⟩

theorem a24444 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0611.g24444 ⟨a24443, trivial, a24438, trivial⟩

theorem a24445 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24445 ⟨trivial, a24444, trivial⟩

theorem a24446 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0611.g24446 ⟨trivial, trivial, trivial, trivial⟩

theorem a24447 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0611.g24447 ⟨a24446, a24445, trivial⟩

theorem a24448 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0611.g24448 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24449 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0611.g24449 ⟨a24448, trivial, trivial, trivial⟩

theorem a24450 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0611.g24450 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24451 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0611.g24451 ⟨trivial, trivial, trivial, trivial, trivial, a24450, trivial⟩

theorem a24452 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0611.g24452 ⟨a24451, trivial, trivial, a24449, trivial⟩

theorem a24453 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0611.g24453 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24454 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0611.g24454 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24455 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24455 ⟨trivial, a24454, trivial⟩

theorem a24456 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0611.g24456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24457 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0611.g24457 ⟨a24456, a24455, trivial, a24453, trivial⟩

theorem a24458 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24458 ⟨trivial, a24457, trivial⟩

theorem a24459 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24459 ⟨trivial, a24458, trivial⟩

theorem a24460 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0611.g24460 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24461 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0611.g24461 ⟨a24460, trivial, trivial, trivial⟩

theorem a24462 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0611.g24462 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24463 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0611.g24463 ⟨a24462, trivial, a24461, trivial⟩

theorem a24464 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0611.g24464 ⟨a24463, trivial⟩

theorem a24465 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0611.g24465 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24466 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0611.g24466 ⟨trivial, trivial, trivial, trivial, a24465, trivial⟩

theorem a24467 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0611.g24467 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24468 : GoodAt (mkPar 10 4) tab10 [0, 4, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24468 ⟨trivial, a24467, trivial⟩

theorem a24469 : GoodAt (mkPar 10 4) tab10 [4, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24469 ⟨trivial, a24468, trivial⟩

theorem a24470 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0611.g24470 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24471 : GoodAt (mkPar 10 4) tab10 [5, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0611.g24471 ⟨a24470, trivial⟩

theorem a24472 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0611.g24472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24473 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0611.g24473 ⟨a24472, a24471, a24469, trivial, trivial, trivial, a24466, trivial⟩

theorem a24474 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0611.g24474 ⟨a24473, a24464, a24459, trivial, trivial, trivial, a24452, trivial⟩

theorem a24475 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0611.g24475 ⟨a24474, a24447, trivial, trivial⟩

theorem a24476 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0611.g24476 ⟨trivial, trivial, trivial, trivial⟩

theorem a24477 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0611.g24477 ⟨a24476, trivial⟩

theorem a24478 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24478 ⟨trivial, a24477, trivial⟩

theorem a24479 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 2, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0611.g24479 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
