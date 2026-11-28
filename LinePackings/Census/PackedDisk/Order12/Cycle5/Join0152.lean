module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0608
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0609
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0610
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0611
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0151

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a24320 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0608.g24320 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24321 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0608.g24321 ⟨a24320, trivial, a24319, trivial⟩

theorem a24322 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0608.g24322 ⟨trivial, trivial, trivial, trivial⟩

theorem a24323 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24323 ⟨trivial, a24322, trivial⟩

theorem a24324 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0608.g24324 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24325 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0608.g24325 ⟨a24324, a24323, trivial, trivial, trivial⟩

theorem a24326 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0608.g24326 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24327 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0608.g24327 ⟨trivial, trivial, trivial, trivial, trivial, a24326, trivial⟩

theorem a24328 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0608.g24328 ⟨a24327, a24325, trivial⟩

theorem a24329 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24329 ⟨trivial, a24328, trivial⟩

theorem a24330 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24330 ⟨trivial, a24329, trivial⟩

theorem a24331 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24331 ⟨trivial, a24330, trivial⟩

theorem a24332 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0608.g24332 ⟨trivial, trivial, trivial⟩

theorem a24333 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0608.g24333 ⟨trivial, trivial, trivial, trivial⟩

theorem a24334 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0608.g24334 ⟨trivial, trivial, trivial, trivial⟩

theorem a24335 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24335 ⟨trivial, a24334, trivial⟩

theorem a24336 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0608.g24336 ⟨trivial, a24335, trivial, trivial, trivial, trivial, a24333, trivial⟩

theorem a24337 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0608.g24337 ⟨a24336, a24332, trivial, trivial⟩

theorem a24338 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0608.g24338 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24339 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0608.g24339 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24340 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24340 ⟨trivial, a24339, trivial⟩

theorem a24341 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0608.g24341 ⟨trivial, a24340, trivial, trivial, trivial, a24338, trivial⟩

theorem a24342 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0608.g24342 ⟨a24341, a24337, trivial⟩

theorem a24343 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24343 ⟨trivial, a24342, trivial⟩

theorem a24344 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0608.g24344 ⟨trivial, trivial, trivial, trivial⟩

theorem a24345 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24345 ⟨trivial, a24344, trivial⟩

theorem a24346 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0608.g24346 ⟨trivial, a24345, trivial, trivial, trivial⟩

theorem a24347 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0608.g24347 ⟨trivial, trivial, trivial, a24346, trivial⟩

theorem a24348 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0608.g24348 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24349 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0608.g24349 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24350 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24350 ⟨trivial, a24349, trivial⟩

theorem a24351 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0608.g24351 ⟨trivial, a24350, a24348, trivial⟩

theorem a24352 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24352 ⟨trivial, a24351, trivial⟩

theorem a24353 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24353 ⟨trivial, a24352, trivial⟩

theorem a24354 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24354 ⟨trivial, a24353, trivial⟩

theorem a24355 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0608.g24355 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24356 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24356 ⟨trivial, a24355, trivial⟩

theorem a24357 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24357 ⟨trivial, a24356, trivial⟩

theorem a24358 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0608.g24358 ⟨trivial, a24357, trivial⟩

theorem a24359 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0608.g24359 ⟨trivial, trivial, trivial, trivial⟩

theorem a24360 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0609.g24360 ⟨trivial, a24359, trivial⟩

theorem a24361 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0609.g24361 ⟨trivial, a24360, trivial, trivial, trivial⟩

theorem a24362 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0609.g24362 ⟨trivial, trivial, a24361, trivial⟩

theorem a24363 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0609.g24363 ⟨trivial, a24362, trivial⟩

theorem a24364 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0609.g24364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24365 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 30 Block0609.g24365 ⟨a24364, a24363, a24358, a24354, trivial, trivial, trivial, trivial, a24347, trivial⟩

theorem a24366 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0609.g24366 ⟨a24365, a24343, a24331, trivial, trivial, a24321, trivial⟩

theorem a24367 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0609.g24367 ⟨a24366, trivial, trivial⟩

theorem a24368 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0609.g24368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24369 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0609.g24369 ⟨a24368, trivial, trivial⟩

theorem a24370 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0609.g24370 ⟨trivial, a24369, trivial⟩

theorem a24371 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0609.g24371 ⟨a24370, a24367, trivial⟩

theorem a24372 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0609.g24372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24373 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0609.g24373 ⟨a24372, trivial, trivial, trivial⟩

theorem a24374 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0609.g24374 ⟨trivial, a24373, trivial⟩

theorem a24375 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0609.g24375 ⟨trivial, trivial, trivial, trivial⟩

theorem a24376 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0609.g24376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24377 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0609.g24377 ⟨a24376, trivial, trivial, trivial, trivial, a24375, trivial⟩

theorem a24378 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0609.g24378 ⟨a24377, a24374, trivial, trivial⟩

theorem a24379 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0609.g24379 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24380 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0609.g24380 ⟨trivial, trivial, trivial, trivial, trivial, a24379, trivial⟩

theorem a24381 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0609.g24381 ⟨a24380, a24378, trivial⟩

theorem a24382 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0609.g24382 ⟨trivial, a24381, trivial⟩

theorem a24383 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0609.g24383 ⟨trivial, trivial, trivial, trivial⟩

theorem a24384 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0609.g24384 ⟨trivial, trivial, trivial, trivial⟩

theorem a24385 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0609.g24385 ⟨trivial, trivial, trivial, trivial⟩

theorem a24386 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0609.g24386 ⟨trivial, trivial, a24385, trivial⟩

theorem a24387 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0609.g24387 ⟨trivial, a24386, trivial⟩

theorem a24388 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0609.g24388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24389 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 54 Block0609.g24389 ⟨a24388, a24387, trivial, trivial, a24384, trivial, trivial, a24383, trivial⟩

theorem a24390 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0609.g24390 ⟨a24389, a24382, trivial, trivial⟩

theorem a24391 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0609.g24391 ⟨trivial, trivial, trivial⟩

theorem a24392 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0609.g24392 ⟨trivial, trivial, trivial, trivial⟩

theorem a24393 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0609.g24393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24392, trivial⟩

theorem a24394 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0609.g24394 ⟨a24393, a24391, trivial, trivial⟩

theorem a24395 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0609.g24395 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24396 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0609.g24396 ⟨trivial, trivial, trivial, trivial, trivial, a24395, trivial⟩

theorem a24397 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0609.g24397 ⟨a24396, a24394, trivial⟩

theorem a24398 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0609.g24398 ⟨trivial, a24397, trivial⟩

theorem a24399 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0609.g24399 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24400 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0610.g24400 ⟨trivial, trivial, a24399, trivial⟩

theorem a24401 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0610.g24401 ⟨trivial, a24400, trivial⟩

theorem a24402 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0610.g24402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24403 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 31 Block0610.g24403 ⟨a24402, a24401, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24404 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0610.g24404 ⟨a24403, a24398, trivial, trivial⟩

theorem a24405 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0610.g24405 ⟨trivial, a24404, trivial⟩

theorem a24406 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0610.g24406 ⟨trivial, trivial, trivial, trivial⟩

theorem a24407 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0610.g24407 ⟨trivial, trivial, a24406, trivial⟩

theorem a24408 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0610.g24408 ⟨trivial, a24407, trivial⟩

theorem a24409 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0610.g24409 ⟨trivial, a24408, trivial, trivial, trivial⟩

theorem a24410 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0610.g24410 ⟨trivial, trivial, trivial, trivial⟩

theorem a24411 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0610.g24411 ⟨trivial, trivial, trivial, trivial⟩

theorem a24412 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0610.g24412 ⟨trivial, trivial, a24411, trivial⟩

theorem a24413 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0610.g24413 ⟨trivial, a24412, trivial⟩

theorem a24414 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0610.g24414 ⟨trivial, a24413, trivial, trivial, trivial⟩

theorem a24415 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0610.g24415 ⟨trivial, a24414, trivial⟩

theorem a24416 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0610.g24416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24417 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0610.g24417 ⟨a24416, a24415, trivial, a24410, trivial, trivial, trivial, a24409, trivial⟩

theorem a24418 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0610.g24418 ⟨a24417, a24405, trivial, trivial, trivial, a24390, trivial⟩

theorem a24419 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0610.g24419 ⟨a24418, a24371, a24316, trivial⟩

theorem a24420 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0610.g24420 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24421 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0610.g24421 ⟨a24420, trivial, trivial⟩

theorem a24422 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0610.g24422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24423 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0610.g24423 ⟨a24422, trivial, trivial⟩

theorem a24424 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0610.g24424 ⟨trivial, a24423, trivial⟩

theorem a24425 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0610.g24425 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24426 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0610.g24426 ⟨a24425, a24424, a24421, trivial⟩

theorem a24427 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0610.g24427 ⟨trivial, a24426, trivial⟩

theorem a24428 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0610.g24428 ⟨a24427, a24419, trivial⟩

theorem a24429 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0610.g24429 ⟨trivial, trivial, trivial, trivial⟩

theorem a24430 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0610.g24430 ⟨trivial, a24429, trivial⟩

theorem a24431 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0610.g24431 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24432 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0610.g24432 ⟨trivial, trivial, trivial⟩

theorem a24433 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0610.g24433 ⟨trivial, a24432, trivial⟩

theorem a24434 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0610.g24434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24435 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0610.g24435 ⟨a24434, a24433, a24431, trivial, trivial, a24430, trivial⟩

theorem a24436 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0610.g24436 ⟨a24435, trivial, trivial⟩

theorem a24437 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0610.g24437 ⟨trivial, trivial, trivial, trivial⟩

theorem a24438 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0610.g24438 ⟨trivial, trivial, trivial⟩

theorem a24439 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0610.g24439 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24440 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 7 Block0611.g24440 ⟨a24439, a24438, a24437, trivial, trivial, trivial, trivial⟩

theorem a24441 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0611.g24441 ⟨a24440, trivial, trivial⟩

theorem a24442 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0611.g24442 ⟨trivial, a24441, trivial⟩

theorem a24443 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0611.g24443 ⟨trivial, trivial, trivial, trivial⟩

theorem a24444 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0611.g24444 ⟨trivial, trivial, trivial, trivial⟩

theorem a24445 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0611.g24445 ⟨trivial, a24444, trivial⟩

theorem a24446 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0611.g24446 ⟨trivial, a24445, trivial, trivial, trivial, trivial, a24443, trivial⟩

theorem a24447 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0611.g24447 ⟨a24446, a24442, a24436, trivial⟩

theorem a24448 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0611.g24448 ⟨trivial, trivial, trivial, trivial⟩

theorem a24449 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0611.g24449 ⟨trivial, a24448, trivial⟩

theorem a24450 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0611.g24450 ⟨trivial, trivial, a24449, trivial⟩

theorem a24451 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0611.g24451 ⟨trivial, trivial, trivial, trivial⟩

theorem a24452 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0611.g24452 ⟨trivial, a24451, trivial⟩

theorem a24453 : GoodAt (mkPar 12 5) tab12 [2, 3, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0611.g24453 ⟨trivial, a24452, trivial⟩

theorem a24454 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0611.g24454 ⟨trivial, a24453, a24450, trivial, trivial⟩

theorem a24455 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0611.g24455 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24456 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0611.g24456 ⟨a24455, trivial, trivial⟩

theorem a24457 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0611.g24457 ⟨trivial, a24456, trivial⟩

theorem a24458 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0611.g24458 ⟨trivial, a24457, trivial⟩

theorem a24459 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0611.g24459 ⟨trivial, a24458, trivial, trivial⟩

theorem a24460 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0611.g24460 ⟨trivial, trivial, trivial, trivial⟩

theorem a24461 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0611.g24461 ⟨trivial, a24460, trivial⟩

theorem a24462 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0611.g24462 ⟨trivial, a24461, a24459, trivial⟩

theorem a24463 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0611.g24463 ⟨trivial, trivial, trivial, trivial⟩

theorem a24464 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0611.g24464 ⟨a24463, trivial⟩

theorem a24465 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0611.g24465 ⟨a24464, trivial⟩

theorem a24466 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0611.g24466 ⟨trivial, trivial, trivial, trivial⟩

theorem a24467 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0611.g24467 ⟨trivial, trivial, trivial, trivial⟩

theorem a24468 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0611.g24468 ⟨a24467, trivial⟩

theorem a24469 : GoodAt (mkPar 12 5) tab12 [2, 4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0611.g24469 ⟨trivial, a24468, a24466, trivial⟩

theorem a24470 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0611.g24470 ⟨a24469, a24465, a24462, trivial⟩

theorem a24471 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0611.g24471 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24472 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0611.g24472 ⟨trivial, trivial, a24471, trivial⟩

theorem a24473 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0611.g24473 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24474 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0611.g24474 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24475 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0611.g24475 ⟨trivial, a24474, trivial⟩

theorem a24476 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0611.g24476 ⟨trivial, a24475, trivial⟩

theorem a24477 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0611.g24477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24478 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0611.g24478 ⟨a24477, a24476, trivial, trivial, trivial, trivial, a24473, trivial⟩

theorem a24479 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0611.g24479 ⟨a24478, a24472, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
