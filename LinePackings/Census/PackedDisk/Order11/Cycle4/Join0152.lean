module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0608
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0609
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0610
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0611
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0149
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0151

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a24320 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0608.g24320 ⟨a24319, a24318, trivial⟩

theorem a24321 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0608.g24321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24322 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0608.g24322 ⟨a24321, trivial, trivial⟩

theorem a24323 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24323 ⟨trivial, a24322, trivial⟩

theorem a24324 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0608.g24324 ⟨trivial, trivial, trivial⟩

theorem a24325 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0608.g24325 ⟨trivial, trivial, trivial, trivial, trivial, a24324, trivial⟩

theorem a24326 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0608.g24326 ⟨a24325, a24323, a24320, trivial⟩

theorem a24327 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24327 ⟨trivial, a24326, trivial⟩

theorem a24328 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0608.g24328 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24329 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24329 ⟨trivial, a24328, trivial⟩

theorem a24330 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0608.g24330 ⟨trivial, trivial, a24329, trivial⟩

theorem a24331 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0608.g24331 ⟨trivial, trivial, trivial, trivial⟩

theorem a24332 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 6, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0608.g24332 ⟨trivial, trivial, trivial⟩

theorem a24333 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0608.g24333 ⟨trivial, a24332, trivial, a24331, trivial⟩

theorem a24334 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24334 ⟨trivial, a24333, trivial⟩

theorem a24335 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0608.g24335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24336 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0608.g24336 ⟨a24335, a24334, trivial, trivial, trivial, trivial, trivial, a24330, trivial⟩

theorem a24337 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0608.g24337 ⟨a24336, a24327, a24316, trivial, trivial, trivial, a24314, trivial⟩

theorem a24338 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0608.g24338 ⟨a24337, a24301, a24269, trivial, trivial⟩

theorem a24339 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0608.g24339 ⟨trivial, trivial, trivial⟩

theorem a24340 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24340 ⟨trivial, a24339, trivial⟩

theorem a24341 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24341 ⟨trivial, a24340, trivial⟩

theorem a24342 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0608.g24342 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24343 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0608.g24343 ⟨a24342, a24341, trivial, trivial, trivial⟩

theorem a24344 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24344 ⟨trivial, a24343, trivial⟩

theorem a24345 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0608.g24345 ⟨a24344, a24338, trivial⟩

theorem a24346 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0608.g24346 ⟨trivial, trivial, trivial, trivial⟩

theorem a24347 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0608.g24347 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24348 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24348 ⟨trivial, a24347, trivial⟩

theorem a24349 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0608.g24349 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24350 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0608.g24350 ⟨a24349, a24348, trivial, trivial, trivial⟩

theorem a24351 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0608.g24351 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24352 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0608.g24352 ⟨a24351, trivial, a24350, trivial⟩

theorem a24353 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0608.g24353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24354 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0608.g24354 ⟨a24353, a24352, trivial⟩

theorem a24355 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24355 ⟨trivial, a24354, trivial⟩

theorem a24356 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0608.g24356 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24357 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0608.g24357 ⟨trivial, trivial, a24356, trivial⟩

theorem a24358 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0608.g24358 ⟨trivial, a24357, trivial⟩

theorem a24359 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 3, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0608.g24359 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24360 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0609.g24360 ⟨trivial, trivial, a24359, trivial⟩

theorem a24361 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0609.g24361 ⟨trivial, trivial, a24360, trivial⟩

theorem a24362 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0609.g24362 ⟨trivial, a24361, trivial⟩

theorem a24363 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0609.g24363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24364 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0609.g24364 ⟨a24363, a24362, trivial, trivial, trivial, trivial, trivial, a24358, trivial⟩

theorem a24365 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0609.g24365 ⟨a24364, a24355, a24346, trivial, trivial⟩

theorem a24366 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0609.g24366 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24367 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0609.g24367 ⟨trivial, trivial, trivial⟩

theorem a24368 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0609.g24368 ⟨trivial, trivial, a24367, trivial⟩

theorem a24369 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0609.g24369 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24370 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0609.g24370 ⟨a24369, trivial, trivial, trivial, trivial, trivial⟩

theorem a24371 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0609.g24371 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24372 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0609.g24372 ⟨a24371, trivial, a24370, trivial⟩

theorem a24373 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0609.g24373 ⟨trivial, trivial, trivial, trivial⟩

theorem a24374 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0609.g24374 ⟨trivial, trivial, trivial, trivial⟩

theorem a24375 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0609.g24375 ⟨trivial, trivial, trivial, trivial, trivial, a24374, trivial⟩

theorem a24376 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0609.g24376 ⟨a24375, a24373, a24372, trivial⟩

theorem a24377 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0609.g24377 ⟨trivial, a24376, trivial⟩

theorem a24378 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0609.g24378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24379 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0609.g24379 ⟨trivial, trivial, a24378, trivial⟩

theorem a24380 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0609.g24380 ⟨trivial, trivial, a24379, trivial⟩

theorem a24381 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0609.g24381 ⟨trivial, trivial, trivial, trivial⟩

theorem a24382 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0609.g24382 ⟨trivial, trivial, trivial, a24381, trivial⟩

theorem a24383 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0609.g24383 ⟨trivial, a24382, trivial⟩

theorem a24384 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0609.g24384 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24385 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0609.g24385 ⟨a24384, a24383, trivial, trivial, trivial, trivial, trivial, a24380, trivial⟩

theorem a24386 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0609.g24386 ⟨a24385, a24377, a24368, a24366, trivial, trivial⟩

theorem a24387 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0609.g24387 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24388 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0609.g24388 ⟨a24387, trivial⟩

theorem a24389 : GoodAt (mkPar 11 4) tab11 [3, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0609.g24389 ⟨a24388, a24386, trivial⟩

theorem a24390 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0609.g24390 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24391 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0609.g24391 ⟨trivial, trivial, trivial, a24390, trivial⟩

theorem a24392 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0609.g24392 ⟨trivial, trivial, a24391, trivial⟩

theorem a24393 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0609.g24393 ⟨trivial, a24392, trivial⟩

theorem a24394 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0609.g24394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24395 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0609.g24395 ⟨a24394, a24393, trivial, trivial, trivial, trivial⟩

theorem a24396 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 3, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0609.g24396 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24397 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 3, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0609.g24397 ⟨trivial, trivial, trivial, a24396, trivial⟩

theorem a24398 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0609.g24398 ⟨trivial, a24397, trivial⟩

theorem a24399 : GoodAt (mkPar 11 4) tab11 [5, 0, 3, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0609.g24399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24400 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0610.g24400 ⟨a24399, a24398, trivial, trivial, trivial, trivial, trivial⟩

theorem a24401 : GoodAt (mkPar 11 4) tab11 [3, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0610.g24401 ⟨a24400, trivial⟩

theorem a24402 : GoodAt (mkPar 11 4) tab11 [4, 4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0610.g24402 ⟨trivial, a24401, trivial, trivial, a24395, trivial⟩

theorem a24403 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0610.g24403 ⟨a24402, a24389, trivial, trivial, a24365, trivial⟩

theorem a24404 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0610.g24404 ⟨a24403, a24345, a24265, trivial, a24256, trivial⟩

theorem a24405 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0610.g24405 ⟨a24404, a24191, a23939, trivial, trivial⟩

theorem a24406 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0610.g24406 ⟨a24405, trivial, trivial⟩

theorem a24407 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0610.g24407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24408 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0610.g24408 ⟨a24407, trivial, trivial, trivial⟩

theorem a24409 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0610.g24409 ⟨trivial, a24408, trivial⟩

theorem a24410 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0610.g24410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24411 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0610.g24411 ⟨a24410, a24409, trivial, trivial⟩

theorem a24412 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0610.g24412 ⟨a24411, trivial⟩

theorem a24413 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0610.g24413 ⟨trivial, a24412, trivial⟩

theorem a24414 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0610.g24414 ⟨trivial, trivial, trivial, trivial⟩

theorem a24415 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0610.g24415 ⟨trivial, a24414, trivial⟩

theorem a24416 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0610.g24416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24417 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0610.g24417 ⟨a24416, a24415, trivial, trivial⟩

theorem a24418 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0610.g24418 ⟨a24417, trivial⟩

theorem a24419 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0610.g24419 ⟨trivial, trivial, a24418, trivial⟩

theorem a24420 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0610.g24420 ⟨trivial, a24419, trivial⟩

theorem a24421 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0610.g24421 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24422 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0610.g24422 ⟨a24421, trivial⟩

theorem a24423 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0610.g24423 ⟨trivial, trivial, a24422, trivial⟩

theorem a24424 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0610.g24424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24425 : GoodAt (mkPar 11 4) tab11 [6, 6, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0610.g24425 ⟨trivial, a24424, trivial⟩

theorem a24426 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0610.g24426 ⟨trivial, a24425, trivial, trivial, trivial, trivial, trivial, a24423, trivial⟩

theorem a24427 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0610.g24427 ⟨a24426, a24420, trivial, trivial, trivial, trivial, a24413, trivial⟩

theorem a24428 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0610.g24428 ⟨a24427, trivial, trivial⟩

theorem a24429 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0610.g24429 ⟨trivial, trivial, trivial, trivial⟩

theorem a24430 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0610.g24430 ⟨a24429, trivial, trivial⟩

theorem a24431 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0610.g24431 ⟨trivial, trivial, trivial, trivial⟩

theorem a24432 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0610.g24432 ⟨a24431, trivial, trivial⟩

theorem a24433 : GoodAt (mkPar 11 4) tab11 [1, 1, 3, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0610.g24433 ⟨trivial, trivial, trivial⟩

theorem a24434 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0610.g24434 ⟨trivial, a24433, trivial, trivial⟩

theorem a24435 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0610.g24435 ⟨a24434, a24432, trivial⟩

theorem a24436 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0610.g24436 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24437 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0610.g24437 ⟨a24436, trivial, trivial, trivial⟩

theorem a24438 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0610.g24438 ⟨trivial, trivial, trivial⟩

theorem a24439 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0610.g24439 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24440 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0611.g24440 ⟨a24439, a24438, trivial, trivial, a24437, trivial⟩

theorem a24441 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0611.g24441 ⟨a24440, trivial, trivial⟩

theorem a24442 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24442 ⟨trivial, a24441, trivial⟩

theorem a24443 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24443 ⟨trivial, a24442, trivial⟩

theorem a24444 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24444 ⟨trivial, a24443, trivial⟩

theorem a24445 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0611.g24445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24446 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0611.g24446 ⟨a24445, trivial, trivial, trivial, trivial⟩

theorem a24447 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24447 ⟨trivial, a24446, trivial⟩

theorem a24448 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0611.g24448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24449 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0611.g24449 ⟨a24448, a24447, trivial, trivial⟩

theorem a24450 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24450 ⟨trivial, a24449, trivial⟩

theorem a24451 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24451 ⟨trivial, a24450, trivial⟩

theorem a24452 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0611.g24452 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24453 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24453 ⟨trivial, a24452, trivial⟩

theorem a24454 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0611.g24454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24455 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0611.g24455 ⟨a24454, a24453, trivial, trivial⟩

theorem a24456 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24456 ⟨trivial, a24455, trivial⟩

theorem a24457 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0611.g24457 ⟨trivial, trivial, a24456, trivial⟩

theorem a24458 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24458 ⟨trivial, a24457, trivial⟩

theorem a24459 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0611.g24459 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24460 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24460 ⟨trivial, a24459, trivial⟩

theorem a24461 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0611.g24461 ⟨trivial, trivial, a24460, trivial⟩

theorem a24462 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0611.g24462 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24463 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24463 ⟨trivial, a24462, trivial⟩

theorem a24464 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 9 382 Block0611.g24464 ⟨trivial, a24463, trivial, trivial, trivial, trivial, trivial, trivial, a24461, trivial⟩

theorem a24465 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0611.g24465 ⟨a24464, a24458, trivial, trivial, trivial, trivial, a24451, trivial⟩

theorem a24466 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0611.g24466 ⟨a24465, a24444, trivial, trivial⟩

theorem a24467 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0611.g24467 ⟨trivial, trivial, trivial, trivial⟩

theorem a24468 : GoodAt (mkPar 11 4) tab11 [1, 4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24468 ⟨trivial, a24467, trivial⟩

theorem a24469 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0611.g24469 ⟨a24468, a24466, trivial⟩

theorem a24470 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0611.g24470 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24471 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0611.g24471 ⟨a24470, trivial, trivial⟩

theorem a24472 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0611.g24472 ⟨a24471, trivial⟩

theorem a24473 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24473 ⟨trivial, a24472, trivial⟩

theorem a24474 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24474 ⟨trivial, a24473, trivial⟩

theorem a24475 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0611.g24475 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24476 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0611.g24476 ⟨a24475, a24474, trivial, trivial⟩

theorem a24477 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0611.g24477 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24478 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0611.g24478 ⟨trivial, a24477, trivial⟩

theorem a24479 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0611.g24479 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
