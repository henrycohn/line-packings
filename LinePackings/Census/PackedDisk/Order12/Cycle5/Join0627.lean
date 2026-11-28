module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2508
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2509
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2510
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2511
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0625
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0626

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a100320 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2508.g100320 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100321 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2508.g100321 ⟨a100320, a100319, a100316, a100315, trivial, trivial, trivial, a100309, trivial⟩

theorem a100322 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2508.g100322 ⟨a100321, a100308, trivial, trivial⟩

theorem a100323 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2508.g100323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100324 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2508.g100324 ⟨a100323, trivial, trivial⟩

theorem a100325 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2508.g100325 ⟨trivial, a100324, trivial⟩

theorem a100326 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2508.g100326 ⟨trivial, a100325, trivial, trivial⟩

theorem a100327 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2508.g100327 ⟨trivial, trivial, trivial, trivial⟩

theorem a100328 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2508.g100328 ⟨a100327, trivial, a100326, trivial⟩

theorem a100329 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2508.g100329 ⟨trivial, trivial, trivial⟩

theorem a100330 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2508.g100330 ⟨trivial, a100329, trivial⟩

theorem a100331 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2508.g100331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100332 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2508.g100332 ⟨a100331, a100330, trivial, trivial⟩

theorem a100333 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2508.g100333 ⟨trivial, trivial, a100332, trivial⟩

theorem a100334 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2508.g100334 ⟨trivial, trivial, trivial, trivial⟩

theorem a100335 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2508.g100335 ⟨trivial, a100334, trivial⟩

theorem a100336 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2508.g100336 ⟨trivial, a100335, trivial⟩

theorem a100337 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2508.g100337 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100338 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2508.g100338 ⟨a100337, a100336, trivial, trivial⟩

theorem a100339 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2508.g100339 ⟨trivial, a100338, trivial⟩

theorem a100340 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2508.g100340 ⟨trivial, a100339, a100333, trivial⟩

theorem a100341 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2508.g100341 ⟨trivial, trivial, trivial, trivial⟩

theorem a100342 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2508.g100342 ⟨trivial, trivial, trivial, trivial⟩

theorem a100343 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2508.g100343 ⟨trivial, a100342, trivial⟩

theorem a100344 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2508.g100344 ⟨trivial, a100343, trivial, a100341, trivial⟩

theorem a100345 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2508.g100345 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100346 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2508.g100346 ⟨a100345, a100344, trivial⟩

theorem a100347 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2508.g100347 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100348 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2508.g100348 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100349 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2508.g100349 ⟨a100348, trivial, trivial, a100347, trivial⟩

theorem a100350 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2508.g100350 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100351 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2508.g100351 ⟨trivial, trivial, a100350, trivial⟩

theorem a100352 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2508.g100352 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100353 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2508.g100353 ⟨trivial, trivial, trivial, trivial⟩

theorem a100354 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2508.g100354 ⟨trivial, a100353, trivial⟩

theorem a100355 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2508.g100355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100356 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2508.g100356 ⟨a100355, a100354, a100352, a100351, trivial, trivial, trivial, a100349, trivial⟩

theorem a100357 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2508.g100357 ⟨a100356, a100346, trivial, trivial⟩

theorem a100358 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2508.g100358 ⟨trivial, a100357, trivial⟩

theorem a100359 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2508.g100359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100360 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2509.g100360 ⟨a100359, trivial, trivial, trivial, trivial⟩

theorem a100361 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2509.g100361 ⟨trivial, trivial, trivial, trivial⟩

theorem a100362 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2509.g100362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100363 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2509.g100363 ⟨trivial, a100362, trivial⟩

theorem a100364 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2509.g100364 ⟨trivial, a100363, a100361, trivial⟩

theorem a100365 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2509.g100365 ⟨trivial, trivial, trivial, trivial⟩

theorem a100366 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2509.g100366 ⟨trivial, a100365, trivial⟩

theorem a100367 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2509.g100367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100368 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2509.g100368 ⟨a100367, a100366, trivial, trivial, trivial⟩

theorem a100369 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2509.g100369 ⟨trivial, a100368, trivial⟩

theorem a100370 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2509.g100370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100371 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2509.g100371 ⟨a100370, a100369, trivial, a100364, trivial, trivial, trivial, a100360, trivial⟩

theorem a100372 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2509.g100372 ⟨a100371, a100358, a100340, trivial, trivial⟩

theorem a100373 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2509.g100373 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100374 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2509.g100374 ⟨trivial, a100373, trivial⟩

theorem a100375 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2509.g100375 ⟨a100374, a100372, trivial⟩

theorem a100376 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2509.g100376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100377 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2509.g100377 ⟨trivial, trivial, trivial, trivial⟩

theorem a100378 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2509.g100378 ⟨trivial, a100377, trivial⟩

theorem a100379 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2509.g100379 ⟨trivial, a100378, a100376, trivial, trivial⟩

theorem a100380 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2509.g100380 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100381 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2509.g100381 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100382 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 5, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2509.g100382 ⟨trivial, trivial, trivial, trivial⟩

theorem a100383 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2509.g100383 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100384 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2509.g100384 ⟨a100383, trivial, a100382, trivial, trivial⟩

theorem a100385 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2509.g100385 ⟨trivial, a100384, trivial⟩

theorem a100386 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block2509.g100386 ⟨trivial, a100385, trivial, a100381, trivial, trivial⟩

theorem a100387 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2509.g100387 ⟨trivial, a100386, trivial⟩

theorem a100388 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2509.g100388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100389 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2509.g100389 ⟨a100388, a100387, trivial, a100380, trivial, trivial, a100379, trivial⟩

theorem a100390 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2509.g100390 ⟨a100389, a100375, a100328, trivial, trivial, a100322, trivial⟩

theorem a100391 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2509.g100391 ⟨a100390, a100291, a100116, trivial⟩

theorem a100392 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2509.g100392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100393 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2509.g100393 ⟨a100392, trivial, trivial⟩

theorem a100394 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2509.g100394 ⟨trivial, trivial, trivial⟩

theorem a100395 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2509.g100395 ⟨trivial, a100394, trivial⟩

theorem a100396 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2509.g100396 ⟨trivial, a100395, trivial, trivial⟩

theorem a100397 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2509.g100397 ⟨trivial, a100396, trivial⟩

theorem a100398 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2509.g100398 ⟨trivial, a100397, trivial⟩

theorem a100399 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2509.g100399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100400 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2510.g100400 ⟨a100399, trivial, trivial⟩

theorem a100401 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2510.g100401 ⟨a100400, trivial⟩

theorem a100402 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2510.g100402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100403 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2510.g100403 ⟨a100402, a100401, a100398, trivial, trivial, a100393, trivial⟩

theorem a100404 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2510.g100404 ⟨a100403, trivial, trivial⟩

theorem a100405 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2510.g100405 ⟨trivial, trivial, trivial, trivial⟩

theorem a100406 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2510.g100406 ⟨trivial, trivial, trivial, trivial, a100405, trivial⟩

theorem a100407 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2510.g100407 ⟨a100406, a100404, trivial⟩

theorem a100408 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2510.g100408 ⟨trivial, trivial, trivial, trivial⟩

theorem a100409 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2510.g100409 ⟨trivial, a100408, trivial⟩

theorem a100410 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2510.g100410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100411 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2510.g100411 ⟨a100410, a100409, trivial, trivial⟩

theorem a100412 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2510.g100412 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100413 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2510.g100413 ⟨a100412, a100411, trivial⟩

theorem a100414 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2510.g100414 ⟨trivial, a100413, trivial⟩

theorem a100415 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2510.g100415 ⟨a100414, trivial⟩

theorem a100416 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2510.g100416 ⟨trivial, trivial, trivial, trivial⟩

theorem a100417 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2510.g100417 ⟨a100416, trivial⟩

theorem a100418 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2510.g100418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100419 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2510.g100419 ⟨a100418, a100417, trivial, trivial⟩

theorem a100420 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2510.g100420 ⟨trivial, a100419, trivial⟩

theorem a100421 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2510.g100421 ⟨trivial, trivial, trivial, trivial⟩

theorem a100422 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2510.g100422 ⟨a100421, trivial⟩

theorem a100423 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2510.g100423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100424 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2510.g100424 ⟨a100423, a100422, trivial, trivial⟩

theorem a100425 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2510.g100425 ⟨trivial, a100424, trivial⟩

theorem a100426 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2510.g100426 ⟨trivial, a100425, trivial⟩

theorem a100427 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2510.g100427 ⟨trivial, a100426, a100420, trivial⟩

theorem a100428 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2510.g100428 ⟨a100427, a100415, a100407, trivial⟩

theorem a100429 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2510.g100429 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100430 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2510.g100430 ⟨a100429, trivial, trivial⟩

theorem a100431 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2510.g100431 ⟨trivial, trivial, trivial⟩

theorem a100432 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2510.g100432 ⟨trivial, trivial, trivial⟩

theorem a100433 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2510.g100433 ⟨trivial, trivial, a100432, trivial⟩

theorem a100434 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2510.g100434 ⟨trivial, trivial, trivial⟩

theorem a100435 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2510.g100435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100436 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2510.g100436 ⟨trivial, trivial, trivial, trivial, trivial, a100435, trivial⟩

theorem a100437 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2510.g100437 ⟨a100436, a100434, trivial, trivial, trivial, a100433, trivial⟩

theorem a100438 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2510.g100438 ⟨a100437, a100431, a100430, trivial⟩

theorem a100439 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2510.g100439 ⟨trivial, a100438, trivial⟩

theorem a100440 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2511.g100440 ⟨trivial, trivial, trivial, trivial⟩

theorem a100441 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2511.g100441 ⟨a100440, a100439, trivial⟩

theorem a100442 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2511.g100442 ⟨trivial, trivial, trivial⟩

theorem a100443 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2511.g100443 ⟨trivial, trivial, trivial⟩

theorem a100444 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2511.g100444 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100445 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2511.g100445 ⟨trivial, a100444, trivial⟩

theorem a100446 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2511.g100446 ⟨trivial, trivial, a100445, trivial⟩

theorem a100447 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2511.g100447 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a100446, trivial⟩

theorem a100448 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block2511.g100448 ⟨a100447, trivial, a100443, a100442, trivial⟩

theorem a100449 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2511.g100449 ⟨trivial, trivial, trivial⟩

theorem a100450 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2511.g100450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100451 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2511.g100451 ⟨a100450, a100449, trivial, trivial, trivial⟩

theorem a100452 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2511.g100452 ⟨trivial, a100451, trivial⟩

theorem a100453 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2511.g100453 ⟨trivial, a100452, trivial⟩

theorem a100454 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2511.g100454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100455 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2511.g100455 ⟨a100454, trivial, trivial, trivial⟩

theorem a100456 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2511.g100456 ⟨a100455, trivial⟩

theorem a100457 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2511.g100457 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100458 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2511.g100458 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100459 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2511.g100459 ⟨trivial, a100458, trivial⟩

theorem a100460 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2511.g100460 ⟨trivial, a100459, trivial⟩

theorem a100461 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2511.g100461 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100462 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2511.g100462 ⟨a100461, trivial⟩

theorem a100463 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 158 Block2511.g100463 ⟨trivial, a100462, a100460, trivial, trivial, trivial, trivial, a100457, trivial⟩

theorem a100464 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2511.g100464 ⟨a100463, a100456, a100453, trivial, trivial, trivial, a100448, trivial⟩

theorem a100465 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2511.g100465 ⟨a100464, a100441, trivial, trivial⟩

theorem a100466 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2511.g100466 ⟨trivial, trivial, trivial⟩

theorem a100467 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2511.g100467 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100468 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2511.g100468 ⟨a100467, trivial, trivial, trivial, a100466, trivial⟩

theorem a100469 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2511.g100469 ⟨a100468, trivial, trivial, trivial⟩

theorem a100470 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2511.g100470 ⟨trivial, trivial, trivial⟩

theorem a100471 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2511.g100471 ⟨trivial, a100470, trivial⟩

theorem a100472 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2511.g100472 ⟨trivial, trivial, trivial⟩

theorem a100473 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2511.g100473 ⟨trivial, trivial, trivial⟩

theorem a100474 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2511.g100474 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100475 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2511.g100475 ⟨a100474, a100473, trivial, a100472, trivial⟩

theorem a100476 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2511.g100476 ⟨trivial, trivial, trivial⟩

theorem a100477 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2511.g100477 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100478 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2511.g100478 ⟨trivial, a100477, trivial⟩

theorem a100479 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2511.g100479 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
