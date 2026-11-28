module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1108
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1109
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1110
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1111
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0276

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a44320 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1108.g44320 ⟨a44319, trivial, trivial⟩

theorem a44321 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1108.g44321 ⟨trivial, trivial, trivial⟩

theorem a44322 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1108.g44322 ⟨trivial, a44321, trivial⟩

theorem a44323 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1108.g44323 ⟨trivial, a44322, trivial⟩

theorem a44324 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1108.g44324 ⟨trivial, a44323, trivial⟩

theorem a44325 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1108.g44325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44326 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1108.g44326 ⟨a44325, a44324, a44320, trivial⟩

theorem a44327 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1108.g44327 ⟨trivial, trivial, trivial⟩

theorem a44328 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1108.g44328 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44329 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1108.g44329 ⟨a44328, trivial, a44327, trivial⟩

theorem a44330 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1108.g44330 ⟨trivial, a44329, trivial⟩

theorem a44331 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1108.g44331 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44332 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1108.g44332 ⟨trivial, trivial, trivial, trivial⟩

theorem a44333 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1108.g44333 ⟨trivial, trivial, trivial, a44332, trivial⟩

theorem a44334 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1108.g44334 ⟨trivial, a44333, trivial⟩

theorem a44335 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1108.g44335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44336 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1108.g44336 ⟨a44335, a44334, trivial, trivial, trivial, trivial, a44331, trivial⟩

theorem a44337 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1108.g44337 ⟨a44336, a44330, trivial, a44326, trivial⟩

theorem a44338 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1108.g44338 ⟨trivial, trivial, trivial⟩

theorem a44339 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1108.g44339 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44340 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1108.g44340 ⟨a44339, a44338, trivial⟩

theorem a44341 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1108.g44341 ⟨trivial, a44340, trivial⟩

theorem a44342 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1108.g44342 ⟨trivial, a44341, trivial⟩

theorem a44343 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1108.g44343 ⟨trivial, trivial, trivial⟩

theorem a44344 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1108.g44344 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44345 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1108.g44345 ⟨a44344, a44343, trivial⟩

theorem a44346 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1108.g44346 ⟨trivial, trivial, trivial⟩

theorem a44347 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1108.g44347 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44348 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1108.g44348 ⟨a44347, a44346, trivial⟩

theorem a44349 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1108.g44349 ⟨trivial, a44348, trivial⟩

theorem a44350 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1108.g44350 ⟨trivial, trivial, trivial, trivial⟩

theorem a44351 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1108.g44351 ⟨trivial, a44350, trivial⟩

theorem a44352 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1108.g44352 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44353 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1108.g44353 ⟨a44352, a44351, trivial, trivial, trivial, trivial, trivial⟩

theorem a44354 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1108.g44354 ⟨a44353, a44349, a44345, trivial⟩

theorem a44355 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1108.g44355 ⟨a44354, trivial⟩

theorem a44356 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1108.g44356 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44357 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1108.g44357 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44358 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1108.g44358 ⟨trivial, a44357, trivial⟩

theorem a44359 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1108.g44359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44360 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1109.g44360 ⟨a44359, a44358, trivial, trivial, a44356, trivial⟩

theorem a44361 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1109.g44361 ⟨trivial, trivial, trivial, trivial⟩

theorem a44362 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1109.g44362 ⟨trivial, a44361, trivial⟩

theorem a44363 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1109.g44363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44364 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1109.g44364 ⟨a44363, a44362, trivial, trivial⟩

theorem a44365 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1109.g44365 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44366 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1109.g44366 ⟨a44365, a44364, trivial⟩

theorem a44367 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1109.g44367 ⟨a44366, trivial⟩

theorem a44368 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1109.g44368 ⟨trivial, a44367, trivial⟩

theorem a44369 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1109.g44369 ⟨trivial, a44368, trivial⟩

theorem a44370 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1109.g44370 ⟨trivial, trivial, trivial, trivial⟩

theorem a44371 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1109.g44371 ⟨trivial, a44370, trivial⟩

theorem a44372 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1109.g44372 ⟨trivial, a44371, trivial⟩

theorem a44373 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1109.g44373 ⟨trivial, trivial, trivial⟩

theorem a44374 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1109.g44374 ⟨trivial, a44373, trivial⟩

theorem a44375 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1109.g44375 ⟨trivial, a44374, trivial, trivial⟩

theorem a44376 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1109.g44376 ⟨trivial, trivial, trivial, trivial⟩

theorem a44377 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1109.g44377 ⟨trivial, a44376, trivial⟩

theorem a44378 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1109.g44378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44379 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1109.g44379 ⟨a44378, a44377, trivial, a44375, trivial⟩

theorem a44380 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1109.g44380 ⟨a44379, trivial⟩

theorem a44381 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1109.g44381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44382 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1109.g44382 ⟨trivial, trivial, trivial, trivial⟩

theorem a44383 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1109.g44383 ⟨trivial, a44382, trivial⟩

theorem a44384 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1109.g44384 ⟨trivial, a44383, trivial, trivial, trivial⟩

theorem a44385 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1109.g44385 ⟨a44384, trivial⟩

theorem a44386 : GoodAt (mkPar 12 5) tab12 [5, 7, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1109.g44386 ⟨trivial, a44385, trivial⟩

theorem a44387 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1109.g44387 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44388 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1109.g44388 ⟨a44387, trivial⟩

theorem a44389 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1109.g44389 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44390 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block1109.g44390 ⟨a44389, a44388, a44386, trivial, trivial, trivial, trivial, a44381, trivial⟩

theorem a44391 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block1109.g44391 ⟨a44390, a44380, a44372, a44369, trivial, trivial, trivial, a44360, trivial⟩

theorem a44392 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1109.g44392 ⟨a44391, a44355, a44342, trivial, trivial, trivial, a44337, trivial⟩

theorem a44393 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1109.g44393 ⟨a44392, a44318, trivial, trivial, a44287, trivial⟩

theorem a44394 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1109.g44394 ⟨a44393, a44254, trivial⟩

theorem a44395 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1109.g44395 ⟨trivial, trivial, trivial⟩

theorem a44396 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1109.g44396 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44397 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1109.g44397 ⟨a44396, trivial, trivial, trivial, trivial⟩

theorem a44398 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1109.g44398 ⟨a44397, a44395, trivial⟩

theorem a44399 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1109.g44399 ⟨trivial, trivial, trivial, trivial⟩

theorem a44400 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1110.g44400 ⟨trivial, trivial, trivial⟩

theorem a44401 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1110.g44401 ⟨a44400, trivial⟩

theorem a44402 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1110.g44402 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44403 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1110.g44403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44404 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 7 62 Block1110.g44404 ⟨a44403, trivial, trivial, trivial, trivial, trivial, a44402, trivial⟩

theorem a44405 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1110.g44405 ⟨a44404, a44401, trivial, trivial, a44399, trivial⟩

theorem a44406 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1110.g44406 ⟨a44405, a44398, trivial⟩

theorem a44407 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1110.g44407 ⟨trivial, a44406, trivial⟩

theorem a44408 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1110.g44408 ⟨a44407, a44394, trivial⟩

theorem a44409 : GoodAt (mkPar 12 5) tab12 [1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1110.g44409 ⟨a44408, a44167, trivial⟩

theorem a44410 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1110.g44410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44411 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1110.g44411 ⟨a44410, trivial, trivial, trivial, trivial, trivial⟩

theorem a44412 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1110.g44412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44413 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1110.g44413 ⟨a44412, trivial, trivial, a44411, trivial⟩

theorem a44414 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1110.g44414 ⟨trivial, a44413, trivial⟩

theorem a44415 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1110.g44415 ⟨trivial, a44414, trivial⟩

theorem a44416 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1110.g44416 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44417 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1110.g44417 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44418 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1110.g44418 ⟨trivial, a44417, trivial⟩

theorem a44419 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1110.g44419 ⟨trivial, a44418, trivial⟩

theorem a44420 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1110.g44420 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44421 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1110.g44421 ⟨trivial, a44420, trivial⟩

theorem a44422 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block1110.g44422 ⟨trivial, a44421, a44419, trivial, trivial, trivial, trivial, a44416, trivial⟩

theorem a44423 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1110.g44423 ⟨a44422, a44415, trivial, trivial, trivial⟩

theorem a44424 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1110.g44424 ⟨trivial, a44423, trivial⟩

theorem a44425 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1110.g44425 ⟨trivial, trivial, trivial⟩

theorem a44426 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1110.g44426 ⟨trivial, a44425, trivial, trivial, trivial, trivial⟩

theorem a44427 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1110.g44427 ⟨trivial, a44426, trivial⟩

theorem a44428 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1110.g44428 ⟨trivial, a44427, trivial, trivial, trivial, trivial, trivial⟩

theorem a44429 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1110.g44429 ⟨a44428, a44424, trivial, trivial⟩

theorem a44430 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1110.g44430 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44431 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1110.g44431 ⟨trivial, a44430, trivial⟩

theorem a44432 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1110.g44432 ⟨trivial, a44431, trivial, trivial, trivial⟩

theorem a44433 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1110.g44433 ⟨trivial, a44432, trivial⟩

theorem a44434 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1110.g44434 ⟨trivial, a44433, trivial, trivial, trivial⟩

theorem a44435 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1110.g44435 ⟨a44434, a44429, trivial⟩

theorem a44436 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1110.g44436 ⟨a44435, trivial⟩

theorem a44437 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1110.g44437 ⟨a44436, trivial⟩

theorem a44438 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1110.g44438 ⟨a44437, trivial⟩

theorem a44439 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1110.g44439 ⟨a44438, trivial⟩

theorem a44440 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1111.g44440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44441 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1111.g44441 ⟨a44440, trivial, trivial, trivial⟩

theorem a44442 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1111.g44442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44443 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1111.g44443 ⟨trivial, trivial, trivial, a44442, trivial⟩

theorem a44444 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1111.g44444 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44445 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1111.g44445 ⟨trivial, trivial, a44444, trivial⟩

theorem a44446 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1111.g44446 ⟨trivial, a44445, trivial⟩

theorem a44447 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1111.g44447 ⟨trivial, a44446, trivial, trivial, trivial, trivial, trivial, a44443, trivial⟩

theorem a44448 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1111.g44448 ⟨a44447, a44441, trivial, trivial⟩

theorem a44449 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1111.g44449 ⟨trivial, a44448, trivial⟩

theorem a44450 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1111.g44450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44451 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1111.g44451 ⟨trivial, trivial, a44450, trivial⟩

theorem a44452 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1111.g44452 ⟨trivial, a44451, trivial⟩

theorem a44453 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1111.g44453 ⟨trivial, a44452, trivial, trivial, trivial⟩

theorem a44454 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1111.g44454 ⟨trivial, a44453, trivial⟩

theorem a44455 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1111.g44455 ⟨trivial, a44454, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44456 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1111.g44456 ⟨a44455, a44449, trivial, trivial, trivial⟩

theorem a44457 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1111.g44457 ⟨a44456, trivial, trivial⟩

theorem a44458 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1111.g44458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44459 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1111.g44459 ⟨a44458, trivial, trivial, trivial, trivial⟩

theorem a44460 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1111.g44460 ⟨a44459, a44457, trivial⟩

theorem a44461 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1111.g44461 ⟨trivial, trivial, trivial⟩

theorem a44462 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1111.g44462 ⟨trivial, trivial, a44461, trivial⟩

theorem a44463 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1111.g44463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44464 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1111.g44464 ⟨a44463, trivial, trivial, trivial⟩

theorem a44465 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1111.g44465 ⟨trivial, a44464, trivial⟩

theorem a44466 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1111.g44466 ⟨trivial, a44465, trivial, trivial⟩

theorem a44467 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1111.g44467 ⟨trivial, a44466, trivial⟩

theorem a44468 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1111.g44468 ⟨trivial, a44467, trivial⟩

theorem a44469 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1111.g44469 ⟨trivial, trivial, trivial, trivial⟩

theorem a44470 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1111.g44470 ⟨trivial, a44469, trivial⟩

theorem a44471 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1111.g44471 ⟨trivial, a44470, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44472 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1111.g44472 ⟨a44471, a44468, trivial, trivial, a44462, trivial⟩

theorem a44473 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1111.g44473 ⟨a44472, a44460, trivial⟩

theorem a44474 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1111.g44474 ⟨trivial, trivial, trivial, trivial⟩

theorem a44475 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1111.g44475 ⟨a44474, trivial, trivial⟩

theorem a44476 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1111.g44476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44477 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1111.g44477 ⟨a44476, trivial, trivial, trivial⟩

theorem a44478 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1111.g44478 ⟨trivial, trivial, trivial⟩

theorem a44479 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1111.g44479 ⟨trivial, trivial, trivial, trivial, a44478, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
