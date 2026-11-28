module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2308
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2309
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2310
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2311
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0574
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0575
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0576

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a92320 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2308.g92320 ⟨trivial, a92319, trivial⟩

theorem a92321 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2308.g92321 ⟨trivial, trivial, a92320, trivial⟩

theorem a92322 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2308.g92322 ⟨trivial, trivial, trivial⟩

theorem a92323 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2308.g92323 ⟨trivial, trivial, trivial⟩

theorem a92324 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2308.g92324 ⟨trivial, a92323, trivial⟩

theorem a92325 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2308.g92325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92326 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2308.g92326 ⟨a92325, a92324, trivial, a92322, trivial, trivial, a92321, trivial⟩

theorem a92327 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2308.g92327 ⟨a92326, a92317, trivial, trivial⟩

theorem a92328 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2308.g92328 ⟨trivial, a92327, trivial⟩

theorem a92329 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2308.g92329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92330 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2308.g92330 ⟨trivial, a92329, trivial⟩

theorem a92331 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2308.g92331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92332 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2308.g92332 ⟨a92331, trivial, a92330, trivial, trivial⟩

theorem a92333 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2308.g92333 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92334 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2308.g92334 ⟨trivial, trivial, trivial, a92333, trivial⟩

theorem a92335 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2308.g92335 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92336 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2308.g92336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92337 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2308.g92337 ⟨trivial, trivial, a92336, trivial⟩

theorem a92338 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2308.g92338 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92339 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2308.g92339 ⟨trivial, a92338, trivial⟩

theorem a92340 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2308.g92340 ⟨trivial, a92339, trivial⟩

theorem a92341 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2308.g92341 ⟨trivial, a92340, trivial⟩

theorem a92342 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2308.g92342 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92343 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2308.g92343 ⟨a92342, a92341, a92337, trivial, trivial⟩

theorem a92344 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2308.g92344 ⟨trivial, a92343, trivial⟩

theorem a92345 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2308.g92345 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92346 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1022 Block2308.g92346 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92345, trivial⟩

theorem a92347 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block2308.g92347 ⟨a92346, a92344, trivial, a92335, a92334, trivial, trivial, trivial, a92332, trivial⟩

theorem a92348 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2308.g92348 ⟨a92347, a92328, a92310, trivial, trivial⟩

theorem a92349 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2308.g92349 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92350 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2308.g92350 ⟨a92349, trivial⟩

theorem a92351 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2308.g92351 ⟨a92350, trivial⟩

theorem a92352 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2308.g92352 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92353 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2308.g92353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92354 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2308.g92354 ⟨a92353, trivial⟩

theorem a92355 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2308.g92355 ⟨trivial, a92354, a92352, trivial⟩

theorem a92356 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2308.g92356 ⟨a92355, a92351, trivial⟩

theorem a92357 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2308.g92357 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92358 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2308.g92358 ⟨trivial, trivial, trivial, a92357, trivial⟩

theorem a92359 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2308.g92359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92360 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2309.g92360 ⟨a92359, trivial, trivial, trivial⟩

theorem a92361 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2309.g92361 ⟨trivial, trivial, a92360, trivial⟩

theorem a92362 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2309.g92362 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92363 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2309.g92363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92364 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2309.g92364 ⟨a92363, trivial, a92362, trivial⟩

theorem a92365 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2309.g92365 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92366 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2309.g92366 ⟨trivial, trivial, trivial, trivial, a92365, trivial⟩

theorem a92367 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2309.g92367 ⟨trivial, a92366, trivial⟩

theorem a92368 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2309.g92368 ⟨trivial, trivial, a92367, trivial⟩

theorem a92369 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2309.g92369 ⟨trivial, trivial, trivial, trivial⟩

theorem a92370 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2309.g92370 ⟨trivial, trivial, trivial, trivial⟩

theorem a92371 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2309.g92371 ⟨trivial, trivial, trivial, trivial⟩

theorem a92372 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2309.g92372 ⟨trivial, a92371, trivial⟩

theorem a92373 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2309.g92373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92374 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 22 Block2309.g92374 ⟨a92373, a92372, a92370, trivial, a92369, trivial, trivial, a92368, trivial⟩

theorem a92375 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2309.g92375 ⟨a92374, trivial, a92364, trivial, trivial⟩

theorem a92376 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2309.g92376 ⟨trivial, a92375, trivial⟩

theorem a92377 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2309.g92377 ⟨trivial, trivial, trivial, trivial⟩

theorem a92378 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2309.g92378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92379 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 13 Block2309.g92379 ⟨a92378, trivial, trivial, a92377, trivial, trivial⟩

theorem a92380 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2309.g92380 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92381 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2309.g92381 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92382 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2309.g92382 ⟨trivial, trivial, a92381, trivial⟩

theorem a92383 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2309.g92383 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92384 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2309.g92384 ⟨trivial, trivial, trivial⟩

theorem a92385 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2309.g92385 ⟨trivial, trivial, a92384, trivial⟩

theorem a92386 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2309.g92386 ⟨trivial, a92385, trivial⟩

theorem a92387 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2309.g92387 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92388 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2309.g92388 ⟨a92387, a92386, trivial, a92383, trivial, trivial⟩

theorem a92389 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2309.g92389 ⟨trivial, a92388, trivial⟩

theorem a92390 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2309.g92390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92391 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 46 Block2309.g92391 ⟨a92390, a92389, a92382, trivial, a92380, trivial, trivial, trivial, a92379, trivial⟩

theorem a92392 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2309.g92392 ⟨a92391, a92376, a92361, a92358, trivial, trivial⟩

theorem a92393 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2309.g92393 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92394 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2309.g92394 ⟨trivial, a92393, trivial⟩

theorem a92395 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2309.g92395 ⟨a92394, a92392, trivial⟩

theorem a92396 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2309.g92396 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92397 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2309.g92397 ⟨trivial, trivial, trivial, trivial⟩

theorem a92398 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2309.g92398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92399 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2309.g92399 ⟨a92398, trivial, a92397, trivial, trivial⟩

theorem a92400 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2310.g92400 ⟨trivial, a92399, trivial⟩

theorem a92401 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2310.g92401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92402 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2310.g92402 ⟨a92401, a92400, trivial, a92396, trivial, trivial⟩

theorem a92403 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2310.g92403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92404 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2310.g92404 ⟨a92403, trivial, trivial, trivial, trivial, trivial⟩

theorem a92405 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2310.g92405 ⟨trivial, a92404, trivial⟩

theorem a92406 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2310.g92406 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92407 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2310.g92407 ⟨a92406, a92405, trivial, trivial, trivial, trivial, trivial⟩

theorem a92408 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2310.g92408 ⟨trivial, a92407, trivial⟩

theorem a92409 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2310.g92409 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92410 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2310.g92410 ⟨a92409, a92408, trivial, trivial, trivial, trivial, a92402, trivial⟩

theorem a92411 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2310.g92411 ⟨a92410, a92395, a92356, trivial, trivial, trivial, a92348, trivial⟩

theorem a92412 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2310.g92412 ⟨a92411, a92304, a92067, trivial, trivial, a92047, trivial⟩

theorem a92413 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2310.g92413 ⟨a92412, a91849, trivial, trivial⟩

theorem a92414 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2310.g92414 ⟨trivial, trivial, trivial, trivial⟩

theorem a92415 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2310.g92415 ⟨trivial, a92414, trivial⟩

theorem a92416 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2310.g92416 ⟨a92415, trivial⟩

theorem a92417 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2310.g92417 ⟨trivial, trivial, trivial, trivial⟩

theorem a92418 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2310.g92418 ⟨trivial, trivial, trivial, trivial⟩

theorem a92419 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2310.g92419 ⟨trivial, a92418, trivial⟩

theorem a92420 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2310.g92420 ⟨trivial, a92419, a92417, trivial⟩

theorem a92421 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2310.g92421 ⟨a92420, a92416, trivial⟩

theorem a92422 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2310.g92422 ⟨trivial, trivial, trivial⟩

theorem a92423 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2310.g92423 ⟨trivial, trivial, trivial⟩

theorem a92424 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2310.g92424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92425 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2310.g92425 ⟨a92424, trivial, a92423, trivial⟩

theorem a92426 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2310.g92426 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92427 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2310.g92427 ⟨trivial, trivial, trivial, trivial, trivial, a92426, trivial⟩

theorem a92428 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2310.g92428 ⟨a92427, trivial, trivial, trivial, trivial, a92425, trivial⟩

theorem a92429 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2310.g92429 ⟨a92428, a92422, trivial, trivial⟩

theorem a92430 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2310.g92430 ⟨trivial, a92429, trivial⟩

theorem a92431 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2310.g92431 ⟨trivial, trivial, trivial, trivial⟩

theorem a92432 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2310.g92432 ⟨a92431, a92430, trivial⟩

theorem a92433 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2310.g92433 ⟨trivial, trivial, trivial⟩

theorem a92434 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2310.g92434 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92435 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2310.g92435 ⟨trivial, a92434, trivial⟩

theorem a92436 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2310.g92436 ⟨trivial, trivial, a92435, trivial⟩

theorem a92437 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2310.g92437 ⟨trivial, trivial, trivial, trivial⟩

theorem a92438 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2310.g92438 ⟨trivial, a92437, trivial⟩

theorem a92439 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2310.g92439 ⟨trivial, a92438, trivial, trivial, trivial, trivial, trivial, a92436, trivial⟩

theorem a92440 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2311.g92440 ⟨a92439, trivial, a92433, trivial, trivial⟩

theorem a92441 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2311.g92441 ⟨trivial, trivial, trivial⟩

theorem a92442 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2311.g92442 ⟨trivial, a92441, trivial⟩

theorem a92443 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2311.g92443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92444 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2311.g92444 ⟨a92443, a92442, trivial, trivial, trivial⟩

theorem a92445 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2311.g92445 ⟨trivial, a92444, trivial⟩

theorem a92446 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2311.g92446 ⟨trivial, a92445, trivial⟩

theorem a92447 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2311.g92447 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92448 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2311.g92448 ⟨a92447, trivial, trivial, trivial⟩

theorem a92449 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2311.g92449 ⟨a92448, trivial⟩

theorem a92450 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2311.g92450 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92451 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2311.g92451 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92450, trivial⟩

theorem a92452 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2311.g92452 ⟨a92451, a92449, a92446, trivial, trivial, trivial, a92440, trivial⟩

theorem a92453 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2311.g92453 ⟨a92452, a92432, trivial, trivial⟩

theorem a92454 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2311.g92454 ⟨trivial, trivial, trivial, trivial⟩

theorem a92455 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2311.g92455 ⟨trivial, a92454, trivial⟩

theorem a92456 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2311.g92456 ⟨a92455, a92453, trivial⟩

theorem a92457 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2311.g92457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92458 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2311.g92458 ⟨a92457, trivial, trivial, trivial⟩

theorem a92459 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2311.g92459 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92460 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2311.g92460 ⟨a92459, trivial, trivial, trivial⟩

theorem a92461 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2311.g92461 ⟨trivial, a92460, trivial⟩

theorem a92462 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2311.g92462 ⟨trivial, a92461, trivial, a92458, trivial⟩

theorem a92463 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2311.g92463 ⟨a92462, a92456, a92421, trivial⟩

theorem a92464 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2311.g92464 ⟨trivial, trivial, trivial⟩

theorem a92465 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2311.g92465 ⟨trivial, a92464, trivial⟩

theorem a92466 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2311.g92466 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92467 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2311.g92467 ⟨trivial, a92466, trivial⟩

theorem a92468 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2311.g92468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92469 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2311.g92469 ⟨a92468, trivial, a92467, trivial⟩

theorem a92470 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2311.g92470 ⟨trivial, trivial, trivial⟩

theorem a92471 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2311.g92471 ⟨trivial, a92470, trivial⟩

theorem a92472 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2311.g92472 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92473 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2311.g92473 ⟨trivial, trivial, trivial, trivial, trivial, a92472, trivial⟩

theorem a92474 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2311.g92474 ⟨a92473, a92471, trivial, trivial, trivial, a92469, trivial⟩

theorem a92475 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2311.g92475 ⟨a92474, a92465, trivial, trivial⟩

theorem a92476 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2311.g92476 ⟨trivial, trivial, trivial⟩

theorem a92477 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2311.g92477 ⟨trivial, trivial, trivial⟩

theorem a92478 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2311.g92478 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92479 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2311.g92479 ⟨a92478, trivial, a92477, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
