module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2608
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2609
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2610
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2611
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0207
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0351
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0408
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0495
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0509
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0538
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0569
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0583
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0594
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0612
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0625
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0634
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0642
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0646
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0651

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a104320 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2608.g104320 ⟨trivial, trivial, a104319, trivial, trivial⟩

theorem a104321 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2608.g104321 ⟨trivial, trivial, trivial, trivial⟩

theorem a104322 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2608.g104322 ⟨trivial, a104321, trivial, trivial⟩

theorem a104323 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2608.g104323 ⟨trivial, trivial, trivial, trivial⟩

theorem a104324 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2608.g104324 ⟨trivial, trivial, trivial, trivial⟩

theorem a104325 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2608.g104325 ⟨trivial, trivial, a104324, trivial⟩

theorem a104326 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2608.g104326 ⟨trivial, a104325, trivial⟩

theorem a104327 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2608.g104327 ⟨trivial, a104326, a104323, trivial⟩

theorem a104328 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2608.g104328 ⟨trivial, trivial, trivial, trivial⟩

theorem a104329 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2608.g104329 ⟨trivial, trivial, trivial, trivial⟩

theorem a104330 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2608.g104330 ⟨trivial, a104329, a104328, trivial⟩

theorem a104331 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2608.g104331 ⟨a104330, trivial⟩

theorem a104332 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2608.g104332 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104333 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2608.g104333 ⟨a104332, a104331, a104327, trivial, a104322, trivial⟩

theorem a104334 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2608.g104334 ⟨trivial, trivial, trivial, trivial⟩

theorem a104335 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2608.g104335 ⟨trivial, trivial, trivial, trivial⟩

theorem a104336 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2608.g104336 ⟨trivial, a104335, trivial⟩

theorem a104337 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2608.g104337 ⟨trivial, a104336, trivial, trivial⟩

theorem a104338 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2608.g104338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104339 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2608.g104339 ⟨a104338, a104337, a104334, trivial⟩

theorem a104340 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2608.g104340 ⟨trivial, trivial, trivial, trivial⟩

theorem a104341 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2608.g104341 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104342 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2608.g104342 ⟨trivial, trivial, trivial, trivial⟩

theorem a104343 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2608.g104343 ⟨trivial, a104342, a104341, trivial⟩

theorem a104344 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2608.g104344 ⟨trivial, trivial, trivial, trivial⟩

theorem a104345 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2608.g104345 ⟨trivial, a104344, trivial⟩

theorem a104346 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2608.g104346 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104347 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2608.g104347 ⟨a104346, a104345, a104343, trivial⟩

theorem a104348 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2608.g104348 ⟨trivial, a104347, trivial⟩

theorem a104349 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2608.g104349 ⟨trivial, a104348, a104340, trivial⟩

theorem a104350 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2608.g104350 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104351 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2608.g104351 ⟨trivial, trivial, trivial, trivial⟩

theorem a104352 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2608.g104352 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104353 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2608.g104353 ⟨a104352, a104351, a104350, trivial⟩

theorem a104354 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2608.g104354 ⟨trivial, trivial, trivial, trivial⟩

theorem a104355 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2608.g104355 ⟨trivial, trivial, trivial, trivial⟩

theorem a104356 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2608.g104356 ⟨trivial, a104355, trivial⟩

theorem a104357 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2608.g104357 ⟨trivial, a104356, a104354, trivial⟩

theorem a104358 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2608.g104358 ⟨trivial, trivial, trivial⟩

theorem a104359 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2608.g104359 ⟨trivial, a104358, trivial, trivial, trivial, trivial, trivial⟩

theorem a104360 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2609.g104360 ⟨a104359, a104357, a104353, trivial⟩

theorem a104361 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2609.g104361 ⟨trivial, a104360, trivial⟩

theorem a104362 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2609.g104362 ⟨trivial, trivial, trivial, trivial⟩

theorem a104363 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2609.g104363 ⟨a104362, trivial⟩

theorem a104364 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2609.g104364 ⟨a104363, trivial, trivial⟩

theorem a104365 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2609.g104365 ⟨trivial, a104364, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104366 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2609.g104366 ⟨a104365, a104361, a104349, trivial, a104339, trivial⟩

theorem a104367 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2609.g104367 ⟨trivial, a104366, trivial⟩

theorem a104368 : GoodAt (mkPar 12 5) tab12 [2, 4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2609.g104368 ⟨trivial, trivial, trivial⟩

theorem a104369 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2609.g104369 ⟨a104368, a104367, a104333, trivial⟩

theorem a104370 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2609.g104370 ⟨trivial, trivial, trivial, trivial⟩

theorem a104371 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2609.g104371 ⟨trivial, trivial, trivial, trivial⟩

theorem a104372 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2609.g104372 ⟨trivial, trivial, a104371, trivial⟩

theorem a104373 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2609.g104373 ⟨trivial, a104372, trivial, trivial⟩

theorem a104374 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2609.g104374 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104375 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2609.g104375 ⟨a104374, a104373, a104370, trivial⟩

theorem a104376 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2609.g104376 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104377 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2609.g104377 ⟨trivial, trivial, trivial, trivial⟩

theorem a104378 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2609.g104378 ⟨trivial, trivial, trivial, trivial⟩

theorem a104379 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2609.g104379 ⟨trivial, trivial, trivial, trivial⟩

theorem a104380 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2609.g104380 ⟨trivial, a104379, trivial⟩

theorem a104381 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2609.g104381 ⟨trivial, a104380, a104378, trivial⟩

theorem a104382 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2609.g104382 ⟨trivial, trivial, a104381, trivial⟩

theorem a104383 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block2609.g104383 ⟨trivial, trivial, a104382, a104377, trivial⟩

theorem a104384 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2609.g104384 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104385 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2609.g104385 ⟨trivial, trivial, a104384, trivial⟩

theorem a104386 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2609.g104386 ⟨trivial, trivial, trivial, trivial⟩

theorem a104387 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2609.g104387 ⟨trivial, trivial, trivial, trivial⟩

theorem a104388 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2609.g104388 ⟨trivial, a104387, trivial⟩

theorem a104389 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2609.g104389 ⟨trivial, a104388, a104386, trivial⟩

theorem a104390 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2609.g104390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104391 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2609.g104391 ⟨a104390, a104389, a104385, trivial⟩

theorem a104392 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2609.g104392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104393 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2609.g104393 ⟨trivial, trivial, a104392, trivial⟩

theorem a104394 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2609.g104394 ⟨trivial, trivial, trivial, trivial⟩

theorem a104395 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2609.g104395 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104396 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2609.g104396 ⟨trivial, trivial, a104395, trivial⟩

theorem a104397 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2609.g104397 ⟨trivial, a104396, trivial⟩

theorem a104398 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2609.g104398 ⟨trivial, a104397, a104394, trivial⟩

theorem a104399 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2609.g104399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104400 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2610.g104400 ⟨a104399, a104398, a104393, trivial⟩

theorem a104401 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2610.g104401 ⟨trivial, a104400, trivial⟩

theorem a104402 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2610.g104402 ⟨trivial, a104401, a104391, trivial⟩

theorem a104403 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2610.g104403 ⟨trivial, trivial, trivial⟩

theorem a104404 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2610.g104404 ⟨trivial, a104403, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104405 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2610.g104405 ⟨a104404, a104402, a104383, a104376, a104375, trivial⟩

theorem a104406 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2610.g104406 ⟨trivial, a104405, trivial⟩

theorem a104407 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2610.g104407 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104408 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 7, 6, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2610.g104408 ⟨trivial, trivial, trivial, trivial⟩

theorem a104409 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 7, 6, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2610.g104409 ⟨a104408, trivial⟩

theorem a104410 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 6, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2610.g104410 ⟨a104409, trivial, trivial, trivial, trivial, trivial⟩

theorem a104411 : GoodAt (mkPar 12 5) tab12 [1, 7, 6, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2610.g104411 ⟨a104410, trivial⟩

theorem a104412 : GoodAt (mkPar 12 5) tab12 [7, 6, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2610.g104412 ⟨a104411, trivial, trivial⟩

theorem a104413 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2610.g104413 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104414 : GoodAt (mkPar 12 5) tab12 [8, 6, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2610.g104414 ⟨a104413, trivial⟩

theorem a104415 : GoodAt (mkPar 12 5) tab12 [6, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block2610.g104415 ⟨a104414, a104412, trivial, trivial, trivial, trivial, trivial, trivial, a104407, trivial⟩

theorem a104416 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2610.g104416 ⟨a104415, a104406, a104369, a104320, trivial, trivial, a104314, trivial⟩

theorem a104417 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2610.g104417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104418 : GoodAt (mkPar 12 5) tab12 [1, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2610.g104418 ⟨a104417, trivial⟩

theorem a104419 : GoodAt (mkPar 12 5) tab12 [6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2610.g104419 ⟨a104418, a104416, trivial⟩

theorem a104420 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2610.g104420 ⟨trivial, trivial, trivial, trivial⟩

theorem a104421 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2610.g104421 ⟨a104420, trivial, trivial, trivial, trivial⟩

theorem a104422 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2610.g104422 ⟨trivial, trivial, trivial, trivial⟩

theorem a104423 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2610.g104423 ⟨trivial, trivial, a104422, trivial, trivial⟩

theorem a104424 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 0, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2610.g104424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104425 : GoodAt (mkPar 12 5) tab12 [2, 5, 0, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2610.g104425 ⟨a104424, trivial⟩

theorem a104426 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2610.g104426 ⟨a104425, trivial, trivial, trivial⟩

theorem a104427 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 0, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2610.g104427 ⟨trivial, trivial, trivial, trivial⟩

theorem a104428 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2610.g104428 ⟨a104427, trivial, trivial, trivial, trivial⟩

theorem a104429 : GoodAt (mkPar 12 5) tab12 [6, 0, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2610.g104429 ⟨a104428, trivial⟩

theorem a104430 : GoodAt (mkPar 12 5) tab12 [0, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2610.g104430 ⟨a104429, a104426, a104423, trivial, trivial, trivial, a104421, trivial⟩

theorem a104431 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 9, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2610.g104431 ⟨trivial, trivial, trivial⟩

theorem a104432 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 9, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2610.g104432 ⟨a104431, trivial⟩

theorem a104433 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2610.g104433 ⟨a104432, trivial, trivial, trivial, trivial, trivial⟩

theorem a104434 : GoodAt (mkPar 12 5) tab12 [4, 0, 9, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2610.g104434 ⟨trivial, trivial, trivial, trivial⟩

theorem a104435 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 0, 9, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2610.g104435 ⟨trivial, trivial, trivial, trivial⟩

theorem a104436 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 9, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2610.g104436 ⟨trivial, a104435, trivial, trivial, trivial, trivial⟩

theorem a104437 : GoodAt (mkPar 12 5) tab12 [6, 0, 9, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2610.g104437 ⟨a104436, trivial⟩

theorem a104438 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 46 Block2610.g104438 ⟨a104437, trivial, a104434, trivial, trivial, trivial, a104433, trivial⟩

theorem a104439 : GoodAt (mkPar 12 5) tab12 [9, 7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2610.g104439 ⟨a104438, trivial⟩

theorem a104440 : GoodAt (mkPar 12 5) tab12 [7, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 510 Block2611.g104440 ⟨a104439, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a104430, trivial⟩

theorem a104441 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2611.g104441 ⟨a104440, a104419, a104273, a104263, trivial, trivial, trivial, a104258, trivial⟩

theorem a104442 : GoodAt (mkPar 12 5) tab12 [7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2611.g104442 ⟨a104441, trivial⟩

theorem a104443 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2611.g104443 ⟨a104442, a104170, trivial, trivial, trivial, trivial, trivial, a103439, trivial⟩

theorem a104444 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 28 Block2611.g104444 ⟨a104443, a102729, a101572, trivial, trivial, trivial, a100034, a100031, trivial⟩

theorem a104445 : GoodAt (mkPar 12 5) tab12 [6, 4, 1] :=
  good_split _ _ 300 _ 8 8 Block2611.g104445 ⟨a104444, a97968, a95123, a93423, trivial, a91152, a91148, a91143, trivial⟩

theorem a104446 : GoodAt (mkPar 12 5) tab12 [4, 1] :=
  good_split _ _ 300 _ 7 0 Block2611.g104446 ⟨a104445, a86239, a81506, a79358, a79339, a79332, a79317, trivial⟩

theorem a104447 : GoodAt (mkPar 12 5) tab12 [1] :=
  good_split _ _ 300 _ 5 0 Block2611.g104447 ⟨a104446, a65325, a56266, a56243, a56221, trivial⟩

theorem a104448 : GoodAt (mkPar 12 5) tab12 [] :=
  good_split _ _ 300 _ 2 0 Block2611.g104448 ⟨a104447, a33138, trivial⟩

/-- Every reachable leaf from this cycle matches a signed map. -/
theorem census : Good (mkPar 12 5) tab12 (root (mkPar 12 5)) :=
  good_root _ _ a104448

end LinePackings.Census.PackedDisk.Order12.Cycle5
