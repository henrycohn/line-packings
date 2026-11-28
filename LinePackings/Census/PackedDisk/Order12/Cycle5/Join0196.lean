module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0784
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0785
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0786
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0787
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0195

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a31360 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0784.g31360 ⟨trivial, trivial, trivial⟩

theorem a31361 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0784.g31361 ⟨trivial, trivial, trivial⟩

theorem a31362 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0784.g31362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31363 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0784.g31363 ⟨trivial, a31362, trivial⟩

theorem a31364 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0784.g31364 ⟨trivial, trivial, a31363, trivial⟩

theorem a31365 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0784.g31365 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a31364, trivial⟩

theorem a31366 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 4 Block0784.g31366 ⟨a31365, trivial, a31361, a31360, trivial⟩

theorem a31367 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0784.g31367 ⟨trivial, trivial, trivial⟩

theorem a31368 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0784.g31368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31369 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0784.g31369 ⟨a31368, a31367, trivial, trivial, trivial⟩

theorem a31370 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0784.g31370 ⟨trivial, a31369, trivial⟩

theorem a31371 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0784.g31371 ⟨trivial, a31370, trivial⟩

theorem a31372 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0784.g31372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31373 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0784.g31373 ⟨a31372, trivial, trivial, trivial⟩

theorem a31374 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0784.g31374 ⟨a31373, trivial⟩

theorem a31375 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0784.g31375 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31376 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0784.g31376 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31377 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0784.g31377 ⟨trivial, a31376, trivial⟩

theorem a31378 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0784.g31378 ⟨trivial, a31377, trivial⟩

theorem a31379 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0784.g31379 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31380 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0784.g31380 ⟨a31379, trivial⟩

theorem a31381 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 158 Block0784.g31381 ⟨trivial, a31380, a31378, trivial, trivial, trivial, trivial, a31375, trivial⟩

theorem a31382 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0784.g31382 ⟨a31381, a31374, a31371, trivial, trivial, trivial, a31366, trivial⟩

theorem a31383 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0784.g31383 ⟨a31382, a31359, trivial, trivial⟩

theorem a31384 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0784.g31384 ⟨trivial, trivial, trivial⟩

theorem a31385 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0784.g31385 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31386 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0784.g31386 ⟨a31385, trivial, trivial, trivial, a31384, trivial⟩

theorem a31387 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0784.g31387 ⟨a31386, trivial, trivial, trivial⟩

theorem a31388 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0784.g31388 ⟨trivial, trivial, trivial⟩

theorem a31389 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0784.g31389 ⟨trivial, a31388, trivial⟩

theorem a31390 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0784.g31390 ⟨trivial, trivial, trivial⟩

theorem a31391 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0784.g31391 ⟨trivial, trivial, trivial⟩

theorem a31392 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0784.g31392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31393 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0784.g31393 ⟨a31392, a31391, trivial, a31390, trivial⟩

theorem a31394 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0784.g31394 ⟨trivial, trivial, trivial⟩

theorem a31395 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0784.g31395 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31396 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0784.g31396 ⟨trivial, a31395, trivial⟩

theorem a31397 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0784.g31397 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31398 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0784.g31398 ⟨trivial, trivial, trivial, trivial, trivial, a31397, trivial⟩

theorem a31399 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0784.g31399 ⟨a31398, a31396, a31394, trivial, trivial, a31393, trivial⟩

theorem a31400 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0785.g31400 ⟨a31399, a31389, a31387, trivial⟩

theorem a31401 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0785.g31401 ⟨trivial, trivial, trivial, trivial⟩

theorem a31402 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0785.g31402 ⟨trivial, a31401, trivial⟩

theorem a31403 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0785.g31403 ⟨a31402, a31400, trivial⟩

theorem a31404 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0785.g31404 ⟨trivial, trivial, trivial, trivial⟩

theorem a31405 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0785.g31405 ⟨trivial, trivial, trivial, trivial⟩

theorem a31406 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0785.g31406 ⟨trivial, a31405, trivial⟩

theorem a31407 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0785.g31407 ⟨trivial, a31406, a31404, trivial⟩

theorem a31408 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0785.g31408 ⟨a31407, a31403, trivial⟩

theorem a31409 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0785.g31409 ⟨trivial, trivial, trivial⟩

theorem a31410 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0785.g31410 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31411 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0785.g31411 ⟨trivial, a31410, trivial⟩

theorem a31412 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0785.g31412 ⟨trivial, trivial, trivial, trivial, trivial, a31411, trivial⟩

theorem a31413 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0785.g31413 ⟨a31412, a31409, trivial, trivial⟩

theorem a31414 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0785.g31414 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31415 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0785.g31415 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31416 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0785.g31416 ⟨a31415, a31414, trivial⟩

theorem a31417 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0785.g31417 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31418 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0785.g31418 ⟨trivial, a31417, trivial⟩

theorem a31419 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0785.g31419 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31420 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0785.g31420 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31421 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0785.g31421 ⟨trivial, a31420, trivial⟩

theorem a31422 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0785.g31422 ⟨trivial, a31421, trivial⟩

theorem a31423 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0785.g31423 ⟨trivial, a31422, a31419, a31418, trivial⟩

theorem a31424 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0785.g31424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31425 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0785.g31425 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31426 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0785.g31426 ⟨trivial, a31425, trivial⟩

theorem a31427 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0785.g31427 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31428 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0785.g31428 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a31427, trivial⟩

theorem a31429 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0785.g31429 ⟨a31428, a31426, trivial, a31424, trivial, trivial, trivial, a31423, trivial⟩

theorem a31430 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 4 Block0785.g31430 ⟨a31429, trivial, a31416, a31413, trivial⟩

theorem a31431 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0785.g31431 ⟨trivial, trivial, trivial⟩

theorem a31432 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0785.g31432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31433 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0785.g31433 ⟨a31432, trivial, trivial, trivial, trivial⟩

theorem a31434 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0785.g31434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31435 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0785.g31435 ⟨a31434, trivial, trivial, trivial, trivial⟩

theorem a31436 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0785.g31436 ⟨trivial, a31435, trivial⟩

theorem a31437 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0785.g31437 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31438 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0785.g31438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31437, trivial⟩

theorem a31439 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0785.g31439 ⟨a31438, a31436, trivial, a31433, trivial⟩

theorem a31440 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0786.g31440 ⟨trivial, a31439, trivial⟩

theorem a31441 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0786.g31441 ⟨trivial, trivial, trivial, trivial⟩

theorem a31442 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0786.g31442 ⟨a31441, a31440, trivial⟩

theorem a31443 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0786.g31443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31444 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0786.g31444 ⟨a31443, trivial, trivial, trivial⟩

theorem a31445 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0786.g31445 ⟨trivial, trivial, trivial, trivial⟩

theorem a31446 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0786.g31446 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31447 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0786.g31447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31448 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0786.g31448 ⟨trivial, a31447, trivial⟩

theorem a31449 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0786.g31449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31450 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0786.g31450 ⟨a31449, a31448, trivial, trivial, trivial, trivial, a31446, trivial⟩

theorem a31451 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0786.g31451 ⟨a31450, a31445, a31444, trivial⟩

theorem a31452 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0786.g31452 ⟨trivial, a31451, trivial⟩

theorem a31453 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0786.g31453 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31454 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0786.g31454 ⟨trivial, trivial, trivial, trivial⟩

theorem a31455 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0786.g31455 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31456 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0786.g31456 ⟨trivial, a31455, trivial⟩

theorem a31457 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0786.g31457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31458 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 4 Block0786.g31458 ⟨a31457, a31456, trivial, a31454, a31453, trivial⟩

theorem a31459 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0786.g31459 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31460 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0786.g31460 ⟨trivial, a31459, trivial⟩

theorem a31461 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0786.g31461 ⟨trivial, a31460, trivial⟩

theorem a31462 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0786.g31462 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31463 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0786.g31463 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31464 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0786.g31464 ⟨trivial, a31463, trivial⟩

theorem a31465 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0786.g31465 ⟨trivial, a31464, trivial, a31462, trivial⟩

theorem a31466 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0786.g31466 ⟨trivial, a31465, trivial⟩

theorem a31467 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0786.g31467 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31468 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0786.g31468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31467, trivial⟩

theorem a31469 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0786.g31469 ⟨a31468, a31466, a31461, trivial, trivial, trivial, trivial, a31458, trivial⟩

theorem a31470 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0786.g31470 ⟨a31469, a31452, a31442, a31431, trivial, trivial, a31430, trivial⟩

theorem a31471 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0786.g31471 ⟨a31470, a31408, trivial, trivial⟩

theorem a31472 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0786.g31472 ⟨trivial, trivial, trivial, trivial⟩

theorem a31473 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0786.g31473 ⟨trivial, a31472, trivial⟩

theorem a31474 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0786.g31474 ⟨trivial, a31473, trivial⟩

theorem a31475 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0786.g31475 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31476 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0786.g31476 ⟨a31475, a31474, trivial, trivial⟩

theorem a31477 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0786.g31477 ⟨trivial, a31476, trivial⟩

theorem a31478 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0786.g31478 ⟨a31477, a31471, trivial⟩

theorem a31479 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0786.g31479 ⟨trivial, trivial, trivial, trivial⟩

theorem a31480 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0787.g31480 ⟨trivial, a31479, trivial⟩

theorem a31481 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0787.g31481 ⟨trivial, a31480, trivial⟩

theorem a31482 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0787.g31482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31483 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0787.g31483 ⟨a31482, a31481, trivial, trivial⟩

theorem a31484 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0787.g31484 ⟨trivial, trivial, trivial, trivial⟩

theorem a31485 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0787.g31485 ⟨trivial, a31484, trivial⟩

theorem a31486 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0787.g31486 ⟨trivial, a31485, trivial⟩

theorem a31487 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0787.g31487 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31488 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0787.g31488 ⟨a31487, a31486, trivial, trivial⟩

theorem a31489 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0787.g31489 ⟨trivial, a31488, trivial⟩

theorem a31490 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0787.g31490 ⟨trivial, a31489, a31483, trivial⟩

theorem a31491 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0787.g31491 ⟨a31490, a31478, a31383, trivial⟩

theorem a31492 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0787.g31492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31493 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0787.g31493 ⟨a31492, trivial, trivial, trivial⟩

theorem a31494 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0787.g31494 ⟨trivial, trivial, trivial, trivial⟩

theorem a31495 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0787.g31495 ⟨trivial, a31494, trivial⟩

theorem a31496 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0787.g31496 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31497 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0787.g31497 ⟨a31496, a31495, trivial, trivial, a31493, trivial⟩

theorem a31498 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0787.g31498 ⟨trivial, trivial, trivial, trivial⟩

theorem a31499 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0787.g31499 ⟨trivial, a31498, trivial⟩

theorem a31500 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0787.g31500 ⟨trivial, trivial, trivial, trivial⟩

theorem a31501 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0787.g31501 ⟨trivial, trivial, trivial, trivial, trivial, a31500, trivial⟩

theorem a31502 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0787.g31502 ⟨a31501, a31499, a31497, trivial⟩

theorem a31503 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0787.g31503 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31504 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0787.g31504 ⟨trivial, a31503, trivial⟩

theorem a31505 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0787.g31505 ⟨trivial, a31504, trivial, trivial⟩

theorem a31506 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0787.g31506 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31507 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0787.g31507 ⟨trivial, a31506, trivial⟩

theorem a31508 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0787.g31508 ⟨trivial, a31507, trivial⟩

theorem a31509 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0787.g31509 ⟨trivial, trivial, a31508, trivial⟩

theorem a31510 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0787.g31510 ⟨trivial, trivial, trivial, trivial, a31509, trivial⟩

theorem a31511 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0787.g31511 ⟨trivial, a31510, trivial⟩

theorem a31512 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0787.g31512 ⟨trivial, trivial, trivial, trivial⟩

theorem a31513 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0787.g31513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31512, trivial⟩

theorem a31514 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 4 Block0787.g31514 ⟨a31513, trivial, a31511, a31505, trivial⟩

theorem a31515 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0787.g31515 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31516 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0787.g31516 ⟨trivial, trivial, trivial, trivial, a31515, trivial⟩

theorem a31517 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0787.g31517 ⟨trivial, trivial, trivial, a31516, trivial⟩

theorem a31518 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0787.g31518 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31519 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0787.g31519 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
