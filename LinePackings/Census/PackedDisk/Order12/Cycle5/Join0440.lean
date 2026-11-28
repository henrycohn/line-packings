module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1760
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1761
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1762
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1763
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0416
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0426
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0430
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0435
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0436
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0439

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a70400 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1760.g70400 ⟨a70399, a70389, a70383, a70375, trivial⟩

theorem a70401 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1760.g70401 ⟨trivial, a70400, trivial⟩

theorem a70402 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1760.g70402 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70403 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1760.g70403 ⟨trivial, trivial, trivial, trivial⟩

theorem a70404 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1760.g70404 ⟨trivial, trivial, trivial, trivial⟩

theorem a70405 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1760.g70405 ⟨trivial, a70404, trivial⟩

theorem a70406 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1760.g70406 ⟨trivial, a70405, trivial, trivial, a70403, trivial⟩

theorem a70407 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1760.g70407 ⟨trivial, a70406, trivial⟩

theorem a70408 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1760.g70408 ⟨trivial, a70407, trivial, trivial, trivial, trivial, trivial, a70402, trivial⟩

theorem a70409 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block1760.g70409 ⟨a70408, a70401, a70363, a70357, a70356, trivial⟩

theorem a70410 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1760.g70410 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70411 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1760.g70411 ⟨a70410, trivial⟩

theorem a70412 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1760.g70412 ⟨a70411, a70409, trivial⟩

theorem a70413 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1760.g70413 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70414 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1760.g70414 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70415 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1760.g70415 ⟨trivial, a70414, trivial⟩

theorem a70416 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1760.g70416 ⟨trivial, a70415, trivial, trivial, a70413, trivial⟩

theorem a70417 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1760.g70417 ⟨trivial, trivial, trivial, trivial⟩

theorem a70418 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1760.g70418 ⟨trivial, a70417, trivial⟩

theorem a70419 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1760.g70419 ⟨trivial, a70418, trivial, trivial, trivial⟩

theorem a70420 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1760.g70420 ⟨trivial, trivial, trivial, trivial⟩

theorem a70421 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1760.g70421 ⟨trivial, trivial, trivial, trivial⟩

theorem a70422 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1760.g70422 ⟨trivial, a70421, trivial⟩

theorem a70423 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1760.g70423 ⟨trivial, a70422, trivial, trivial⟩

theorem a70424 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1760.g70424 ⟨trivial, trivial, trivial, trivial⟩

theorem a70425 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1760.g70425 ⟨trivial, a70424, trivial⟩

theorem a70426 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block1760.g70426 ⟨trivial, a70425, a70423, a70420, trivial⟩

theorem a70427 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1760.g70427 ⟨trivial, a70426, trivial⟩

theorem a70428 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1760.g70428 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70429 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1760.g70429 ⟨a70428, a70427, trivial, trivial, a70419, trivial⟩

theorem a70430 : GoodAt (mkPar 12 5) tab12 [5, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1760.g70430 ⟨a70429, trivial⟩

theorem a70431 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1760.g70431 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70432 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1760.g70432 ⟨a70431, trivial, trivial, trivial⟩

theorem a70433 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1760.g70433 ⟨trivial, trivial, trivial⟩

theorem a70434 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1760.g70434 ⟨trivial, a70433, trivial, trivial⟩

theorem a70435 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1760.g70435 ⟨trivial, a70434, trivial⟩

theorem a70436 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1760.g70436 ⟨trivial, a70435, trivial, trivial⟩

theorem a70437 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1760.g70437 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70438 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1760.g70438 ⟨a70437, a70436, a70432, trivial⟩

theorem a70439 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1760.g70439 ⟨trivial, a70438, trivial⟩

theorem a70440 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1761.g70440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70441 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1761.g70441 ⟨a70440, a70439, trivial, trivial, trivial, trivial⟩

theorem a70442 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1761.g70442 ⟨trivial, trivial, trivial, trivial⟩

theorem a70443 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1761.g70443 ⟨trivial, trivial, trivial⟩

theorem a70444 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1761.g70444 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70445 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1761.g70445 ⟨a70444, a70443, trivial, trivial⟩

theorem a70446 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1761.g70446 ⟨trivial, trivial, trivial, trivial⟩

theorem a70447 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1761.g70447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70448 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1761.g70448 ⟨trivial, a70447, trivial⟩

theorem a70449 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1761.g70449 ⟨trivial, a70448, trivial⟩

theorem a70450 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1761.g70450 ⟨trivial, a70449, trivial, trivial⟩

theorem a70451 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1761.g70451 ⟨trivial, a70450, trivial⟩

theorem a70452 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1761.g70452 ⟨trivial, a70451, a70446, trivial⟩

theorem a70453 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1761.g70453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70454 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1761.g70454 ⟨a70453, a70452, a70445, trivial⟩

theorem a70455 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1761.g70455 ⟨trivial, trivial, trivial, trivial⟩

theorem a70456 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1761.g70456 ⟨trivial, trivial, a70455, trivial⟩

theorem a70457 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1761.g70457 ⟨trivial, trivial, trivial, trivial⟩

theorem a70458 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1761.g70458 ⟨trivial, a70457, trivial, trivial⟩

theorem a70459 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1761.g70459 ⟨trivial, trivial, trivial, trivial⟩

theorem a70460 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1761.g70460 ⟨trivial, a70459, trivial⟩

theorem a70461 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1761.g70461 ⟨trivial, a70460, a70458, trivial⟩

theorem a70462 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1761.g70462 ⟨trivial, a70461, trivial⟩

theorem a70463 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1761.g70463 ⟨trivial, a70462, a70456, trivial⟩

theorem a70464 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1761.g70464 ⟨trivial, trivial, trivial, trivial⟩

theorem a70465 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1761.g70465 ⟨trivial, trivial, trivial, trivial⟩

theorem a70466 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1761.g70466 ⟨trivial, a70465, trivial⟩

theorem a70467 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1761.g70467 ⟨trivial, a70466, trivial, trivial⟩

theorem a70468 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1761.g70468 ⟨trivial, a70467, a70464, trivial⟩

theorem a70469 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1761.g70469 ⟨trivial, a70468, trivial⟩

theorem a70470 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1761.g70470 ⟨trivial, trivial, trivial⟩

theorem a70471 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1761.g70471 ⟨trivial, a70470, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70472 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block1761.g70472 ⟨a70471, a70469, a70463, trivial, a70454, trivial⟩

theorem a70473 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1761.g70473 ⟨trivial, a70472, trivial⟩

theorem a70474 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1761.g70474 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70475 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1761.g70475 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70476 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1761.g70476 ⟨a70475, trivial⟩

theorem a70477 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block1761.g70477 ⟨a70476, trivial, trivial, trivial, trivial, trivial, trivial, a70474, trivial⟩

theorem a70478 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1761.g70478 ⟨a70477, a70473, a70442, trivial, trivial, a70441, trivial⟩

theorem a70479 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1761.g70479 ⟨a70478, trivial⟩

theorem a70480 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1762.g70480 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70481 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1762.g70481 ⟨a70480, trivial⟩

theorem a70482 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1762.g70482 ⟨a70481, trivial, trivial, trivial, trivial, trivial⟩

theorem a70483 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1762.g70483 ⟨a70482, trivial⟩

theorem a70484 : GoodAt (mkPar 12 5) tab12 [7, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1762.g70484 ⟨a70483, a70479, a70430, trivial, trivial, trivial, trivial, a70416, trivial⟩

theorem a70485 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block1762.g70485 ⟨a70484, a70412, a70332, a70315, a70312, trivial, trivial, a70296, trivial⟩

theorem a70486 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1762.g70486 ⟨a70485, a70257, a69913, a69873, trivial, trivial, a69866, trivial⟩

theorem a70487 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1762.g70487 ⟨a70486, a69717, a68898, trivial, trivial, a68839, trivial⟩

theorem a70488 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1762.g70488 ⟨a70487, a68315, a66634, trivial⟩

theorem a70489 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1762.g70489 ⟨trivial, trivial, trivial, trivial⟩

theorem a70490 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1762.g70490 ⟨trivial, a70489, trivial⟩

theorem a70491 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1762.g70491 ⟨trivial, a70490, trivial⟩

theorem a70492 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1762.g70492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70493 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1762.g70493 ⟨a70492, a70491, trivial, trivial⟩

theorem a70494 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1762.g70494 ⟨trivial, a70493, trivial⟩

theorem a70495 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1762.g70495 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70496 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1762.g70496 ⟨trivial, a70495, trivial⟩

theorem a70497 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1762.g70497 ⟨trivial, a70496, trivial, trivial, trivial, trivial⟩

theorem a70498 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1762.g70498 ⟨a70497, a70494, trivial, trivial⟩

theorem a70499 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1762.g70499 ⟨trivial, a70498, trivial⟩

theorem a70500 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1762.g70500 ⟨a70499, trivial⟩

theorem a70501 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1762.g70501 ⟨a70500, trivial⟩

theorem a70502 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1762.g70502 ⟨a70501, trivial⟩

theorem a70503 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1762.g70503 ⟨a70502, trivial⟩

theorem a70504 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1762.g70504 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70505 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1762.g70505 ⟨a70504, trivial, trivial⟩

theorem a70506 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1762.g70506 ⟨trivial, trivial, trivial, trivial⟩

theorem a70507 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1762.g70507 ⟨trivial, trivial, trivial, trivial⟩

theorem a70508 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1762.g70508 ⟨trivial, a70507, trivial⟩

theorem a70509 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1762.g70509 ⟨trivial, a70508, trivial, trivial⟩

theorem a70510 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1762.g70510 ⟨trivial, trivial, trivial, trivial⟩

theorem a70511 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1762.g70511 ⟨trivial, a70510, trivial⟩

theorem a70512 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1762.g70512 ⟨trivial, a70511, trivial, trivial⟩

theorem a70513 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1762.g70513 ⟨trivial, a70512, trivial⟩

theorem a70514 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1762.g70514 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70515 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1762.g70515 ⟨a70514, a70513, a70509, trivial⟩

theorem a70516 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1762.g70516 ⟨a70515, trivial⟩

theorem a70517 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1762.g70517 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70518 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1762.g70518 ⟨a70517, trivial⟩

theorem a70519 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1762.g70519 ⟨a70518, a70516, trivial, a70506, trivial⟩

theorem a70520 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1763.g70520 ⟨a70519, trivial, a70505, trivial⟩

theorem a70521 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1763.g70521 ⟨a70520, trivial, trivial⟩

theorem a70522 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1763.g70522 ⟨a70521, a70503, trivial⟩

theorem a70523 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1763.g70523 ⟨trivial, trivial, trivial, trivial⟩

theorem a70524 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1763.g70524 ⟨trivial, a70523, trivial⟩

theorem a70525 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1763.g70525 ⟨a70524, trivial⟩

theorem a70526 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1763.g70526 ⟨trivial, a70525, trivial, trivial⟩

theorem a70527 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1763.g70527 ⟨a70526, trivial⟩

theorem a70528 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1763.g70528 ⟨a70527, trivial⟩

theorem a70529 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1763.g70529 ⟨trivial, a70528, trivial⟩

theorem a70530 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1763.g70530 ⟨trivial, trivial, trivial⟩

theorem a70531 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1763.g70531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70532 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1763.g70532 ⟨a70531, a70530, trivial, trivial, trivial, trivial⟩

theorem a70533 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1763.g70533 ⟨a70532, trivial, trivial, trivial, trivial⟩

theorem a70534 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1763.g70534 ⟨a70533, a70529, trivial⟩

theorem a70535 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1763.g70535 ⟨trivial, trivial, trivial, trivial⟩

theorem a70536 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1763.g70536 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70537 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1763.g70537 ⟨a70536, trivial, trivial⟩

theorem a70538 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1763.g70538 ⟨trivial, a70537, trivial⟩

theorem a70539 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1763.g70539 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70540 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1763.g70540 ⟨a70539, a70538, trivial, trivial, a70535, trivial⟩

theorem a70541 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1763.g70541 ⟨a70540, a70534, trivial⟩

theorem a70542 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1763.g70542 ⟨trivial, trivial, trivial⟩

theorem a70543 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1763.g70543 ⟨trivial, trivial, trivial⟩

theorem a70544 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1763.g70544 ⟨trivial, a70543, trivial⟩

theorem a70545 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1763.g70545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70546 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1763.g70546 ⟨a70545, a70544, a70542, trivial⟩

theorem a70547 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1763.g70547 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70548 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1763.g70548 ⟨a70547, trivial, trivial⟩

theorem a70549 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1763.g70549 ⟨trivial, trivial, trivial, trivial⟩

theorem a70550 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1763.g70550 ⟨trivial, a70549, trivial⟩

theorem a70551 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1763.g70551 ⟨trivial, a70550, trivial, trivial, trivial, trivial⟩

theorem a70552 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1763.g70552 ⟨a70551, a70548, trivial⟩

theorem a70553 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1763.g70553 ⟨a70552, trivial⟩

theorem a70554 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1763.g70554 ⟨trivial, trivial, trivial, trivial⟩

theorem a70555 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1763.g70555 ⟨trivial, trivial, trivial, a70554, trivial⟩

theorem a70556 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1763.g70556 ⟨trivial, trivial, trivial, trivial⟩

theorem a70557 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1763.g70557 ⟨trivial, a70556, trivial⟩

theorem a70558 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1763.g70558 ⟨trivial, a70557, trivial, trivial⟩

theorem a70559 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1763.g70559 ⟨trivial, a70558, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
