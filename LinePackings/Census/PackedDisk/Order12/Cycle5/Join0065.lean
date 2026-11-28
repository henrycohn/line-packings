module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0260
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0261
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0262
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0263
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0064

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a10400 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0260.g10400 ⟨a10399, a10398, trivial, trivial, trivial⟩

theorem a10401 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0260.g10401 ⟨trivial, a10400, trivial⟩

theorem a10402 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0260.g10402 ⟨trivial, a10401, trivial⟩

theorem a10403 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0260.g10403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10404 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0260.g10404 ⟨a10403, trivial, trivial⟩

theorem a10405 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0260.g10405 ⟨trivial, a10404, trivial⟩

theorem a10406 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0260.g10406 ⟨trivial, a10405, trivial⟩

theorem a10407 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0260.g10407 ⟨trivial, trivial, trivial, trivial⟩

theorem a10408 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0260.g10408 ⟨trivial, a10407, trivial⟩

theorem a10409 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0260.g10409 ⟨trivial, a10408, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10410 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0260.g10410 ⟨a10409, a10406, trivial, trivial⟩

theorem a10411 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0260.g10411 ⟨trivial, a10410, trivial⟩

theorem a10412 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0260.g10412 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10413 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0260.g10413 ⟨trivial, a10412, trivial⟩

theorem a10414 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0260.g10414 ⟨trivial, a10413, trivial, trivial, trivial, trivial⟩

theorem a10415 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0260.g10415 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10416 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0260.g10416 ⟨trivial, a10415, trivial⟩

theorem a10417 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0260.g10417 ⟨trivial, a10416, trivial, trivial, trivial, trivial⟩

theorem a10418 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0260.g10418 ⟨trivial, a10417, trivial⟩

theorem a10419 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0260.g10419 ⟨trivial, a10418, trivial⟩

theorem a10420 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0260.g10420 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10421 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0260.g10421 ⟨trivial, a10420, trivial⟩

theorem a10422 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0260.g10422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10423 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0260.g10423 ⟨a10422, a10421, a10419, trivial, trivial, trivial, trivial, a10414, trivial⟩

theorem a10424 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0260.g10424 ⟨a10423, a10411, a10402, trivial, trivial, trivial, a10394, trivial⟩

theorem a10425 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0260.g10425 ⟨a10424, a10381, trivial, trivial, a10369, trivial⟩

theorem a10426 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0260.g10426 ⟨a10425, a10332, trivial⟩

theorem a10427 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0260.g10427 ⟨trivial, trivial, trivial⟩

theorem a10428 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0260.g10428 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10429 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0260.g10429 ⟨a10428, trivial, trivial, trivial, a10427, trivial⟩

theorem a10430 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0260.g10430 ⟨a10429, trivial, trivial⟩

theorem a10431 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0260.g10431 ⟨trivial, trivial, trivial, trivial⟩

theorem a10432 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0260.g10432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10433 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0260.g10433 ⟨a10432, trivial, trivial, trivial, a10431, trivial⟩

theorem a10434 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0260.g10434 ⟨a10433, a10430, trivial⟩

theorem a10435 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0260.g10435 ⟨trivial, a10434, trivial⟩

theorem a10436 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0260.g10436 ⟨a10435, a10426, trivial⟩

theorem a10437 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0260.g10437 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10438 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0260.g10438 ⟨trivial, a10437, trivial⟩

theorem a10439 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0260.g10439 ⟨trivial, a10438, trivial⟩

theorem a10440 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0261.g10440 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10441 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0261.g10441 ⟨a10440, a10439, trivial⟩

theorem a10442 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0261.g10442 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10443 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0261.g10443 ⟨trivial, trivial, a10442, trivial⟩

theorem a10444 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0261.g10444 ⟨trivial, trivial, trivial⟩

theorem a10445 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0261.g10445 ⟨trivial, trivial, a10444, trivial⟩

theorem a10446 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0261.g10446 ⟨trivial, trivial, trivial, trivial⟩

theorem a10447 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0261.g10447 ⟨trivial, trivial, trivial, trivial⟩

theorem a10448 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0261.g10448 ⟨trivial, a10447, trivial⟩

theorem a10449 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0261.g10449 ⟨trivial, a10448, trivial⟩

theorem a10450 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0261.g10450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10451 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0261.g10451 ⟨a10450, a10449, trivial, a10446, trivial, trivial, trivial, a10445, trivial⟩

theorem a10452 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0261.g10452 ⟨a10451, a10443, trivial, trivial, a10441, trivial⟩

theorem a10453 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0261.g10453 ⟨a10452, trivial, trivial⟩

theorem a10454 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0261.g10454 ⟨trivial, trivial, trivial⟩

theorem a10455 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0261.g10455 ⟨trivial, a10454, trivial⟩

theorem a10456 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0261.g10456 ⟨trivial, a10455, trivial⟩

theorem a10457 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0261.g10457 ⟨trivial, trivial, trivial⟩

theorem a10458 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0261.g10458 ⟨trivial, a10457, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10459 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0261.g10459 ⟨a10458, a10456, trivial, trivial⟩

theorem a10460 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0261.g10460 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10461 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0261.g10461 ⟨a10460, trivial, trivial⟩

theorem a10462 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0261.g10462 ⟨trivial, a10461, trivial⟩

theorem a10463 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0261.g10463 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10464 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0261.g10464 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a10463, trivial⟩

theorem a10465 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0261.g10465 ⟨a10464, a10462, trivial, trivial, trivial, a10459, trivial⟩

theorem a10466 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0261.g10466 ⟨a10465, a10453, trivial⟩

theorem a10467 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0261.g10467 ⟨trivial, trivial, trivial⟩

theorem a10468 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0261.g10468 ⟨trivial, a10467, trivial⟩

theorem a10469 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0261.g10469 ⟨a10468, trivial⟩

theorem a10470 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0261.g10470 ⟨trivial, trivial, trivial, trivial⟩

theorem a10471 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0261.g10471 ⟨trivial, a10470, trivial⟩

theorem a10472 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0261.g10472 ⟨trivial, trivial, trivial⟩

theorem a10473 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0261.g10473 ⟨trivial, a10472, trivial⟩

theorem a10474 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0261.g10474 ⟨trivial, a10473, a10471, trivial⟩

theorem a10475 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0261.g10475 ⟨a10474, a10469, trivial⟩

theorem a10476 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0261.g10476 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10477 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0261.g10477 ⟨trivial, a10476, trivial⟩

theorem a10478 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0261.g10478 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10479 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0261.g10479 ⟨a10478, a10477, trivial⟩

theorem a10480 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0262.g10480 ⟨trivial, trivial, trivial, trivial⟩

theorem a10481 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0262.g10481 ⟨trivial, trivial, trivial, trivial, a10480, trivial⟩

theorem a10482 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0262.g10482 ⟨a10481, a10479, trivial⟩

theorem a10483 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0262.g10483 ⟨trivial, trivial, trivial, trivial⟩

theorem a10484 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0262.g10484 ⟨trivial, trivial, a10483, trivial⟩

theorem a10485 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0262.g10485 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10486 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0262.g10486 ⟨a10485, trivial, trivial⟩

theorem a10487 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0262.g10487 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10488 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0262.g10488 ⟨a10487, a10486, trivial⟩

theorem a10489 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0262.g10489 ⟨trivial, a10488, trivial⟩

theorem a10490 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0262.g10490 ⟨trivial, trivial, trivial, trivial⟩

theorem a10491 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0262.g10491 ⟨trivial, trivial, trivial, trivial⟩

theorem a10492 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0262.g10492 ⟨trivial, trivial, trivial, trivial⟩

theorem a10493 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0262.g10493 ⟨trivial, trivial, a10492, trivial⟩

theorem a10494 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0262.g10494 ⟨trivial, a10493, trivial⟩

theorem a10495 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0262.g10495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10496 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0262.g10496 ⟨a10495, a10494, trivial, a10491, trivial, trivial, trivial, a10490, trivial⟩

theorem a10497 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0262.g10497 ⟨a10496, a10489, a10484, trivial, trivial, a10482, trivial⟩

theorem a10498 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0262.g10498 ⟨a10497, trivial, trivial⟩

theorem a10499 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0262.g10499 ⟨trivial, trivial, trivial⟩

theorem a10500 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0262.g10500 ⟨trivial, trivial, a10499, trivial⟩

theorem a10501 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0262.g10501 ⟨trivial, trivial, trivial⟩

theorem a10502 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0262.g10502 ⟨trivial, a10501, trivial⟩

theorem a10503 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0262.g10503 ⟨trivial, trivial, trivial⟩

theorem a10504 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0262.g10504 ⟨trivial, a10503, trivial⟩

theorem a10505 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0262.g10505 ⟨trivial, a10504, trivial⟩

theorem a10506 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0262.g10506 ⟨trivial, trivial, trivial, trivial⟩

theorem a10507 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0262.g10507 ⟨trivial, a10506, trivial⟩

theorem a10508 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0262.g10508 ⟨trivial, a10507, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10509 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0262.g10509 ⟨a10508, a10505, a10502, trivial, trivial, a10500, trivial⟩

theorem a10510 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0262.g10510 ⟨a10509, trivial, trivial⟩

theorem a10511 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0262.g10511 ⟨trivial, a10510, trivial⟩

theorem a10512 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0262.g10512 ⟨trivial, trivial, trivial⟩

theorem a10513 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0262.g10513 ⟨trivial, a10512, trivial⟩

theorem a10514 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0262.g10514 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10515 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0262.g10515 ⟨a10514, a10513, trivial⟩

theorem a10516 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0262.g10516 ⟨trivial, a10515, trivial⟩

theorem a10517 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0262.g10517 ⟨trivial, trivial, trivial, trivial⟩

theorem a10518 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0262.g10518 ⟨trivial, a10517, trivial⟩

theorem a10519 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0262.g10519 ⟨trivial, a10518, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10520 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0263.g10520 ⟨a10519, a10516, trivial, trivial⟩

theorem a10521 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0263.g10521 ⟨trivial, trivial, trivial⟩

theorem a10522 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0263.g10522 ⟨trivial, a10521, trivial⟩

theorem a10523 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0263.g10523 ⟨trivial, a10522, trivial⟩

theorem a10524 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0263.g10524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10525 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0263.g10525 ⟨a10524, a10523, trivial, trivial⟩

theorem a10526 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0263.g10526 ⟨trivial, a10525, trivial⟩

theorem a10527 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0263.g10527 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10528 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0263.g10528 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10529 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0263.g10529 ⟨trivial, a10528, trivial⟩

theorem a10530 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0263.g10530 ⟨trivial, a10529, trivial, trivial, trivial, trivial, trivial, a10527, trivial⟩

theorem a10531 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0263.g10531 ⟨a10530, a10526, trivial, trivial, trivial, a10520, trivial⟩

theorem a10532 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0263.g10532 ⟨a10531, a10511, a10498, trivial⟩

theorem a10533 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0263.g10533 ⟨trivial, trivial, trivial, trivial⟩

theorem a10534 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0263.g10534 ⟨trivial, a10533, trivial⟩

theorem a10535 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0263.g10535 ⟨a10534, a10532, trivial⟩

theorem a10536 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0263.g10536 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10537 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0263.g10537 ⟨a10536, trivial, trivial⟩

theorem a10538 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0263.g10538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10539 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0263.g10539 ⟨a10538, trivial, trivial⟩

theorem a10540 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0263.g10540 ⟨trivial, a10539, trivial⟩

theorem a10541 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0263.g10541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10542 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0263.g10542 ⟨a10541, a10540, a10537, trivial⟩

theorem a10543 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0263.g10543 ⟨trivial, trivial, trivial, trivial⟩

theorem a10544 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0263.g10544 ⟨a10543, trivial, trivial⟩

theorem a10545 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0263.g10545 ⟨trivial, trivial, trivial, trivial⟩

theorem a10546 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0263.g10546 ⟨trivial, a10545, trivial⟩

theorem a10547 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0263.g10547 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10548 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0263.g10548 ⟨a10547, a10546, trivial⟩

theorem a10549 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0263.g10549 ⟨trivial, a10548, trivial⟩

theorem a10550 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0263.g10550 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10551 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0263.g10551 ⟨a10550, a10549, trivial, trivial⟩

theorem a10552 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0263.g10552 ⟨trivial, trivial, trivial⟩

theorem a10553 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0263.g10553 ⟨trivial, a10552, trivial⟩

theorem a10554 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0263.g10554 ⟨trivial, a10553, trivial⟩

theorem a10555 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0263.g10555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10556 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0263.g10556 ⟨a10555, a10554, trivial, trivial⟩

theorem a10557 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0263.g10557 ⟨trivial, a10556, trivial⟩

theorem a10558 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0263.g10558 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10559 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0263.g10559 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a10558, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
