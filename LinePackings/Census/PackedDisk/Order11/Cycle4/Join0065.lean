module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0260
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0261
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0262
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0263
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0064

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a10400 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0260.g10400 ⟨trivial, a10399, trivial⟩

theorem a10401 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0260.g10401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10402 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0260.g10402 ⟨a10401, a10400, trivial, trivial, trivial⟩

theorem a10403 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0260.g10403 ⟨trivial, a10402, trivial⟩

theorem a10404 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0260.g10404 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10405 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0260.g10405 ⟨trivial, a10404, trivial⟩

theorem a10406 : GoodAt (mkPar 11 4) tab11 [4, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0260.g10406 ⟨trivial, a10405, trivial⟩

theorem a10407 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0260.g10407 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10408 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0260.g10408 ⟨trivial, a10407, trivial⟩

theorem a10409 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 79 Block0260.g10409 ⟨trivial, a10408, a10406, trivial, trivial, trivial, trivial, trivial⟩

theorem a10410 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 7 Block0260.g10410 ⟨a10409, a10403, a10396, trivial, trivial, trivial, trivial⟩

theorem a10411 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0260.g10411 ⟨a10410, trivial, trivial⟩

theorem a10412 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0260.g10412 ⟨trivial, a10411, trivial⟩

theorem a10413 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0260.g10413 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10414 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0260.g10414 ⟨a10413, trivial, trivial, trivial⟩

theorem a10415 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0260.g10415 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10416 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0260.g10416 ⟨trivial, trivial, trivial, trivial⟩

theorem a10417 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block0260.g10417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a10416, trivial⟩

theorem a10418 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0260.g10418 ⟨a10417, a10415, trivial, trivial⟩

theorem a10419 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0260.g10419 ⟨trivial, a10418, trivial⟩

theorem a10420 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0260.g10420 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10421 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0260.g10421 ⟨trivial, a10420, trivial⟩

theorem a10422 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0260.g10422 ⟨trivial, a10421, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10423 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0260.g10423 ⟨a10422, a10419, trivial, trivial, trivial⟩

theorem a10424 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0260.g10424 ⟨trivial, a10423, trivial⟩

theorem a10425 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0260.g10425 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10426 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0260.g10426 ⟨trivial, a10425, trivial⟩

theorem a10427 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0260.g10427 ⟨trivial, a10426, trivial, trivial, trivial, trivial⟩

theorem a10428 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0260.g10428 ⟨trivial, a10427, trivial⟩

theorem a10429 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0260.g10429 ⟨trivial, a10428, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10430 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0260.g10430 ⟨a10429, a10424, trivial, trivial, a10414, trivial⟩

theorem a10431 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0260.g10431 ⟨a10430, a10412, a10389, trivial⟩

theorem a10432 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0260.g10432 ⟨trivial, trivial, trivial, trivial⟩

theorem a10433 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0260.g10433 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10434 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0260.g10434 ⟨a10433, trivial, trivial⟩

theorem a10435 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0260.g10435 ⟨trivial, a10434, trivial⟩

theorem a10436 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0260.g10436 ⟨trivial, a10435, a10432, trivial⟩

theorem a10437 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0260.g10437 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10438 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0260.g10438 ⟨trivial, a10437, trivial⟩

theorem a10439 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0260.g10439 ⟨trivial, a10438, trivial, trivial⟩

theorem a10440 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0261.g10440 ⟨a10439, trivial, trivial⟩

theorem a10441 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0261.g10441 ⟨trivial, trivial, trivial, trivial⟩

theorem a10442 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0261.g10442 ⟨trivial, a10441, trivial⟩

theorem a10443 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0261.g10443 ⟨trivial, a10442, trivial, trivial⟩

theorem a10444 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0261.g10444 ⟨trivial, trivial, trivial, trivial⟩

theorem a10445 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0261.g10445 ⟨trivial, trivial, a10444, trivial⟩

theorem a10446 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0261.g10446 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10447 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0261.g10447 ⟨trivial, trivial, trivial, trivial⟩

theorem a10448 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0261.g10448 ⟨trivial, trivial, a10447, trivial⟩

theorem a10449 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0261.g10449 ⟨trivial, a10448, trivial⟩

theorem a10450 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0261.g10450 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10451 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0261.g10451 ⟨trivial, trivial, a10450, trivial⟩

theorem a10452 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0261.g10452 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10453 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0261.g10453 ⟨trivial, a10452, trivial⟩

theorem a10454 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0261.g10454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10455 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0261.g10455 ⟨a10454, a10453, trivial, trivial, trivial, trivial, trivial, a10451, trivial⟩

theorem a10456 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 5 Block0261.g10456 ⟨a10455, a10449, trivial, a10446, trivial, trivial⟩

theorem a10457 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0261.g10457 ⟨trivial, a10456, trivial⟩

theorem a10458 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0261.g10458 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10459 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0261.g10459 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10460 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0261.g10460 ⟨trivial, a10459, trivial⟩

theorem a10461 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0261.g10461 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10462 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0261.g10462 ⟨a10461, a10460, trivial, trivial, trivial, trivial, a10458, trivial⟩

theorem a10463 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 3 Block0261.g10463 ⟨a10462, a10457, a10445, a10443, trivial, trivial, trivial⟩

theorem a10464 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0261.g10464 ⟨a10463, a10440, a10436, trivial, trivial⟩

theorem a10465 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0261.g10465 ⟨trivial, trivial, trivial, trivial⟩

theorem a10466 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0261.g10466 ⟨a10465, trivial, trivial⟩

theorem a10467 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0261.g10467 ⟨trivial, trivial, trivial⟩

theorem a10468 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0261.g10468 ⟨trivial, trivial, trivial⟩

theorem a10469 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0261.g10469 ⟨trivial, trivial, trivial, trivial⟩

theorem a10470 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0261.g10470 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10471 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0261.g10471 ⟨a10470, a10469, trivial⟩

theorem a10472 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0261.g10472 ⟨trivial, trivial, trivial, trivial⟩

theorem a10473 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0261.g10473 ⟨trivial, trivial, trivial, trivial, trivial, a10472, trivial⟩

theorem a10474 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block0261.g10474 ⟨a10473, trivial, trivial, trivial, trivial, a10471, trivial⟩

theorem a10475 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0261.g10475 ⟨a10474, a10468, trivial, trivial⟩

theorem a10476 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0261.g10476 ⟨trivial, trivial, trivial, trivial⟩

theorem a10477 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0261.g10477 ⟨trivial, trivial, trivial⟩

theorem a10478 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0261.g10478 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10479 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0261.g10479 ⟨a10478, a10477, trivial⟩

theorem a10480 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0262.g10480 ⟨trivial, a10479, trivial⟩

theorem a10481 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0262.g10481 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10482 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0262.g10482 ⟨trivial, trivial, a10481, trivial⟩

theorem a10483 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0262.g10483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10484 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0262.g10484 ⟨a10483, trivial, a10482, trivial⟩

theorem a10485 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0262.g10485 ⟨trivial, trivial, trivial, trivial⟩

theorem a10486 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0262.g10486 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10487 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0262.g10487 ⟨trivial, a10486, trivial⟩

theorem a10488 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0262.g10488 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10489 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0262.g10489 ⟨trivial, trivial, trivial, trivial, trivial, a10488, trivial⟩

theorem a10490 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0262.g10490 ⟨a10489, a10487, a10485, trivial, trivial, a10484, trivial⟩

theorem a10491 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0262.g10491 ⟨a10490, a10480, a10476, trivial, trivial⟩

theorem a10492 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0262.g10492 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10493 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0262.g10493 ⟨trivial, a10492, trivial⟩

theorem a10494 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0262.g10494 ⟨a10493, a10491, trivial⟩

theorem a10495 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0262.g10495 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10496 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0262.g10496 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10497 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0262.g10497 ⟨trivial, a10496, trivial⟩

theorem a10498 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0262.g10498 ⟨trivial, a10497, a10495, trivial⟩

theorem a10499 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0262.g10499 ⟨a10498, a10494, a10475, trivial⟩

theorem a10500 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0262.g10500 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10501 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0262.g10501 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10502 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0262.g10502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10503 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0262.g10503 ⟨trivial, trivial, a10502, trivial⟩

theorem a10504 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0262.g10504 ⟨trivial, trivial, a10503, trivial⟩

theorem a10505 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0262.g10505 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10506 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0262.g10506 ⟨trivial, a10505, trivial⟩

theorem a10507 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0262.g10507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10508 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0262.g10508 ⟨a10507, a10506, trivial, trivial, trivial, trivial, trivial, a10504, trivial⟩

theorem a10509 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0262.g10509 ⟨a10508, a10501, a10500, trivial, trivial⟩

theorem a10510 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0262.g10510 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10511 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0262.g10511 ⟨trivial, trivial, a10510, trivial⟩

theorem a10512 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0262.g10512 ⟨trivial, a10511, trivial⟩

theorem a10513 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0262.g10513 ⟨trivial, trivial, trivial⟩

theorem a10514 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0262.g10514 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10515 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0262.g10515 ⟨a10514, a10513, trivial, trivial, trivial⟩

theorem a10516 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 4, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0262.g10516 ⟨trivial, trivial, trivial, trivial⟩

theorem a10517 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0262.g10517 ⟨trivial, a10516, trivial⟩

theorem a10518 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 4, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0262.g10518 ⟨trivial, trivial, trivial, trivial⟩

theorem a10519 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 4, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0262.g10519 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a10518, trivial⟩

theorem a10520 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0263.g10520 ⟨a10519, a10517, trivial, trivial, trivial, trivial⟩

theorem a10521 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0263.g10521 ⟨trivial, a10520, trivial⟩

theorem a10522 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0263.g10522 ⟨trivial, a10521, a10515, trivial⟩

theorem a10523 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0263.g10523 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10524 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0263.g10524 ⟨trivial, trivial, trivial⟩

theorem a10525 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0263.g10525 ⟨trivial, trivial, a10524, trivial⟩

theorem a10526 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0263.g10526 ⟨trivial, a10525, trivial⟩

theorem a10527 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 5, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0263.g10527 ⟨trivial, trivial, trivial, trivial⟩

theorem a10528 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0263.g10528 ⟨trivial, trivial, a10527, trivial⟩

theorem a10529 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 5, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0263.g10529 ⟨trivial, trivial, trivial⟩

theorem a10530 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0263.g10530 ⟨trivial, a10529, trivial, trivial, trivial, trivial, trivial, a10528, trivial⟩

theorem a10531 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 5 Block0263.g10531 ⟨a10530, a10526, trivial, a10523, trivial, trivial⟩

theorem a10532 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0263.g10532 ⟨trivial, a10531, trivial⟩

theorem a10533 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0263.g10533 ⟨trivial, trivial, trivial, trivial⟩

theorem a10534 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0263.g10534 ⟨trivial, a10533, trivial⟩

theorem a10535 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0263.g10535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10536 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0263.g10536 ⟨a10535, a10534, trivial, trivial, trivial, trivial⟩

theorem a10537 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 6, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0263.g10537 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10538 : GoodAt (mkPar 11 4) tab11 [1, 5, 6, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0263.g10538 ⟨trivial, a10537, trivial⟩

theorem a10539 : GoodAt (mkPar 11 4) tab11 [5, 6, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0263.g10539 ⟨trivial, a10538, trivial, trivial⟩

theorem a10540 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0263.g10540 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10541 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0263.g10541 ⟨trivial, a10540, trivial⟩

theorem a10542 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0263.g10542 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10543 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block0263.g10543 ⟨a10542, a10541, a10539, trivial, trivial, trivial, trivial, a10536, trivial⟩

theorem a10544 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0263.g10544 ⟨a10543, a10532, a10522, a10512, trivial, trivial, a10509, trivial⟩

theorem a10545 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0263.g10545 ⟨a10544, a10499, a10467, trivial, trivial⟩

theorem a10546 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0263.g10546 ⟨trivial, trivial, trivial, trivial⟩

theorem a10547 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0263.g10547 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10548 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0263.g10548 ⟨a10547, a10546, trivial, trivial, trivial⟩

theorem a10549 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0263.g10549 ⟨trivial, a10548, trivial⟩

theorem a10550 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0263.g10550 ⟨a10549, a10545, trivial⟩

theorem a10551 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0263.g10551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10552 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block0263.g10552 ⟨trivial, trivial, a10551, trivial, trivial⟩

theorem a10553 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0263.g10553 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10554 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0263.g10554 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10555 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0263.g10555 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10556 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0263.g10556 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10557 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0263.g10557 ⟨trivial, a10556, trivial⟩

theorem a10558 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0263.g10558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10559 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0263.g10559 ⟨a10558, a10557, a10555, a10554, trivial, trivial, trivial, a10553, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
