module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1960
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1961
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1962
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1963
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0489

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a78400 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1960.g78400 ⟨trivial, a78399, trivial, trivial⟩

theorem a78401 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1960.g78401 ⟨trivial, trivial, trivial, trivial⟩

theorem a78402 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1960.g78402 ⟨trivial, a78401, trivial⟩

theorem a78403 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1960.g78403 ⟨trivial, trivial, trivial, trivial⟩

theorem a78404 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1960.g78404 ⟨a78403, trivial⟩

theorem a78405 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1960.g78405 ⟨a78404, trivial, trivial⟩

theorem a78406 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1960.g78406 ⟨trivial, a78405, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78407 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1960.g78407 ⟨a78406, a78402, a78400, trivial, trivial, trivial, trivial, a78394, trivial⟩

theorem a78408 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1960.g78408 ⟨a78407, a78390, a78380, trivial, trivial, a78373, trivial⟩

theorem a78409 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1960.g78409 ⟨a78408, a78355, trivial⟩

theorem a78410 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1960.g78410 ⟨trivial, trivial, trivial⟩

theorem a78411 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1960.g78411 ⟨trivial, a78410, trivial⟩

theorem a78412 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1960.g78412 ⟨trivial, a78411, trivial⟩

theorem a78413 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1960.g78413 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78414 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1960.g78414 ⟨a78413, a78412, trivial⟩

theorem a78415 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1960.g78415 ⟨trivial, a78414, trivial⟩

theorem a78416 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1960.g78416 ⟨a78415, a78409, trivial⟩

theorem a78417 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1960.g78417 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78418 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1960.g78418 ⟨trivial, trivial, a78417, trivial⟩

theorem a78419 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1960.g78419 ⟨trivial, trivial, trivial, trivial⟩

theorem a78420 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1960.g78420 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78421 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1960.g78421 ⟨a78420, a78419, trivial, trivial, trivial⟩

theorem a78422 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1960.g78422 ⟨a78421, a78418, trivial⟩

theorem a78423 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1960.g78423 ⟨trivial, a78422, trivial⟩

theorem a78424 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1960.g78424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78425 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1960.g78425 ⟨a78424, trivial, trivial, trivial, trivial⟩

theorem a78426 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1960.g78426 ⟨a78425, a78423, trivial⟩

theorem a78427 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1960.g78427 ⟨trivial, trivial, trivial, trivial⟩

theorem a78428 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1960.g78428 ⟨trivial, a78427, trivial⟩

theorem a78429 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1960.g78429 ⟨trivial, trivial, a78428, trivial⟩

theorem a78430 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1960.g78430 ⟨trivial, trivial, trivial⟩

theorem a78431 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1960.g78431 ⟨trivial, a78430, trivial⟩

theorem a78432 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1960.g78432 ⟨trivial, a78431, trivial⟩

theorem a78433 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1960.g78433 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78434 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1960.g78434 ⟨a78433, a78432, trivial, trivial, trivial, trivial, a78429, trivial⟩

theorem a78435 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1960.g78435 ⟨a78434, a78426, trivial⟩

theorem a78436 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1960.g78436 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78437 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1960.g78437 ⟨trivial, trivial, trivial⟩

theorem a78438 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1960.g78438 ⟨trivial, a78437, trivial⟩

theorem a78439 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1960.g78439 ⟨trivial, trivial, trivial⟩

theorem a78440 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1961.g78440 ⟨trivial, a78439, trivial⟩

theorem a78441 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1961.g78441 ⟨trivial, a78440, trivial⟩

theorem a78442 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1961.g78442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78443 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1961.g78443 ⟨a78442, a78441, a78438, trivial⟩

theorem a78444 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1961.g78444 ⟨trivial, trivial, a78443, trivial⟩

theorem a78445 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1961.g78445 ⟨trivial, trivial, trivial, trivial⟩

theorem a78446 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1961.g78446 ⟨trivial, trivial, trivial, trivial⟩

theorem a78447 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1961.g78447 ⟨trivial, a78446, trivial, trivial, trivial⟩

theorem a78448 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1961.g78448 ⟨a78447, a78445, trivial⟩

theorem a78449 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1961.g78449 ⟨trivial, trivial, trivial, trivial⟩

theorem a78450 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1961.g78450 ⟨a78449, a78448, trivial⟩

theorem a78451 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1961.g78451 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78452 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1961.g78452 ⟨a78451, trivial, trivial, trivial, trivial, trivial⟩

theorem a78453 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1961.g78453 ⟨a78452, a78450, trivial⟩

theorem a78454 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1961.g78454 ⟨trivial, trivial, trivial, trivial⟩

theorem a78455 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1961.g78455 ⟨trivial, trivial, trivial, trivial⟩

theorem a78456 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1961.g78456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78457 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1961.g78457 ⟨a78456, a78455, trivial, trivial, trivial, trivial⟩

theorem a78458 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1961.g78458 ⟨a78457, a78454, trivial, trivial⟩

theorem a78459 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1961.g78459 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78460 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1961.g78460 ⟨a78459, a78458, trivial⟩

theorem a78461 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1961.g78461 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78462 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1961.g78462 ⟨a78461, trivial, trivial, trivial, trivial, trivial⟩

theorem a78463 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1961.g78463 ⟨a78462, a78460, trivial⟩

theorem a78464 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1961.g78464 ⟨trivial, a78463, trivial⟩

theorem a78465 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1961.g78465 ⟨trivial, trivial, trivial⟩

theorem a78466 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1961.g78466 ⟨trivial, trivial, a78465, trivial⟩

theorem a78467 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1961.g78467 ⟨trivial, trivial, trivial⟩

theorem a78468 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1961.g78468 ⟨trivial, trivial, a78467, trivial⟩

theorem a78469 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1961.g78469 ⟨trivial, a78468, trivial⟩

theorem a78470 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1961.g78470 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78471 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1961.g78471 ⟨a78470, a78469, trivial, trivial, trivial, trivial, a78466, trivial⟩

theorem a78472 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1961.g78472 ⟨a78471, a78464, a78453, trivial⟩

theorem a78473 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1961.g78473 ⟨trivial, a78472, trivial⟩

theorem a78474 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1961.g78474 ⟨trivial, trivial, trivial⟩

theorem a78475 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1961.g78475 ⟨trivial, a78474, trivial⟩

theorem a78476 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1961.g78476 ⟨trivial, trivial, trivial⟩

theorem a78477 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1961.g78477 ⟨trivial, a78476, trivial⟩

theorem a78478 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1961.g78478 ⟨trivial, a78477, a78475, trivial⟩

theorem a78479 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1961.g78479 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78480 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1962.g78480 ⟨trivial, trivial, a78479, trivial⟩

theorem a78481 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1962.g78481 ⟨trivial, trivial, trivial, trivial⟩

theorem a78482 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1962.g78482 ⟨trivial, trivial, trivial, trivial⟩

theorem a78483 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1962.g78483 ⟨trivial, a78482, trivial⟩

theorem a78484 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1962.g78484 ⟨trivial, trivial, a78483, trivial⟩

theorem a78485 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1962.g78485 ⟨trivial, a78484, trivial⟩

theorem a78486 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1962.g78486 ⟨trivial, a78485, trivial, a78481, trivial⟩

theorem a78487 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1962.g78487 ⟨trivial, a78486, trivial⟩

theorem a78488 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1962.g78488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78489 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1962.g78489 ⟨a78488, a78487, a78480, trivial, trivial, trivial, trivial, a78478, trivial⟩

theorem a78490 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1962.g78490 ⟨a78489, a78473, a78444, a78436, trivial, trivial, a78435, trivial⟩

theorem a78491 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1962.g78491 ⟨a78490, a78416, a78292, a78268, trivial⟩

theorem a78492 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1962.g78492 ⟨trivial, trivial, trivial⟩

theorem a78493 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1962.g78493 ⟨trivial, trivial, trivial⟩

theorem a78494 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1962.g78494 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78495 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1962.g78495 ⟨a78494, a78493, trivial⟩

theorem a78496 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1962.g78496 ⟨trivial, trivial, a78495, trivial⟩

theorem a78497 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1962.g78497 ⟨trivial, trivial, trivial⟩

theorem a78498 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1962.g78498 ⟨trivial, a78497, trivial⟩

theorem a78499 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1962.g78499 ⟨trivial, a78498, trivial⟩

theorem a78500 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1962.g78500 ⟨trivial, a78499, trivial⟩

theorem a78501 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block1962.g78501 ⟨trivial, a78500, a78496, a78492, trivial⟩

theorem a78502 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1962.g78502 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78503 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1962.g78503 ⟨a78502, trivial, trivial⟩

theorem a78504 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1962.g78504 ⟨a78503, trivial, trivial⟩

theorem a78505 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1962.g78505 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78506 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1962.g78506 ⟨a78505, a78504, trivial⟩

theorem a78507 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1962.g78507 ⟨trivial, trivial, trivial⟩

theorem a78508 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1962.g78508 ⟨trivial, a78507, trivial⟩

theorem a78509 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1962.g78509 ⟨a78508, trivial⟩

theorem a78510 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1962.g78510 ⟨trivial, trivial, trivial, trivial⟩

theorem a78511 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1962.g78511 ⟨trivial, trivial, trivial, trivial⟩

theorem a78512 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1962.g78512 ⟨a78511, trivial⟩

theorem a78513 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1962.g78513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78514 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1962.g78514 ⟨a78513, a78512, trivial, trivial, trivial, a78510, trivial⟩

theorem a78515 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1962.g78515 ⟨a78514, a78509, a78506, trivial⟩

theorem a78516 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1962.g78516 ⟨trivial, trivial, trivial, trivial⟩

theorem a78517 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1962.g78517 ⟨a78516, trivial, a78515, trivial⟩

theorem a78518 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1962.g78518 ⟨trivial, trivial, trivial, trivial⟩

theorem a78519 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1962.g78519 ⟨trivial, trivial, trivial⟩

theorem a78520 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1963.g78520 ⟨a78519, trivial⟩

theorem a78521 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1963.g78521 ⟨trivial, a78520, trivial, trivial, trivial⟩

theorem a78522 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1963.g78522 ⟨a78521, a78518, trivial⟩

theorem a78523 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1963.g78523 ⟨a78522, trivial⟩

theorem a78524 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1963.g78524 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78525 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 1, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1963.g78525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78526 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 1, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1963.g78526 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78527 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 1, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1963.g78527 ⟨trivial, a78526, trivial⟩

theorem a78528 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1963.g78528 ⟨trivial, a78527, a78525, trivial⟩

theorem a78529 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1963.g78529 ⟨a78528, trivial⟩

theorem a78530 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1963.g78530 ⟨trivial, a78529, trivial, trivial⟩

theorem a78531 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 51 Block1963.g78531 ⟨trivial, trivial, a78530, a78524, trivial, trivial, trivial⟩

theorem a78532 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1963.g78532 ⟨a78531, trivial, trivial⟩

theorem a78533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1963.g78533 ⟨a78532, a78523, trivial⟩

theorem a78534 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1963.g78534 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78535 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1963.g78535 ⟨a78534, trivial, trivial⟩

theorem a78536 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1963.g78536 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78537 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1963.g78537 ⟨a78536, a78535, trivial⟩

theorem a78538 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1963.g78538 ⟨trivial, trivial, trivial⟩

theorem a78539 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1963.g78539 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78540 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1963.g78540 ⟨a78539, a78538, trivial⟩

theorem a78541 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1963.g78541 ⟨trivial, a78540, trivial⟩

theorem a78542 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1963.g78542 ⟨trivial, a78541, trivial, trivial⟩

theorem a78543 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1963.g78543 ⟨trivial, trivial, trivial⟩

theorem a78544 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1963.g78544 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78545 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1963.g78545 ⟨a78544, a78543, trivial⟩

theorem a78546 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1963.g78546 ⟨trivial, a78545, trivial⟩

theorem a78547 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1963.g78547 ⟨trivial, trivial, trivial, trivial⟩

theorem a78548 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1963.g78548 ⟨trivial, a78547, trivial⟩

theorem a78549 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1963.g78549 ⟨trivial, a78548, trivial, trivial⟩

theorem a78550 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1963.g78550 ⟨trivial, trivial, trivial, trivial⟩

theorem a78551 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1963.g78551 ⟨trivial, a78550, trivial⟩

theorem a78552 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1963.g78552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78553 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 15 Block1963.g78553 ⟨a78552, a78551, a78549, trivial, trivial, trivial, trivial, trivial⟩

theorem a78554 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1963.g78554 ⟨a78553, a78546, a78542, trivial, trivial, a78537, trivial⟩

theorem a78555 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1963.g78555 ⟨a78554, a78533, trivial⟩

theorem a78556 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1963.g78556 ⟨trivial, trivial, trivial, trivial⟩

theorem a78557 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1963.g78557 ⟨a78556, trivial⟩

theorem a78558 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1963.g78558 ⟨trivial, a78557, trivial⟩

theorem a78559 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1963.g78559 ⟨trivial, a78558, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
