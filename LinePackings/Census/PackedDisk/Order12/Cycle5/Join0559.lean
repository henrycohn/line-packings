module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2236
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2237
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2238
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2239
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0558

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a89440 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2236.g89440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89441 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2236.g89441 ⟨a89440, trivial, trivial⟩

theorem a89442 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2236.g89442 ⟨trivial, a89441, trivial⟩

theorem a89443 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2236.g89443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89444 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2236.g89444 ⟨a89443, a89442, trivial, trivial⟩

theorem a89445 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2236.g89445 ⟨trivial, trivial, trivial⟩

theorem a89446 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2236.g89446 ⟨trivial, a89445, trivial⟩

theorem a89447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2236.g89447 ⟨trivial, a89446, trivial, trivial⟩

theorem a89448 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2236.g89448 ⟨trivial, a89447, trivial⟩

theorem a89449 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2236.g89449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89450 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2236.g89450 ⟨a89449, a89448, a89444, trivial⟩

theorem a89451 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2236.g89451 ⟨trivial, a89450, trivial⟩

theorem a89452 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2236.g89452 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89453 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2236.g89453 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89454 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2236.g89454 ⟨trivial, a89453, trivial⟩

theorem a89455 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2236.g89455 ⟨trivial, a89454, trivial, trivial, trivial, trivial, trivial, a89452, trivial⟩

theorem a89456 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2236.g89456 ⟨a89455, a89451, trivial, trivial, trivial, a89439, trivial⟩

theorem a89457 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2236.g89457 ⟨a89456, a89433, a89415, trivial⟩

theorem a89458 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2236.g89458 ⟨trivial, trivial, trivial, trivial⟩

theorem a89459 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2236.g89459 ⟨trivial, a89458, trivial⟩

theorem a89460 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2236.g89460 ⟨a89459, a89457, trivial⟩

theorem a89461 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2236.g89461 ⟨trivial, trivial, trivial, trivial⟩

theorem a89462 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2236.g89462 ⟨trivial, trivial, trivial, trivial⟩

theorem a89463 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2236.g89463 ⟨trivial, a89462, trivial⟩

theorem a89464 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2236.g89464 ⟨trivial, a89463, a89461, trivial⟩

theorem a89465 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2236.g89465 ⟨a89464, a89460, a89390, trivial⟩

theorem a89466 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2236.g89466 ⟨trivial, trivial, trivial, trivial⟩

theorem a89467 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2236.g89467 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89468 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2236.g89468 ⟨trivial, a89467, trivial⟩

theorem a89469 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2236.g89469 ⟨trivial, a89468, trivial, trivial, trivial, trivial⟩

theorem a89470 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2236.g89470 ⟨trivial, trivial, a89469, trivial⟩

theorem a89471 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2236.g89471 ⟨a89470, trivial⟩

theorem a89472 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2236.g89472 ⟨trivial, a89471, trivial, trivial, trivial⟩

theorem a89473 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2236.g89473 ⟨a89472, a89466, trivial⟩

theorem a89474 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2236.g89474 ⟨a89473, trivial⟩

theorem a89475 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 1, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2236.g89475 ⟨trivial, trivial, trivial, trivial⟩

theorem a89476 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 1, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2236.g89476 ⟨a89475, trivial⟩

theorem a89477 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2236.g89477 ⟨trivial, a89476, trivial, trivial, trivial⟩

theorem a89478 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2236.g89478 ⟨trivial, trivial, trivial, trivial⟩

theorem a89479 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2236.g89479 ⟨trivial, a89478, trivial⟩

theorem a89480 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2237.g89480 ⟨trivial, a89479, trivial, trivial⟩

theorem a89481 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2237.g89481 ⟨trivial, a89480, trivial⟩

theorem a89482 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 39 Block2237.g89482 ⟨trivial, a89481, a89477, trivial, trivial, trivial, trivial⟩

theorem a89483 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2237.g89483 ⟨a89482, trivial, trivial⟩

theorem a89484 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2237.g89484 ⟨a89483, a89474, trivial⟩

theorem a89485 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2237.g89485 ⟨trivial, trivial, trivial⟩

theorem a89486 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2237.g89486 ⟨trivial, a89485, trivial⟩

theorem a89487 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2237.g89487 ⟨trivial, trivial, trivial⟩

theorem a89488 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2237.g89488 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89489 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2237.g89489 ⟨a89488, a89487, trivial⟩

theorem a89490 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2237.g89490 ⟨trivial, a89489, trivial⟩

theorem a89491 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2237.g89491 ⟨trivial, trivial, trivial, trivial⟩

theorem a89492 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2237.g89492 ⟨trivial, a89491, trivial⟩

theorem a89493 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2237.g89493 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89494 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block2237.g89494 ⟨a89493, a89492, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89495 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2237.g89495 ⟨a89494, a89490, trivial, trivial, a89486, trivial⟩

theorem a89496 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2237.g89496 ⟨a89495, a89484, trivial⟩

theorem a89497 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2237.g89497 ⟨trivial, trivial, trivial⟩

theorem a89498 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2237.g89498 ⟨trivial, trivial, trivial, trivial⟩

theorem a89499 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2237.g89499 ⟨a89498, trivial⟩

theorem a89500 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2237.g89500 ⟨trivial, a89499, trivial, trivial⟩

theorem a89501 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2237.g89501 ⟨trivial, a89500, trivial⟩

theorem a89502 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2237.g89502 ⟨trivial, trivial, trivial, trivial⟩

theorem a89503 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2237.g89503 ⟨trivial, a89502, trivial⟩

theorem a89504 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2237.g89504 ⟨trivial, a89503, trivial, trivial, trivial, trivial, trivial⟩

theorem a89505 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2237.g89505 ⟨a89504, a89501, trivial, trivial⟩

theorem a89506 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2237.g89506 ⟨a89505, a89497, trivial⟩

theorem a89507 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2237.g89507 ⟨trivial, trivial, trivial, trivial⟩

theorem a89508 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2237.g89508 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89509 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2237.g89509 ⟨a89508, a89507, trivial⟩

theorem a89510 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2237.g89510 ⟨trivial, trivial, trivial, trivial⟩

theorem a89511 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2237.g89511 ⟨trivial, trivial, trivial⟩

theorem a89512 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2237.g89512 ⟨trivial, a89511, trivial, trivial⟩

theorem a89513 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2237.g89513 ⟨a89512, trivial⟩

theorem a89514 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2237.g89514 ⟨trivial, a89513, trivial⟩

theorem a89515 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2237.g89515 ⟨trivial, trivial, a89514, trivial⟩

theorem a89516 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2237.g89516 ⟨trivial, trivial, trivial, trivial⟩

theorem a89517 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2237.g89517 ⟨trivial, a89516, trivial⟩

theorem a89518 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block2237.g89518 ⟨trivial, a89517, a89515, trivial, trivial, trivial, a89510, trivial⟩

theorem a89519 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2237.g89519 ⟨a89518, trivial, trivial, a89509, trivial⟩

theorem a89520 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2238.g89520 ⟨a89519, a89506, trivial⟩

theorem a89521 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2238.g89521 ⟨trivial, trivial, trivial⟩

theorem a89522 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2238.g89522 ⟨trivial, trivial, trivial⟩

theorem a89523 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2238.g89523 ⟨trivial, a89522, trivial⟩

theorem a89524 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2238.g89524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2238.g89525 ⟨a89524, a89523, a89521, trivial⟩

theorem a89526 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2238.g89526 ⟨trivial, trivial, trivial⟩

theorem a89527 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2238.g89527 ⟨trivial, a89526, trivial⟩

theorem a89528 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2238.g89528 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89529 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2238.g89529 ⟨trivial, trivial, trivial, trivial⟩

theorem a89530 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2238.g89530 ⟨trivial, a89529, trivial⟩

theorem a89531 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2238.g89531 ⟨trivial, a89530, trivial⟩

theorem a89532 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2238.g89532 ⟨trivial, trivial, a89531, trivial⟩

theorem a89533 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2238.g89533 ⟨trivial, trivial, trivial, trivial⟩

theorem a89534 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2238.g89534 ⟨trivial, a89533, trivial⟩

theorem a89535 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2238.g89535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89536 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2238.g89536 ⟨a89535, a89534, trivial, a89532, trivial, trivial, trivial, a89528, trivial⟩

theorem a89537 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2238.g89537 ⟨a89536, a89527, trivial, trivial, a89525, trivial⟩

theorem a89538 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2238.g89538 ⟨a89537, a89520, trivial⟩

theorem a89539 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2238.g89539 ⟨trivial, a89538, trivial⟩

theorem a89540 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2238.g89540 ⟨trivial, trivial, trivial, trivial⟩

theorem a89541 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2238.g89541 ⟨a89540, trivial, trivial⟩

theorem a89542 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2238.g89542 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89543 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2238.g89543 ⟨a89542, a89541, trivial⟩

theorem a89544 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2238.g89544 ⟨trivial, trivial, trivial⟩

theorem a89545 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2238.g89545 ⟨trivial, a89544, trivial⟩

theorem a89546 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2238.g89546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89547 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2238.g89547 ⟨a89546, a89545, a89543, trivial⟩

theorem a89548 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2238.g89548 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89549 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2238.g89549 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89550 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2238.g89550 ⟨a89549, trivial, trivial⟩

theorem a89551 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2238.g89551 ⟨trivial, trivial, trivial, trivial⟩

theorem a89552 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2238.g89552 ⟨trivial, a89551, trivial⟩

theorem a89553 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2238.g89553 ⟨trivial, a89552, trivial, trivial, trivial, trivial⟩

theorem a89554 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2238.g89554 ⟨a89553, a89550, trivial⟩

theorem a89555 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2238.g89555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89556 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2238.g89556 ⟨a89555, trivial, trivial⟩

theorem a89557 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2238.g89557 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89558 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2238.g89558 ⟨a89557, a89556, trivial⟩

theorem a89559 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2238.g89559 ⟨trivial, a89558, trivial⟩

theorem a89560 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2239.g89560 ⟨trivial, trivial, trivial, trivial⟩

theorem a89561 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2239.g89561 ⟨trivial, a89560, trivial⟩

theorem a89562 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2239.g89562 ⟨trivial, a89561, trivial, trivial, trivial, trivial, trivial⟩

theorem a89563 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2239.g89563 ⟨a89562, a89559, a89554, trivial⟩

theorem a89564 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2239.g89564 ⟨trivial, a89563, trivial⟩

theorem a89565 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2239.g89565 ⟨trivial, trivial, trivial, trivial⟩

theorem a89566 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2239.g89566 ⟨trivial, trivial, trivial, a89565, trivial⟩

theorem a89567 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2239.g89567 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89568 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2239.g89568 ⟨trivial, trivial, trivial, trivial⟩

theorem a89569 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2239.g89569 ⟨trivial, trivial, trivial, trivial⟩

theorem a89570 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2239.g89570 ⟨trivial, a89569, trivial⟩

theorem a89571 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2239.g89571 ⟨trivial, a89570, trivial, a89568, trivial⟩

theorem a89572 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2239.g89572 ⟨trivial, a89571, trivial⟩

theorem a89573 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2239.g89573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89574 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 94 Block2239.g89574 ⟨a89573, a89572, trivial, a89567, trivial, trivial, trivial, trivial, a89566, trivial⟩

theorem a89575 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2239.g89575 ⟨a89574, a89564, trivial, a89548, trivial, trivial, a89547, trivial⟩

theorem a89576 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2239.g89576 ⟨a89575, a89539, a89496, trivial⟩

theorem a89577 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2239.g89577 ⟨trivial, trivial, trivial, trivial⟩

theorem a89578 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2239.g89578 ⟨trivial, a89577, trivial⟩

theorem a89579 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2239.g89579 ⟨a89578, a89576, trivial⟩

theorem a89580 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2239.g89580 ⟨trivial, trivial, trivial, trivial⟩

theorem a89581 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2239.g89581 ⟨a89580, trivial, trivial⟩

theorem a89582 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2239.g89582 ⟨trivial, trivial, trivial⟩

theorem a89583 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2239.g89583 ⟨trivial, a89582, trivial, trivial, trivial, trivial⟩

theorem a89584 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2239.g89584 ⟨a89583, trivial, trivial, trivial⟩

theorem a89585 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2239.g89585 ⟨trivial, trivial, a89584, trivial⟩

theorem a89586 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2239.g89586 ⟨trivial, a89585, trivial⟩

theorem a89587 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2239.g89587 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89588 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2239.g89588 ⟨a89587, a89586, trivial⟩

theorem a89589 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2239.g89589 ⟨trivial, a89588, trivial⟩

theorem a89590 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2239.g89590 ⟨trivial, trivial, trivial, trivial⟩

theorem a89591 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2239.g89591 ⟨trivial, a89590, trivial⟩

theorem a89592 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2239.g89592 ⟨trivial, a89591, trivial, trivial, trivial, trivial, trivial⟩

theorem a89593 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2239.g89593 ⟨a89592, a89589, a89581, trivial⟩

theorem a89594 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2239.g89594 ⟨trivial, trivial, trivial⟩

theorem a89595 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2239.g89595 ⟨trivial, trivial, a89594, trivial⟩

theorem a89596 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2239.g89596 ⟨trivial, trivial, trivial⟩

theorem a89597 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2239.g89597 ⟨trivial, a89596, trivial⟩

theorem a89598 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2239.g89598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89599 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2239.g89599 ⟨a89598, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
