module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0960
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0961
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0962
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0963
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0239

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a38400 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0960.g38400 ⟨trivial, a38399, trivial⟩

theorem a38401 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0960.g38401 ⟨trivial, a38400, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38402 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0960.g38402 ⟨a38401, a38398, trivial, trivial⟩

theorem a38403 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0960.g38403 ⟨trivial, a38402, trivial⟩

theorem a38404 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0960.g38404 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38405 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0960.g38405 ⟨trivial, a38404, trivial⟩

theorem a38406 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0960.g38406 ⟨trivial, a38405, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38407 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0960.g38407 ⟨a38406, a38403, trivial, trivial, trivial, a38394, trivial⟩

theorem a38408 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0960.g38408 ⟨a38407, a38389, a38360, trivial⟩

theorem a38409 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0960.g38409 ⟨trivial, trivial, trivial, trivial⟩

theorem a38410 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0960.g38410 ⟨trivial, a38409, trivial⟩

theorem a38411 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0960.g38411 ⟨a38410, a38408, trivial⟩

theorem a38412 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0960.g38412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38413 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0960.g38413 ⟨a38412, trivial, trivial⟩

theorem a38414 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0960.g38414 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38415 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0960.g38415 ⟨a38414, trivial, trivial⟩

theorem a38416 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0960.g38416 ⟨trivial, a38415, trivial⟩

theorem a38417 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0960.g38417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38418 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0960.g38418 ⟨a38417, a38416, a38413, trivial⟩

theorem a38419 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0960.g38419 ⟨trivial, trivial, trivial, trivial⟩

theorem a38420 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0960.g38420 ⟨trivial, trivial, trivial, trivial⟩

theorem a38421 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0960.g38421 ⟨a38420, trivial, a38419, trivial⟩

theorem a38422 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0960.g38422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38423 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0960.g38423 ⟨a38422, trivial, trivial, trivial⟩

theorem a38424 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0960.g38424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38425 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0960.g38425 ⟨a38424, a38423, trivial⟩

theorem a38426 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0960.g38426 ⟨trivial, a38425, trivial⟩

theorem a38427 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0960.g38427 ⟨trivial, trivial, trivial, trivial⟩

theorem a38428 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0960.g38428 ⟨trivial, a38427, trivial⟩

theorem a38429 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0960.g38429 ⟨trivial, a38428, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38430 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0960.g38430 ⟨a38429, a38426, trivial, trivial⟩

theorem a38431 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0960.g38431 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38432 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0960.g38432 ⟨a38431, trivial, trivial, trivial⟩

theorem a38433 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0960.g38433 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38434 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0960.g38434 ⟨a38433, a38432, trivial⟩

theorem a38435 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0960.g38435 ⟨trivial, a38434, trivial⟩

theorem a38436 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0960.g38436 ⟨trivial, trivial, trivial, trivial⟩

theorem a38437 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0960.g38437 ⟨trivial, trivial, trivial, trivial⟩

theorem a38438 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0960.g38438 ⟨trivial, a38437, trivial⟩

theorem a38439 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0960.g38439 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38440 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 15 Block0961.g38440 ⟨a38439, a38438, a38436, trivial, trivial, trivial, trivial, trivial⟩

theorem a38441 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0961.g38441 ⟨a38440, a38435, trivial, trivial⟩

theorem a38442 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0961.g38442 ⟨trivial, a38441, trivial⟩

theorem a38443 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0961.g38443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38444 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0961.g38444 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38445 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0961.g38445 ⟨trivial, a38444, trivial⟩

theorem a38446 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0961.g38446 ⟨trivial, a38445, trivial, trivial, trivial, trivial, a38443, trivial⟩

theorem a38447 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0961.g38447 ⟨a38446, a38442, trivial, a38430, trivial⟩

theorem a38448 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0961.g38448 ⟨trivial, a38447, trivial⟩

theorem a38449 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0961.g38449 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38450 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0961.g38450 ⟨trivial, trivial, trivial, trivial⟩

theorem a38451 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0961.g38451 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38452 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0961.g38452 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38453 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0961.g38453 ⟨trivial, a38452, trivial⟩

theorem a38454 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0961.g38454 ⟨trivial, a38453, trivial, trivial, a38451, trivial⟩

theorem a38455 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0961.g38455 ⟨trivial, a38454, trivial⟩

theorem a38456 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0961.g38456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38457 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0961.g38457 ⟨a38456, a38455, trivial, a38450, trivial, trivial, a38449, trivial⟩

theorem a38458 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0961.g38458 ⟨a38457, a38448, a38421, trivial, trivial, a38418, trivial⟩

theorem a38459 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0961.g38459 ⟨a38458, a38411, trivial, trivial, a38347, trivial⟩

theorem a38460 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0961.g38460 ⟨a38459, a38311, trivial⟩

theorem a38461 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0961.g38461 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38462 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0961.g38462 ⟨a38461, trivial, trivial⟩

theorem a38463 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0961.g38463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38464 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0961.g38464 ⟨a38463, trivial, trivial⟩

theorem a38465 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0961.g38465 ⟨trivial, trivial, trivial, trivial⟩

theorem a38466 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0961.g38466 ⟨trivial, a38465, trivial⟩

theorem a38467 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0961.g38467 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38468 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0961.g38468 ⟨a38467, a38466, trivial, trivial, a38464, trivial⟩

theorem a38469 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0961.g38469 ⟨a38468, a38462, trivial⟩

theorem a38470 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0961.g38470 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38471 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0961.g38471 ⟨a38470, trivial, trivial⟩

theorem a38472 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0961.g38472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38473 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0961.g38473 ⟨a38472, trivial, trivial⟩

theorem a38474 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0961.g38474 ⟨trivial, a38473, trivial⟩

theorem a38475 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0961.g38475 ⟨trivial, trivial, trivial, trivial⟩

theorem a38476 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0961.g38476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a38475, trivial⟩

theorem a38477 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0961.g38477 ⟨a38476, a38474, a38471, trivial⟩

theorem a38478 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0961.g38478 ⟨trivial, trivial, trivial, trivial⟩

theorem a38479 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0961.g38479 ⟨trivial, trivial, trivial, trivial⟩

theorem a38480 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0962.g38480 ⟨trivial, a38479, trivial⟩

theorem a38481 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0962.g38481 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38482 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0962.g38482 ⟨a38481, a38480, a38478, trivial⟩

theorem a38483 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0962.g38483 ⟨trivial, a38482, trivial⟩

theorem a38484 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0962.g38484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38485 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0962.g38485 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38486 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0962.g38486 ⟨trivial, a38485, trivial⟩

theorem a38487 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0962.g38487 ⟨trivial, a38486, trivial, trivial, trivial, trivial, a38484, trivial⟩

theorem a38488 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0962.g38488 ⟨a38487, a38483, trivial, trivial, trivial, a38477, trivial⟩

theorem a38489 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0962.g38489 ⟨a38488, a38469, trivial⟩

theorem a38490 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0962.g38490 ⟨trivial, trivial, trivial⟩

theorem a38491 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0962.g38491 ⟨a38490, trivial⟩

theorem a38492 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0962.g38492 ⟨a38491, a38489, trivial⟩

theorem a38493 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0962.g38493 ⟨trivial, trivial, trivial⟩

theorem a38494 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0962.g38494 ⟨trivial, trivial, trivial⟩

theorem a38495 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0962.g38495 ⟨a38494, trivial⟩

theorem a38496 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0962.g38496 ⟨trivial, a38495, a38493, trivial⟩

theorem a38497 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0962.g38497 ⟨a38496, a38492, trivial⟩

theorem a38498 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0962.g38498 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38499 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0962.g38499 ⟨trivial, a38498, trivial⟩

theorem a38500 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0962.g38500 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38501 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0962.g38501 ⟨a38500, a38499, trivial⟩

theorem a38502 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0962.g38502 ⟨trivial, a38501, trivial⟩

theorem a38503 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0962.g38503 ⟨trivial, trivial, trivial, trivial⟩

theorem a38504 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0962.g38504 ⟨trivial, trivial, trivial, trivial⟩

theorem a38505 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0962.g38505 ⟨trivial, a38504, trivial⟩

theorem a38506 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0962.g38506 ⟨trivial, a38505, trivial⟩

theorem a38507 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0962.g38507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38508 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0962.g38508 ⟨a38507, a38506, trivial, trivial, trivial, a38503, trivial⟩

theorem a38509 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0962.g38509 ⟨a38508, a38502, trivial⟩

theorem a38510 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0962.g38510 ⟨trivial, trivial, trivial, trivial⟩

theorem a38511 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0962.g38511 ⟨trivial, a38510, trivial⟩

theorem a38512 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0962.g38512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38513 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0962.g38513 ⟨a38512, a38511, trivial, trivial⟩

theorem a38514 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0962.g38514 ⟨trivial, trivial, trivial, trivial⟩

theorem a38515 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0962.g38515 ⟨trivial, trivial, trivial, trivial⟩

theorem a38516 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0962.g38516 ⟨trivial, a38515, trivial⟩

theorem a38517 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0962.g38517 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38518 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0962.g38518 ⟨trivial, trivial, trivial, trivial, trivial, a38517, trivial⟩

theorem a38519 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0962.g38519 ⟨a38518, a38516, a38514, trivial⟩

theorem a38520 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0963.g38520 ⟨trivial, a38519, trivial⟩

theorem a38521 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0963.g38521 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38522 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0963.g38522 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38523 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0963.g38523 ⟨trivial, a38522, trivial⟩

theorem a38524 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0963.g38524 ⟨trivial, a38523, trivial, trivial, trivial, trivial, a38521, trivial⟩

theorem a38525 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0963.g38525 ⟨a38524, a38520, a38513, trivial⟩

theorem a38526 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0963.g38526 ⟨a38525, trivial⟩

theorem a38527 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0963.g38527 ⟨trivial, a38526, trivial⟩

theorem a38528 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0963.g38528 ⟨trivial, trivial, trivial⟩

theorem a38529 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0963.g38529 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38530 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0963.g38530 ⟨a38529, a38528, trivial⟩

theorem a38531 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0963.g38531 ⟨trivial, trivial, trivial, trivial⟩

theorem a38532 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0963.g38532 ⟨trivial, a38531, trivial⟩

theorem a38533 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0963.g38533 ⟨trivial, a38532, trivial, trivial, trivial, trivial, trivial⟩

theorem a38534 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0963.g38534 ⟨a38533, a38530, trivial⟩

theorem a38535 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0963.g38535 ⟨trivial, a38534, trivial⟩

theorem a38536 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0963.g38536 ⟨trivial, trivial, trivial⟩

theorem a38537 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0963.g38537 ⟨trivial, trivial, trivial⟩

theorem a38538 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0963.g38538 ⟨trivial, a38537, trivial⟩

theorem a38539 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0963.g38539 ⟨trivial, a38538, a38536, trivial⟩

theorem a38540 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0963.g38540 ⟨trivial, trivial, trivial, trivial⟩

theorem a38541 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0963.g38541 ⟨trivial, trivial, trivial, trivial⟩

theorem a38542 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0963.g38542 ⟨trivial, a38541, trivial⟩

theorem a38543 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0963.g38543 ⟨trivial, a38542, a38540, trivial⟩

theorem a38544 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0963.g38544 ⟨a38543, trivial⟩

theorem a38545 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0963.g38545 ⟨trivial, a38544, trivial, trivial, trivial, a38539, trivial⟩

theorem a38546 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0963.g38546 ⟨a38545, a38535, a38527, trivial, trivial, a38509, trivial⟩

theorem a38547 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0963.g38547 ⟨a38546, a38497, trivial, trivial⟩

theorem a38548 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0963.g38548 ⟨a38547, trivial, trivial⟩

theorem a38549 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0963.g38549 ⟨trivial, trivial, trivial⟩

theorem a38550 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0963.g38550 ⟨trivial, a38549, trivial⟩

theorem a38551 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0963.g38551 ⟨trivial, a38550, trivial⟩

theorem a38552 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0963.g38552 ⟨trivial, trivial, a38551, trivial⟩

theorem a38553 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0963.g38553 ⟨trivial, trivial, trivial⟩

theorem a38554 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0963.g38554 ⟨trivial, a38553, trivial⟩

theorem a38555 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0963.g38555 ⟨trivial, a38554, trivial, trivial⟩

theorem a38556 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0963.g38556 ⟨trivial, a38555, trivial⟩

theorem a38557 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0963.g38557 ⟨trivial, trivial, trivial, trivial⟩

theorem a38558 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0963.g38558 ⟨trivial, a38557, trivial⟩

theorem a38559 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0963.g38559 ⟨trivial, a38558, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
