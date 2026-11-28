module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1036
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1037
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1038
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1039
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0254
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0255
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0256
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0257
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0258

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a41440 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1036.g41440 ⟨trivial, trivial, a41439, trivial⟩

theorem a41441 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1036.g41441 ⟨a41440, trivial⟩

theorem a41442 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1036.g41442 ⟨a41441, a41436, trivial⟩

theorem a41443 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1036.g41443 ⟨trivial, trivial, trivial, trivial⟩

theorem a41444 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1036.g41444 ⟨trivial, a41443, trivial, trivial, trivial, trivial, trivial⟩

theorem a41445 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1036.g41445 ⟨a41444, trivial, trivial⟩

theorem a41446 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1036.g41446 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41447 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1036.g41447 ⟨a41446, a41445, trivial⟩

theorem a41448 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1036.g41448 ⟨trivial, a41447, trivial⟩

theorem a41449 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1036.g41449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41450 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1036.g41450 ⟨a41449, a41448, trivial, trivial, trivial⟩

theorem a41451 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1036.g41451 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41452 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1036.g41452 ⟨a41451, trivial, trivial⟩

theorem a41453 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1036.g41453 ⟨trivial, a41452, trivial⟩

theorem a41454 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1036.g41454 ⟨trivial, a41453, trivial⟩

theorem a41455 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1036.g41455 ⟨trivial, a41454, trivial, trivial⟩

theorem a41456 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1036.g41456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41457 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1036.g41457 ⟨a41456, trivial, trivial⟩

theorem a41458 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1036.g41458 ⟨trivial, a41457, trivial⟩

theorem a41459 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1036.g41459 ⟨trivial, a41458, trivial⟩

theorem a41460 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1036.g41460 ⟨trivial, trivial, trivial, trivial⟩

theorem a41461 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1036.g41461 ⟨trivial, trivial, a41460, trivial, trivial, trivial, trivial, trivial⟩

theorem a41462 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1036.g41462 ⟨a41461, a41459, a41455, trivial, trivial⟩

theorem a41463 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1036.g41463 ⟨trivial, a41462, trivial⟩

theorem a41464 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1036.g41464 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41465 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block1036.g41465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a41464, trivial⟩

theorem a41466 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1036.g41466 ⟨a41465, a41463, trivial, trivial, a41450, trivial⟩

theorem a41467 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1036.g41467 ⟨trivial, trivial, trivial⟩

theorem a41468 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1036.g41468 ⟨trivial, trivial, trivial, trivial⟩

theorem a41469 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1036.g41469 ⟨a41468, trivial, a41467, trivial⟩

theorem a41470 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1036.g41470 ⟨trivial, trivial, trivial, trivial⟩

theorem a41471 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1036.g41471 ⟨trivial, trivial, a41470, trivial⟩

theorem a41472 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1036.g41472 ⟨trivial, a41471, trivial⟩

theorem a41473 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1036.g41473 ⟨trivial, trivial, trivial, trivial⟩

theorem a41474 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1036.g41474 ⟨trivial, trivial, trivial, trivial⟩

theorem a41475 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 79 Block1036.g41475 ⟨trivial, a41474, a41473, trivial, trivial, trivial, trivial, trivial⟩

theorem a41476 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1036.g41476 ⟨a41475, a41472, trivial, trivial⟩

theorem a41477 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1036.g41477 ⟨trivial, trivial, trivial, trivial⟩

theorem a41478 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1036.g41478 ⟨trivial, a41477, trivial⟩

theorem a41479 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1036.g41479 ⟨trivial, a41478, trivial⟩

theorem a41480 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1037.g41480 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41481 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1037.g41481 ⟨a41480, a41479, trivial, trivial⟩

theorem a41482 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1037.g41482 ⟨trivial, trivial, trivial, trivial⟩

theorem a41483 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1037.g41483 ⟨trivial, a41482, trivial⟩

theorem a41484 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1037.g41484 ⟨trivial, a41483, trivial⟩

theorem a41485 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1037.g41485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41486 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1037.g41486 ⟨a41485, a41484, trivial, trivial⟩

theorem a41487 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1037.g41487 ⟨trivial, a41486, trivial⟩

theorem a41488 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1037.g41488 ⟨trivial, a41487, a41481, trivial⟩

theorem a41489 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1037.g41489 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41490 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1037.g41490 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41491 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1037.g41491 ⟨trivial, a41490, trivial⟩

theorem a41492 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1037.g41492 ⟨trivial, a41491, trivial, trivial⟩

theorem a41493 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 110 Block1037.g41493 ⟨trivial, trivial, a41492, trivial, trivial, trivial, a41489, trivial⟩

theorem a41494 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1037.g41494 ⟨a41493, a41488, a41476, trivial⟩

theorem a41495 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1037.g41495 ⟨trivial, trivial, trivial, trivial⟩

theorem a41496 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1037.g41496 ⟨trivial, a41495, trivial⟩

theorem a41497 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1037.g41497 ⟨a41496, a41494, trivial⟩

theorem a41498 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1037.g41498 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41499 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1037.g41499 ⟨trivial, a41498, trivial, trivial⟩

theorem a41500 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1037.g41500 ⟨trivial, trivial, trivial, trivial⟩

theorem a41501 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1037.g41501 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41502 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1037.g41502 ⟨trivial, trivial, trivial, trivial⟩

theorem a41503 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1037.g41503 ⟨trivial, a41502, trivial⟩

theorem a41504 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 8 Block1037.g41504 ⟨trivial, a41503, a41501, a41500, trivial⟩

theorem a41505 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1037.g41505 ⟨trivial, a41504, trivial⟩

theorem a41506 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1037.g41506 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41507 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1037.g41507 ⟨a41506, a41505, trivial, trivial, trivial, trivial, a41499, trivial⟩

theorem a41508 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1037.g41508 ⟨a41507, a41497, a41469, trivial, trivial⟩

theorem a41509 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1037.g41509 ⟨trivial, trivial, trivial, trivial⟩

theorem a41510 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1037.g41510 ⟨trivial, trivial, trivial, trivial⟩

theorem a41511 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1037.g41511 ⟨trivial, trivial, a41510, trivial⟩

theorem a41512 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1037.g41512 ⟨trivial, trivial, trivial, trivial⟩

theorem a41513 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1037.g41513 ⟨trivial, a41512, trivial⟩

theorem a41514 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1037.g41514 ⟨trivial, a41513, trivial⟩

theorem a41515 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1037.g41515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41516 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1037.g41516 ⟨a41515, a41514, trivial, trivial⟩

theorem a41517 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1037.g41517 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41518 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1037.g41518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41519 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1037.g41519 ⟨trivial, a41518, trivial⟩

theorem a41520 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1038.g41520 ⟨trivial, a41519, trivial, trivial, trivial, a41517, trivial⟩

theorem a41521 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1038.g41521 ⟨a41520, trivial, a41516, trivial⟩

theorem a41522 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1038.g41522 ⟨trivial, a41521, trivial⟩

theorem a41523 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1038.g41523 ⟨trivial, a41522, a41511, trivial⟩

theorem a41524 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1038.g41524 ⟨trivial, trivial, trivial, trivial⟩

theorem a41525 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1038.g41525 ⟨trivial, a41524, trivial⟩

theorem a41526 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1038.g41526 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41527 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1038.g41527 ⟨a41526, a41525, trivial, trivial⟩

theorem a41528 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1038.g41528 ⟨trivial, trivial, trivial⟩

theorem a41529 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1038.g41529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41530 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1038.g41530 ⟨a41529, a41528, trivial, trivial⟩

theorem a41531 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1038.g41531 ⟨trivial, trivial, a41530, trivial⟩

theorem a41532 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1038.g41532 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41533 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1038.g41533 ⟨trivial, trivial, trivial, trivial⟩

theorem a41534 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 110 Block1038.g41534 ⟨trivial, trivial, a41533, trivial, trivial, trivial, a41532, trivial⟩

theorem a41535 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1038.g41535 ⟨a41534, a41531, a41527, trivial⟩

theorem a41536 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1038.g41536 ⟨trivial, a41535, trivial⟩

theorem a41537 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1038.g41537 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41538 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1038.g41538 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41539 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1038.g41539 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41540 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1038.g41540 ⟨trivial, a41539, trivial⟩

theorem a41541 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1038.g41541 ⟨trivial, a41540, trivial, a41538, trivial⟩

theorem a41542 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1038.g41542 ⟨trivial, a41541, trivial⟩

theorem a41543 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1038.g41543 ⟨trivial, a41542, trivial, trivial⟩

theorem a41544 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1038.g41544 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41545 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1038.g41545 ⟨trivial, a41544, trivial⟩

theorem a41546 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1038.g41546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41547 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1038.g41547 ⟨a41546, a41545, a41543, trivial, trivial, trivial, a41537, trivial⟩

theorem a41548 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1038.g41548 ⟨a41547, a41536, a41523, trivial, trivial⟩

theorem a41549 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1038.g41549 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41550 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1038.g41550 ⟨trivial, a41549, trivial⟩

theorem a41551 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1038.g41551 ⟨a41550, a41548, trivial⟩

theorem a41552 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1038.g41552 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41553 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1038.g41553 ⟨trivial, trivial, trivial, trivial⟩

theorem a41554 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1038.g41554 ⟨trivial, a41553, trivial⟩

theorem a41555 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1038.g41555 ⟨trivial, a41554, trivial, trivial, trivial⟩

theorem a41556 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1038.g41556 ⟨trivial, trivial, trivial, trivial⟩

theorem a41557 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1038.g41557 ⟨trivial, a41556, trivial⟩

theorem a41558 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 17 Block1038.g41558 ⟨trivial, a41557, a41555, a41552, trivial, trivial⟩

theorem a41559 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1038.g41559 ⟨trivial, trivial, trivial, trivial⟩

theorem a41560 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1039.g41560 ⟨trivial, trivial, trivial, a41559, trivial⟩

theorem a41561 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1039.g41561 ⟨trivial, a41560, trivial⟩

theorem a41562 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1039.g41562 ⟨trivial, a41561, trivial, trivial, trivial, trivial⟩

theorem a41563 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1039.g41563 ⟨trivial, a41562, trivial⟩

theorem a41564 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1039.g41564 ⟨trivial, a41563, trivial, trivial, trivial, trivial, a41558, trivial⟩

theorem a41565 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1039.g41565 ⟨a41564, a41551, a41509, a41508, trivial⟩

theorem a41566 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1039.g41566 ⟨a41565, trivial⟩

theorem a41567 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1039.g41567 ⟨trivial, trivial, trivial, trivial⟩

theorem a41568 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1039.g41568 ⟨trivial, trivial, trivial, trivial⟩

theorem a41569 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1039.g41569 ⟨trivial, a41568, a41567, trivial⟩

theorem a41570 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1039.g41570 ⟨trivial, a41569, trivial⟩

theorem a41571 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1039.g41571 ⟨trivial, a41570, trivial, trivial, trivial, trivial⟩

theorem a41572 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1039.g41572 ⟨trivial, trivial, trivial, trivial⟩

theorem a41573 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1039.g41573 ⟨trivial, trivial, a41572, trivial⟩

theorem a41574 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1039.g41574 ⟨trivial, a41573, trivial⟩

theorem a41575 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1039.g41575 ⟨trivial, a41574, trivial, trivial⟩

theorem a41576 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1039.g41576 ⟨trivial, trivial, trivial, trivial⟩

theorem a41577 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1039.g41577 ⟨trivial, trivial, a41576, trivial⟩

theorem a41578 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1039.g41578 ⟨trivial, a41577, trivial⟩

theorem a41579 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 19 Block1039.g41579 ⟨trivial, a41578, a41575, trivial, trivial, trivial⟩

theorem a41580 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1039.g41580 ⟨trivial, a41579, trivial⟩

theorem a41581 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1039.g41581 ⟨trivial, a41580, trivial, trivial, trivial, a41571, trivial⟩

theorem a41582 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1039.g41582 ⟨a41581, trivial⟩

theorem a41583 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1039.g41583 ⟨a41582, a41566, trivial, trivial, trivial, a41466, trivial⟩

theorem a41584 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1039.g41584 ⟨a41583, a41442, a41302, trivial, trivial, a41296, trivial⟩

theorem a41585 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1039.g41585 ⟨a41584, a41214, trivial, trivial, a41071, trivial⟩

theorem a41586 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1039.g41586 ⟨a41585, trivial, trivial, a40941, trivial⟩

theorem a41587 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1039.g41587 ⟨a41586, a40708, trivial⟩

theorem a41588 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1039.g41588 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41589 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1039.g41589 ⟨a41588, trivial, trivial, trivial⟩

theorem a41590 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1039.g41590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41591 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1039.g41591 ⟨a41590, a41589, trivial⟩

theorem a41592 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1039.g41592 ⟨trivial, a41591, trivial⟩

theorem a41593 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1039.g41593 ⟨trivial, trivial, trivial, trivial⟩

theorem a41594 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1039.g41594 ⟨trivial, a41593, trivial⟩

theorem a41595 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1039.g41595 ⟨trivial, a41594, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41596 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1039.g41596 ⟨a41595, a41592, trivial, trivial, trivial⟩

theorem a41597 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1039.g41597 ⟨a41596, trivial, trivial⟩

theorem a41598 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1039.g41598 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41599 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1039.g41599 ⟨a41598, a41597, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
