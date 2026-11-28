module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0136
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0137
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0138
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0139
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0033

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a5440 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0136.g5440 ⟨a5439, a5437, trivial, trivial, a5435, trivial⟩

theorem a5441 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0136.g5441 ⟨a5440, a5431, trivial, trivial⟩

theorem a5442 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0136.g5442 ⟨a5441, a5428, trivial⟩

theorem a5443 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0136.g5443 ⟨trivial, trivial, trivial, trivial⟩

theorem a5444 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0136.g5444 ⟨trivial, a5443, trivial⟩

theorem a5445 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0136.g5445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5446 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0136.g5446 ⟨a5445, a5444, trivial, trivial, trivial, trivial⟩

theorem a5447 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0136.g5447 ⟨a5446, trivial, trivial, trivial⟩

theorem a5448 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0136.g5448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5449 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0136.g5449 ⟨a5448, trivial, trivial, trivial⟩

theorem a5450 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0136.g5450 ⟨trivial, trivial, trivial⟩

theorem a5451 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0136.g5451 ⟨trivial, a5450, trivial⟩

theorem a5452 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0136.g5452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5453 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0136.g5453 ⟨a5452, a5451, trivial, trivial, trivial⟩

theorem a5454 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0136.g5454 ⟨trivial, a5453, trivial⟩

theorem a5455 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0136.g5455 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5456 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0136.g5456 ⟨trivial, a5455, trivial⟩

theorem a5457 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0136.g5457 ⟨trivial, a5456, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5458 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0136.g5458 ⟨a5457, a5454, trivial, trivial, a5449, trivial⟩

theorem a5459 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0136.g5459 ⟨a5458, a5447, trivial⟩

theorem a5460 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0136.g5460 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5461 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0136.g5461 ⟨a5460, trivial, trivial, trivial, trivial⟩

theorem a5462 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0136.g5462 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5463 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0136.g5463 ⟨a5462, trivial, trivial, trivial, trivial⟩

theorem a5464 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0136.g5464 ⟨trivial, a5463, trivial⟩

theorem a5465 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0136.g5465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5466 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0136.g5466 ⟨a5465, a5464, a5461, trivial⟩

theorem a5467 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 4, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0136.g5467 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5468 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0136.g5468 ⟨a5467, trivial, trivial, trivial, trivial⟩

theorem a5469 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0136.g5469 ⟨trivial, a5468, trivial⟩

theorem a5470 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0136.g5470 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5471 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0136.g5471 ⟨a5470, a5469, trivial, trivial, trivial⟩

theorem a5472 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0136.g5472 ⟨trivial, a5471, trivial⟩

theorem a5473 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0136.g5473 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5474 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0136.g5474 ⟨trivial, a5473, trivial⟩

theorem a5475 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0136.g5475 ⟨trivial, a5474, trivial, trivial, trivial⟩

theorem a5476 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0136.g5476 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5477 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0136.g5477 ⟨trivial, a5476, trivial⟩

theorem a5478 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0136.g5478 ⟨trivial, a5477, trivial, trivial, trivial, a5475, trivial⟩

theorem a5479 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0136.g5479 ⟨a5478, a5472, trivial, trivial, trivial, a5466, trivial⟩

theorem a5480 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0137.g5480 ⟨a5479, trivial, a5459, trivial⟩

theorem a5481 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0137.g5481 ⟨a5480, a5442, trivial⟩

theorem a5482 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0137.g5482 ⟨trivial, trivial, trivial⟩

theorem a5483 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0137.g5483 ⟨trivial, trivial, trivial, trivial⟩

theorem a5484 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0137.g5484 ⟨a5483, a5482, trivial⟩

theorem a5485 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0137.g5485 ⟨trivial, a5484, trivial⟩

theorem a5486 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0137.g5486 ⟨a5485, a5481, trivial⟩

theorem a5487 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0137.g5487 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5488 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0137.g5488 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5489 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0137.g5489 ⟨trivial, trivial, trivial, trivial, a5488, trivial⟩

theorem a5490 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0137.g5490 ⟨a5489, trivial, trivial, trivial⟩

theorem a5491 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0137.g5491 ⟨trivial, a5490, trivial⟩

theorem a5492 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0137.g5492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5493 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0137.g5493 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5494 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0137.g5494 ⟨trivial, a5493, trivial⟩

theorem a5495 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0137.g5495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5496 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0137.g5496 ⟨a5495, a5494, trivial, a5492, trivial⟩

theorem a5497 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0137.g5497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5498 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0137.g5498 ⟨a5497, trivial, trivial, trivial, trivial⟩

theorem a5499 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0137.g5499 ⟨trivial, a5498, trivial⟩

theorem a5500 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0137.g5500 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5501 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0137.g5501 ⟨trivial, trivial, trivial, trivial, trivial, a5500, trivial⟩

theorem a5502 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0137.g5502 ⟨a5501, a5499, trivial, trivial, trivial, a5496, trivial⟩

theorem a5503 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0137.g5503 ⟨a5502, a5491, a5487, trivial, trivial⟩

theorem a5504 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0137.g5504 ⟨trivial, trivial, trivial, trivial⟩

theorem a5505 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0137.g5505 ⟨trivial, a5504, trivial⟩

theorem a5506 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0137.g5506 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5507 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0137.g5507 ⟨a5506, a5505, trivial, trivial, trivial⟩

theorem a5508 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0137.g5508 ⟨trivial, a5507, trivial⟩

theorem a5509 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0137.g5509 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5510 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0137.g5510 ⟨trivial, a5509, trivial⟩

theorem a5511 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0137.g5511 ⟨trivial, a5510, trivial, trivial, trivial, trivial, trivial⟩

theorem a5512 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0137.g5512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5513 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0137.g5513 ⟨trivial, a5512, trivial⟩

theorem a5514 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0137.g5514 ⟨trivial, a5513, trivial, trivial, trivial, trivial, a5511, trivial⟩

theorem a5515 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0137.g5515 ⟨a5514, a5508, trivial, trivial, trivial⟩

theorem a5516 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0137.g5516 ⟨a5515, a5503, trivial⟩

theorem a5517 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0137.g5517 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5518 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0137.g5518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5519 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0137.g5519 ⟨trivial, a5518, trivial⟩

theorem a5520 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0138.g5520 ⟨trivial, a5519, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5521 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0138.g5521 ⟨a5520, trivial, a5517, trivial, trivial⟩

theorem a5522 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0138.g5522 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5523 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0138.g5523 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5524 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0138.g5524 ⟨trivial, a5523, trivial⟩

theorem a5525 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0138.g5525 ⟨trivial, a5524, trivial, trivial, trivial, a5522, trivial⟩

theorem a5526 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0138.g5526 ⟨a5525, a5521, trivial⟩

theorem a5527 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0138.g5527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5528 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0138.g5528 ⟨a5527, trivial, trivial, trivial, trivial⟩

theorem a5529 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0138.g5529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5530 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0138.g5530 ⟨a5529, trivial, trivial, trivial⟩

theorem a5531 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0138.g5531 ⟨trivial, a5530, trivial⟩

theorem a5532 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0138.g5532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5533 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0138.g5533 ⟨a5532, a5531, a5528, trivial⟩

theorem a5534 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0138.g5534 ⟨trivial, a5533, trivial⟩

theorem a5535 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0138.g5535 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5536 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0138.g5536 ⟨trivial, trivial, trivial⟩

theorem a5537 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0138.g5537 ⟨trivial, a5536, a5535, trivial⟩

theorem a5538 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0138.g5538 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5539 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0138.g5539 ⟨trivial, a5538, trivial⟩

theorem a5540 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0138.g5540 ⟨trivial, a5539, trivial, trivial, trivial⟩

theorem a5541 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0138.g5541 ⟨trivial, a5540, trivial⟩

theorem a5542 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0138.g5542 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5543 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0138.g5543 ⟨a5542, a5541, trivial, trivial, trivial, trivial, trivial, a5537, trivial⟩

theorem a5544 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0138.g5544 ⟨a5543, a5534, trivial, trivial, a5526, trivial⟩

theorem a5545 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0138.g5545 ⟨a5544, a5516, trivial⟩

theorem a5546 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0138.g5546 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5547 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0138.g5547 ⟨a5546, trivial, trivial⟩

theorem a5548 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0138.g5548 ⟨trivial, a5547, trivial⟩

theorem a5549 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0138.g5549 ⟨trivial, a5548, trivial, trivial⟩

theorem a5550 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0138.g5550 ⟨trivial, trivial, trivial⟩

theorem a5551 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0138.g5551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5552 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0138.g5552 ⟨a5551, trivial, trivial, trivial⟩

theorem a5553 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0138.g5553 ⟨trivial, a5552, trivial⟩

theorem a5554 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0138.g5554 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5555 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0138.g5555 ⟨trivial, trivial, trivial⟩

theorem a5556 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0138.g5556 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5557 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0138.g5557 ⟨a5556, a5555, trivial, trivial, a5554, trivial⟩

theorem a5558 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0138.g5558 ⟨a5557, a5553, trivial, trivial, trivial⟩

theorem a5559 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0138.g5559 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5560 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0139.g5560 ⟨a5559, trivial, trivial, trivial, trivial, trivial⟩

theorem a5561 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0139.g5561 ⟨trivial, a5560, trivial⟩

theorem a5562 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0139.g5562 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5563 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0139.g5563 ⟨trivial, trivial, trivial, trivial, trivial, a5562, trivial⟩

theorem a5564 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0139.g5564 ⟨a5563, a5561, trivial, trivial, trivial⟩

theorem a5565 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0139.g5565 ⟨a5564, a5558, trivial⟩

theorem a5566 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0139.g5566 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5567 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0139.g5567 ⟨a5566, trivial, trivial, trivial⟩

theorem a5568 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0139.g5568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5569 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0139.g5569 ⟨a5568, trivial, trivial, trivial⟩

theorem a5570 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0139.g5570 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5571 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0139.g5571 ⟨trivial, a5570, trivial⟩

theorem a5572 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0139.g5572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5573 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0139.g5573 ⟨a5572, a5571, trivial, trivial, a5569, trivial⟩

theorem a5574 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0139.g5574 ⟨a5573, a5567, trivial⟩

theorem a5575 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0139.g5575 ⟨trivial, a5574, trivial⟩

theorem a5576 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0139.g5576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5577 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0139.g5577 ⟨a5576, trivial, trivial, trivial, trivial⟩

theorem a5578 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0139.g5578 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5579 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0139.g5579 ⟨trivial, a5578, trivial⟩

theorem a5580 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0139.g5580 ⟨trivial, a5579, trivial, trivial, trivial, trivial, trivial⟩

theorem a5581 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0139.g5581 ⟨a5580, a5577, trivial⟩

theorem a5582 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0139.g5582 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5583 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0139.g5583 ⟨trivial, a5582, trivial⟩

theorem a5584 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0139.g5584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5585 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0139.g5585 ⟨a5584, a5583, trivial, trivial⟩

theorem a5586 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0139.g5586 ⟨trivial, a5585, trivial⟩

theorem a5587 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0139.g5587 ⟨trivial, trivial, trivial, trivial⟩

theorem a5588 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0139.g5588 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5589 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0139.g5589 ⟨trivial, a5588, trivial⟩

theorem a5590 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0139.g5590 ⟨trivial, a5589, trivial, trivial, trivial, trivial, a5587, trivial⟩

theorem a5591 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0139.g5591 ⟨a5590, a5586, trivial, trivial, a5581, trivial⟩

theorem a5592 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0139.g5592 ⟨a5591, a5575, a5565, trivial⟩

theorem a5593 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0139.g5593 ⟨trivial, trivial, trivial⟩

theorem a5594 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0139.g5594 ⟨trivial, trivial, a5593, trivial⟩

theorem a5595 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0139.g5595 ⟨trivial, a5594, trivial⟩

theorem a5596 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0139.g5596 ⟨a5595, a5592, trivial⟩

theorem a5597 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0139.g5597 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5598 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0139.g5598 ⟨trivial, a5597, trivial⟩

theorem a5599 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0139.g5599 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
