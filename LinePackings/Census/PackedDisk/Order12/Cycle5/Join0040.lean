module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0160
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0161
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0162
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0163
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0039

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a6400 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0160.g6400 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6401 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6401 ⟨trivial, a6400, trivial⟩

theorem a6402 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0160.g6402 ⟨trivial, trivial, a6401, trivial⟩

theorem a6403 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0160.g6403 ⟨trivial, trivial, trivial, trivial⟩

theorem a6404 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6404 ⟨trivial, a6403, trivial⟩

theorem a6405 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0160.g6405 ⟨trivial, a6404, trivial, trivial, trivial, trivial, trivial, a6402, trivial⟩

theorem a6406 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0160.g6406 ⟨a6405, trivial, a6399, trivial, trivial⟩

theorem a6407 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0160.g6407 ⟨trivial, trivial, trivial⟩

theorem a6408 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6408 ⟨trivial, a6407, trivial⟩

theorem a6409 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0160.g6409 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6410 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0160.g6410 ⟨a6409, a6408, trivial, trivial, trivial⟩

theorem a6411 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6411 ⟨trivial, a6410, trivial⟩

theorem a6412 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6412 ⟨trivial, a6411, trivial⟩

theorem a6413 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0160.g6413 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6414 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0160.g6414 ⟨a6413, trivial, trivial, trivial⟩

theorem a6415 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0160.g6415 ⟨a6414, trivial⟩

theorem a6416 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0160.g6416 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6417 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0160.g6417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a6416, trivial⟩

theorem a6418 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0160.g6418 ⟨a6417, a6415, a6412, trivial, trivial, trivial, a6406, trivial⟩

theorem a6419 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0160.g6419 ⟨a6418, a6398, trivial, trivial⟩

theorem a6420 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0160.g6420 ⟨trivial, trivial, trivial, trivial⟩

theorem a6421 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6421 ⟨trivial, a6420, trivial⟩

theorem a6422 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0160.g6422 ⟨a6421, a6419, trivial⟩

theorem a6423 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0160.g6423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6424 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0160.g6424 ⟨a6423, trivial, trivial, trivial⟩

theorem a6425 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0160.g6425 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6426 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0160.g6426 ⟨a6425, trivial, trivial, trivial⟩

theorem a6427 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6427 ⟨trivial, a6426, trivial⟩

theorem a6428 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0160.g6428 ⟨trivial, a6427, trivial, a6424, trivial⟩

theorem a6429 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0160.g6429 ⟨a6428, a6422, a6387, trivial⟩

theorem a6430 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0160.g6430 ⟨trivial, trivial, trivial⟩

theorem a6431 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6431 ⟨trivial, a6430, trivial⟩

theorem a6432 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0160.g6432 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6433 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6433 ⟨trivial, a6432, trivial⟩

theorem a6434 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0160.g6434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6435 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0160.g6435 ⟨a6434, trivial, a6433, trivial⟩

theorem a6436 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0160.g6436 ⟨trivial, trivial, trivial⟩

theorem a6437 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6437 ⟨trivial, a6436, trivial⟩

theorem a6438 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0160.g6438 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6439 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0160.g6439 ⟨trivial, trivial, trivial, trivial, trivial, a6438, trivial⟩

theorem a6440 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0161.g6440 ⟨a6439, a6437, trivial, trivial, trivial, a6435, trivial⟩

theorem a6441 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0161.g6441 ⟨a6440, a6431, trivial, trivial⟩

theorem a6442 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0161.g6442 ⟨trivial, trivial, trivial⟩

theorem a6443 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0161.g6443 ⟨trivial, trivial, trivial⟩

theorem a6444 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0161.g6444 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6445 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0161.g6445 ⟨a6444, trivial, a6443, trivial⟩

theorem a6446 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0161.g6446 ⟨trivial, trivial, trivial⟩

theorem a6447 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0161.g6447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6448 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0161.g6448 ⟨trivial, trivial, trivial, trivial, trivial, a6447, trivial⟩

theorem a6449 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0161.g6449 ⟨a6448, a6446, trivial, trivial, trivial, a6445, trivial⟩

theorem a6450 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0161.g6450 ⟨a6449, a6442, trivial, trivial⟩

theorem a6451 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6451 ⟨trivial, a6450, trivial⟩

theorem a6452 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0161.g6452 ⟨trivial, trivial, trivial, trivial⟩

theorem a6453 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0161.g6453 ⟨trivial, trivial, trivial, a6452, trivial⟩

theorem a6454 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0161.g6454 ⟨a6453, a6451, trivial, a6441, trivial⟩

theorem a6455 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0161.g6455 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6456 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6456 ⟨trivial, a6455, trivial⟩

theorem a6457 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6457 ⟨trivial, a6456, trivial⟩

theorem a6458 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6458 ⟨trivial, a6457, trivial⟩

theorem a6459 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6459 ⟨trivial, a6458, trivial⟩

theorem a6460 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6460 ⟨trivial, a6459, trivial⟩

theorem a6461 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0161.g6461 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6462 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0161.g6462 ⟨a6461, a6460, trivial, trivial⟩

theorem a6463 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0161.g6463 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6464 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0161.g6464 ⟨trivial, trivial, trivial, trivial⟩

theorem a6465 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6465 ⟨trivial, a6464, trivial⟩

theorem a6466 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0161.g6466 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6467 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 4 Block0161.g6467 ⟨a6466, a6465, trivial, a6463, a6462, trivial⟩

theorem a6468 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0161.g6468 ⟨a6467, a6454, trivial⟩

theorem a6469 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0161.g6469 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6470 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0161.g6470 ⟨a6469, trivial, trivial, trivial, trivial, trivial⟩

theorem a6471 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6471 ⟨trivial, a6470, trivial⟩

theorem a6472 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6472 ⟨trivial, a6471, trivial⟩

theorem a6473 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6473 ⟨trivial, a6472, trivial⟩

theorem a6474 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0161.g6474 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6475 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6475 ⟨trivial, a6474, trivial⟩

theorem a6476 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6476 ⟨trivial, a6475, trivial⟩

theorem a6477 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6477 ⟨trivial, a6476, trivial⟩

theorem a6478 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6478 ⟨trivial, a6477, trivial⟩

theorem a6479 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0161.g6479 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6480 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0162.g6480 ⟨a6479, a6478, trivial, a6473, trivial⟩

theorem a6481 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0162.g6481 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6482 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6482 ⟨trivial, a6481, trivial⟩

theorem a6483 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6483 ⟨trivial, a6482, trivial⟩

theorem a6484 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6484 ⟨trivial, a6483, trivial⟩

theorem a6485 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0162.g6485 ⟨trivial, trivial, trivial, trivial, a6484, trivial⟩

theorem a6486 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0162.g6486 ⟨a6485, a6480, trivial⟩

theorem a6487 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0162.g6487 ⟨trivial, trivial, trivial, trivial⟩

theorem a6488 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0162.g6488 ⟨trivial, a6487, trivial, trivial, trivial, trivial⟩

theorem a6489 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0162.g6489 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6490 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6490 ⟨trivial, a6489, trivial⟩

theorem a6491 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0162.g6491 ⟨trivial, a6490, trivial, a6488, trivial⟩

theorem a6492 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6492 ⟨trivial, a6491, trivial⟩

theorem a6493 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0162.g6493 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6494 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0162.g6494 ⟨a6493, trivial, a6492, trivial⟩

theorem a6495 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0162.g6495 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6496 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6496 ⟨trivial, a6495, trivial⟩

theorem a6497 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0162.g6497 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6498 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0162.g6498 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6499 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0162.g6499 ⟨trivial, trivial, trivial, a6498, trivial⟩

theorem a6500 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6500 ⟨trivial, a6499, trivial⟩

theorem a6501 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0162.g6501 ⟨trivial, trivial, a6500, trivial⟩

theorem a6502 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6502 ⟨trivial, a6501, trivial⟩

theorem a6503 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0162.g6503 ⟨trivial, trivial, trivial⟩

theorem a6504 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0162.g6504 ⟨trivial, trivial, a6503, trivial⟩

theorem a6505 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 510 Block0162.g6505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a6504, trivial⟩

theorem a6506 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 38 Block0162.g6506 ⟨a6505, a6502, trivial, a6497, a6496, trivial, trivial, a6494, trivial⟩

theorem a6507 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0162.g6507 ⟨a6506, trivial, a6486, trivial, trivial⟩

theorem a6508 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0162.g6508 ⟨trivial, trivial, trivial⟩

theorem a6509 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0162.g6509 ⟨trivial, trivial, trivial⟩

theorem a6510 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6510 ⟨trivial, a6509, trivial⟩

theorem a6511 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0162.g6511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6512 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0162.g6512 ⟨a6511, a6510, trivial, trivial, trivial⟩

theorem a6513 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0162.g6513 ⟨trivial, trivial, trivial⟩

theorem a6514 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6514 ⟨trivial, a6513, trivial⟩

theorem a6515 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0162.g6515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6516 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0162.g6516 ⟨a6515, a6514, trivial, trivial, trivial⟩

theorem a6517 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6517 ⟨trivial, a6516, trivial⟩

theorem a6518 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0162.g6518 ⟨trivial, a6517, trivial, a6512, trivial⟩

theorem a6519 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0162.g6519 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6520 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0163.g6520 ⟨a6519, a6518, trivial⟩

theorem a6521 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0163.g6521 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6522 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0163.g6522 ⟨a6521, trivial, trivial, trivial⟩

theorem a6523 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 5, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0163.g6523 ⟨trivial, trivial, trivial, trivial⟩

theorem a6524 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0163.g6524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a6523, trivial⟩

theorem a6525 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0163.g6525 ⟨a6524, trivial, trivial, trivial⟩

theorem a6526 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6526 ⟨trivial, a6525, trivial⟩

theorem a6527 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0163.g6527 ⟨trivial, a6526, trivial, a6522, trivial⟩

theorem a6528 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0163.g6528 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6529 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6529 ⟨trivial, a6528, trivial⟩

theorem a6530 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6530 ⟨trivial, a6529, trivial⟩

theorem a6531 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6531 ⟨trivial, a6530, trivial⟩

theorem a6532 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0163.g6532 ⟨trivial, trivial, trivial, a6531, trivial⟩

theorem a6533 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0163.g6533 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6534 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0163.g6534 ⟨a6533, a6532, trivial⟩

theorem a6535 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0163.g6535 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6536 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0163.g6536 ⟨trivial, trivial, trivial, a6535, trivial⟩

theorem a6537 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6537 ⟨trivial, a6536, trivial⟩

theorem a6538 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0163.g6538 ⟨trivial, trivial, a6537, trivial⟩

theorem a6539 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0163.g6539 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6540 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6540 ⟨trivial, a6539, trivial⟩

theorem a6541 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6541 ⟨trivial, a6540, trivial⟩

theorem a6542 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6542 ⟨trivial, a6541, trivial⟩

theorem a6543 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0163.g6543 ⟨trivial, trivial, trivial, trivial⟩

theorem a6544 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0163.g6544 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a6543, trivial⟩

theorem a6545 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0163.g6545 ⟨a6544, a6542, trivial, trivial, trivial, trivial, a6538, trivial⟩

theorem a6546 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0163.g6546 ⟨a6545, a6534, trivial, trivial⟩

theorem a6547 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6547 ⟨trivial, a6546, trivial⟩

theorem a6548 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0163.g6548 ⟨trivial, trivial, trivial⟩

theorem a6549 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6549 ⟨trivial, a6548, trivial⟩

theorem a6550 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0163.g6550 ⟨trivial, trivial, trivial, trivial, a6549, trivial⟩

theorem a6551 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0163.g6551 ⟨trivial, trivial, a6550, trivial⟩

theorem a6552 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0163.g6552 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6553 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0163.g6553 ⟨trivial, trivial, trivial, a6552, trivial⟩

theorem a6554 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6554 ⟨trivial, a6553, trivial⟩

theorem a6555 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0163.g6555 ⟨trivial, trivial, a6554, trivial⟩

theorem a6556 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6556 ⟨trivial, a6555, trivial⟩

theorem a6557 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0163.g6557 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6558 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0163.g6558 ⟨a6557, trivial⟩

theorem a6559 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0163.g6559 ⟨trivial, trivial, a6558, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
