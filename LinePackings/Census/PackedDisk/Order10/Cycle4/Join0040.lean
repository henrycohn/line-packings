module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0160
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0161
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0162
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0163
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0039

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a6400 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 4, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0160.g6400 ⟨trivial, a6399, trivial, trivial, trivial, trivial, a6398, trivial⟩

theorem a6401 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0160.g6401 ⟨a6400, a6397, trivial, trivial, trivial, trivial⟩

theorem a6402 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6402 ⟨trivial, a6401, trivial⟩

theorem a6403 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0160.g6403 ⟨trivial, trivial, trivial, trivial⟩

theorem a6404 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0160.g6404 ⟨a6403, a6402, trivial⟩

theorem a6405 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0160.g6405 ⟨trivial, trivial, trivial, trivial⟩

theorem a6406 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0160.g6406 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6407 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0160.g6407 ⟨trivial, trivial, trivial⟩

theorem a6408 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0160.g6408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6409 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0160.g6409 ⟨a6408, trivial, a6407, trivial⟩

theorem a6410 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6410 ⟨trivial, a6409, trivial⟩

theorem a6411 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 5, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0160.g6411 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6412 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0160.g6412 ⟨trivial, trivial, a6411, trivial, trivial⟩

theorem a6413 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 5, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0160.g6413 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6414 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 5, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6414 ⟨trivial, a6413, trivial⟩

theorem a6415 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 5, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0160.g6415 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6416 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0160.g6416 ⟨a6415, a6414, trivial, trivial, trivial, trivial, trivial, a6412, trivial⟩

theorem a6417 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0160.g6417 ⟨a6416, a6410, a6406, a6405, trivial, trivial⟩

theorem a6418 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6418 ⟨trivial, a6417, trivial⟩

theorem a6419 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0160.g6419 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6420 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0160.g6420 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6421 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6421 ⟨trivial, a6420, trivial⟩

theorem a6422 : GoodAt (mkPar 10 4) tab10 [5, 0, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0160.g6422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6423 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 11 Block0160.g6423 ⟨a6422, a6421, trivial, a6419, trivial, trivial, trivial⟩

theorem a6424 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0160.g6424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6425 : GoodAt (mkPar 10 4) tab10 [0, 4, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6425 ⟨trivial, a6424, trivial⟩

theorem a6426 : GoodAt (mkPar 10 4) tab10 [4, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6426 ⟨trivial, a6425, trivial⟩

theorem a6427 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0160.g6427 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6428 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6428 ⟨trivial, a6427, trivial⟩

theorem a6429 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0160.g6429 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6430 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0160.g6430 ⟨a6429, a6428, trivial, trivial, trivial, trivial, trivial⟩

theorem a6431 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6431 ⟨trivial, a6430, trivial⟩

theorem a6432 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0160.g6432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6433 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0160.g6433 ⟨trivial, trivial, trivial, trivial, trivial, a6432, trivial⟩

theorem a6434 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0160.g6434 ⟨a6433, a6431, a6426, trivial, trivial, trivial, a6423, trivial⟩

theorem a6435 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0160.g6435 ⟨a6434, a6418, a6404, trivial, trivial, trivial, a6394, trivial⟩

theorem a6436 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0160.g6436 ⟨a6435, a6380, a6323, trivial, trivial⟩

theorem a6437 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0160.g6437 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6438 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6438 ⟨trivial, a6437, trivial⟩

theorem a6439 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6439 ⟨trivial, a6438, trivial⟩

theorem a6440 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0161.g6440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6441 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0161.g6441 ⟨a6440, trivial, trivial, trivial, trivial⟩

theorem a6442 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0161.g6442 ⟨a6441, trivial⟩

theorem a6443 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0161.g6443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6444 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0161.g6444 ⟨a6443, a6442, a6439, trivial, trivial⟩

theorem a6445 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6445 ⟨trivial, a6444, trivial⟩

theorem a6446 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0161.g6446 ⟨a6445, a6436, trivial⟩

theorem a6447 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0161.g6447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6448 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0161.g6448 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6449 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6449 ⟨trivial, a6448, trivial⟩

theorem a6450 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0161.g6450 ⟨trivial, a6449, trivial, a6447, trivial⟩

theorem a6451 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0161.g6451 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6452 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6452 ⟨trivial, a6451, trivial⟩

theorem a6453 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0161.g6453 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6454 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0161.g6454 ⟨a6453, a6452, trivial, a6450, trivial⟩

theorem a6455 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0161.g6455 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6456 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0161.g6456 ⟨a6455, trivial, trivial, trivial, trivial⟩

theorem a6457 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 2, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0161.g6457 ⟨trivial, trivial, trivial, trivial⟩

theorem a6458 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 2, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0161.g6458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6459 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0161.g6459 ⟨a6458, a6457, trivial, trivial, trivial⟩

theorem a6460 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6460 ⟨trivial, a6459, trivial⟩

theorem a6461 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0161.g6461 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6462 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0161.g6462 ⟨a6461, a6460, trivial, a6456, trivial⟩

theorem a6463 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0161.g6463 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6464 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0161.g6464 ⟨trivial, trivial, a6463, trivial⟩

theorem a6465 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0161.g6465 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6466 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0161.g6466 ⟨trivial, trivial, a6465, trivial, trivial⟩

theorem a6467 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0161.g6467 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6468 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0161.g6468 ⟨trivial, trivial, a6467, trivial⟩

theorem a6469 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0161.g6469 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6470 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 12 Block0161.g6470 ⟨trivial, trivial, a6469, a6468, trivial⟩

theorem a6471 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0161.g6471 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6472 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0161.g6472 ⟨trivial, trivial, trivial, trivial⟩

theorem a6473 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6473 ⟨trivial, a6472, trivial⟩

theorem a6474 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0161.g6474 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6475 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0161.g6475 ⟨a6474, a6473, trivial, a6471, trivial, trivial, trivial, a6470, trivial⟩

theorem a6476 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0161.g6476 ⟨a6475, a6466, a6464, trivial, trivial⟩

theorem a6477 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0161.g6477 ⟨trivial, trivial, trivial⟩

theorem a6478 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0161.g6478 ⟨a6477, a6476, trivial⟩

theorem a6479 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0161.g6479 ⟨trivial, trivial, trivial, trivial⟩

theorem a6480 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0162.g6480 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6481 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0162.g6481 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6482 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 9 Block0162.g6482 ⟨a6481, trivial, a6480, a6479, trivial, trivial⟩

theorem a6483 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0162.g6483 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6484 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0162.g6484 ⟨trivial, trivial, trivial, a6483, trivial⟩

theorem a6485 : GoodAt (mkPar 10 4) tab10 [0, 2, 5, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0162.g6485 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6486 : GoodAt (mkPar 10 4) tab10 [2, 5, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6486 ⟨trivial, a6485, trivial⟩

theorem a6487 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0162.g6487 ⟨trivial, a6486, trivial, trivial, trivial⟩

theorem a6488 : GoodAt (mkPar 10 4) tab10 [1, 0, 7, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0162.g6488 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6489 : GoodAt (mkPar 10 4) tab10 [2, 0, 7, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0162.g6489 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6490 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 7, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0162.g6490 ⟨trivial, trivial, trivial, trivial⟩

theorem a6491 : GoodAt (mkPar 10 4) tab10 [3, 0, 7, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6491 ⟨trivial, a6490, trivial⟩

theorem a6492 : GoodAt (mkPar 10 4) tab10 [4, 0, 7, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0162.g6492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6493 : GoodAt (mkPar 10 4) tab10 [0, 7, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0162.g6493 ⟨a6492, a6491, a6489, a6488, trivial, trivial⟩

theorem a6494 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6494 ⟨trivial, a6493, trivial⟩

theorem a6495 : GoodAt (mkPar 10 4) tab10 [0, 8, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0162.g6495 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6496 : GoodAt (mkPar 10 4) tab10 [0, 7, 8, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0162.g6496 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6497 : GoodAt (mkPar 10 4) tab10 [7, 8, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0162.g6497 ⟨a6496, trivial⟩

theorem a6498 : GoodAt (mkPar 10 4) tab10 [8, 4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 126 Block0162.g6498 ⟨a6497, trivial, trivial, trivial, trivial, trivial, trivial, a6495, trivial⟩

theorem a6499 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 9 78 Block0162.g6499 ⟨a6498, a6494, trivial, a6487, a6484, trivial, trivial, trivial, a6482, trivial⟩

theorem a6500 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0162.g6500 ⟨a6499, a6478, a6462, a6454, trivial, trivial⟩

theorem a6501 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 3, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0162.g6501 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6502 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0162.g6502 ⟨a6501, trivial, trivial, trivial, trivial⟩

theorem a6503 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6503 ⟨trivial, a6502, trivial⟩

theorem a6504 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0162.g6504 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6505 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0162.g6505 ⟨a6504, a6503, trivial, trivial, trivial⟩

theorem a6506 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0162.g6506 ⟨trivial, trivial, trivial, trivial⟩

theorem a6507 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0162.g6507 ⟨a6506, trivial, a6505, trivial⟩

theorem a6508 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0162.g6508 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6509 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0162.g6509 ⟨trivial, trivial, a6508, trivial⟩

theorem a6510 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0162.g6510 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6511 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6511 ⟨trivial, a6510, trivial⟩

theorem a6512 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0162.g6512 ⟨trivial, a6511, a6509, trivial⟩

theorem a6513 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0162.g6513 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6514 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0162.g6514 ⟨a6513, trivial, trivial, trivial, trivial⟩

theorem a6515 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0162.g6515 ⟨trivial, trivial, a6514, trivial⟩

theorem a6516 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0162.g6516 ⟨trivial, trivial, trivial, trivial⟩

theorem a6517 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0162.g6517 ⟨trivial, trivial, trivial, trivial⟩

theorem a6518 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0162.g6518 ⟨trivial, trivial, a6517, trivial, trivial⟩

theorem a6519 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0162.g6519 ⟨trivial, trivial, trivial, trivial⟩

theorem a6520 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0163.g6520 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6521 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 12 Block0163.g6521 ⟨trivial, trivial, a6520, a6519, trivial⟩

theorem a6522 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0163.g6522 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6523 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0163.g6523 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6524 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6524 ⟨trivial, a6523, trivial⟩

theorem a6525 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0163.g6525 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6526 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0163.g6526 ⟨a6525, a6524, trivial, a6522, trivial, trivial, trivial, a6521, trivial⟩

theorem a6527 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 9 Block0163.g6527 ⟨a6526, trivial, a6518, a6516, trivial, trivial⟩

theorem a6528 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6528 ⟨trivial, a6527, trivial⟩

theorem a6529 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0163.g6529 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6530 : GoodAt (mkPar 10 4) tab10 [5, 0, 4, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0163.g6530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6531 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 27 Block0163.g6531 ⟨a6530, trivial, trivial, a6529, trivial, trivial, trivial⟩

theorem a6532 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0163.g6532 ⟨trivial, trivial, trivial, trivial⟩

theorem a6533 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 6, 4, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0163.g6533 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6534 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 4, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6534 ⟨trivial, a6533, trivial⟩

theorem a6535 : GoodAt (mkPar 10 4) tab10 [5, 0, 6, 4, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0163.g6535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6536 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0163.g6536 ⟨a6535, a6534, trivial, trivial, trivial, trivial, trivial⟩

theorem a6537 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6537 ⟨trivial, a6536, trivial⟩

theorem a6538 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0163.g6538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6539 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0163.g6539 ⟨a6538, a6537, trivial, a6532, trivial, trivial, trivial, a6531, trivial⟩

theorem a6540 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0163.g6540 ⟨a6539, a6528, a6515, a6512, trivial, trivial⟩

theorem a6541 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0163.g6541 ⟨trivial, trivial, trivial⟩

theorem a6542 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0163.g6542 ⟨trivial, a6541, trivial, trivial, trivial, trivial⟩

theorem a6543 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6543 ⟨trivial, a6542, trivial⟩

theorem a6544 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0163.g6544 ⟨a6543, a6540, trivial⟩

theorem a6545 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0163.g6545 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6546 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0163.g6546 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6547 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0163.g6547 ⟨trivial, trivial, trivial, trivial⟩

theorem a6548 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0163.g6548 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6549 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0163.g6549 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6550 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 11 Block0163.g6550 ⟨a6549, trivial, a6548, trivial, trivial, trivial⟩

theorem a6551 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6551 ⟨trivial, a6550, trivial⟩

theorem a6552 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0163.g6552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6553 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 1 Block0163.g6553 ⟨a6552, a6551, a6547, a6546, a6545, trivial, trivial⟩

theorem a6554 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0163.g6554 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6555 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0163.g6555 ⟨trivial, trivial, a6554, trivial⟩

theorem a6556 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0163.g6556 ⟨trivial, trivial, trivial, trivial⟩

theorem a6557 : GoodAt (mkPar 10 4) tab10 [5, 0, 4, 0, 5, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0163.g6557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6558 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0163.g6558 ⟨a6557, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6559 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 5, 2, 0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6559 ⟨trivial, a6558, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
