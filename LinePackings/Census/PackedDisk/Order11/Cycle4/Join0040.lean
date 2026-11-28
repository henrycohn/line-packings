module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0160
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0161
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0162
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0163
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0039

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a6400 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0160.g6400 ⟨trivial, a6399, a6393, trivial⟩

theorem a6401 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0160.g6401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6402 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0160.g6402 ⟨a6401, trivial, trivial, trivial, trivial⟩

theorem a6403 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0160.g6403 ⟨trivial, trivial, trivial, trivial⟩

theorem a6404 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6404 ⟨trivial, a6403, trivial⟩

theorem a6405 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0160.g6405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6406 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0160.g6406 ⟨a6405, a6404, a6402, trivial⟩

theorem a6407 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0160.g6407 ⟨trivial, trivial, a6406, trivial⟩

theorem a6408 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0160.g6408 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6409 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0160.g6409 ⟨trivial, trivial, trivial, trivial, a6408, trivial⟩

theorem a6410 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 0, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0160.g6410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6411 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0160.g6411 ⟨trivial, trivial, trivial, trivial, a6410, trivial⟩

theorem a6412 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6412 ⟨trivial, a6411, trivial⟩

theorem a6413 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0160.g6413 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6414 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 31 Block0160.g6414 ⟨a6413, a6412, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6415 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 13 Block0160.g6415 ⟨a6414, trivial, trivial, a6409, trivial, trivial⟩

theorem a6416 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0160.g6416 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6417 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0160.g6417 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6418 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 1, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0160.g6418 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6419 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 1, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6419 ⟨trivial, a6418, trivial⟩

theorem a6420 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0160.g6420 ⟨trivial, a6419, trivial, trivial, trivial, trivial, trivial, a6417, trivial⟩

theorem a6421 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0160.g6421 ⟨a6420, trivial, a6416, trivial, trivial⟩

theorem a6422 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6422 ⟨trivial, a6421, trivial⟩

theorem a6423 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0160.g6423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6424 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0160.g6424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6425 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 13 Block0160.g6425 ⟨a6424, trivial, trivial, a6423, trivial, trivial⟩

theorem a6426 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 2, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0160.g6426 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6427 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 2, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6427 ⟨trivial, a6426, trivial⟩

theorem a6428 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0160.g6428 ⟨trivial, a6427, trivial, trivial, trivial, trivial, trivial⟩

theorem a6429 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0160.g6429 ⟨trivial, a6428, trivial⟩

theorem a6430 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0160.g6430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6431 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0160.g6431 ⟨a6430, a6429, trivial, trivial, trivial, trivial, a6425, trivial⟩

theorem a6432 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0160.g6432 ⟨a6431, a6422, a6415, trivial⟩

theorem a6433 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0160.g6433 ⟨trivial, trivial, trivial, trivial⟩

theorem a6434 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0160.g6434 ⟨a6433, trivial⟩

theorem a6435 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0160.g6435 ⟨a6434, a6432, trivial⟩

theorem a6436 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0160.g6436 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6437 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0160.g6437 ⟨trivial, trivial, trivial, a6436, trivial, trivial⟩

theorem a6438 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0160.g6438 ⟨trivial, trivial, trivial⟩

theorem a6439 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0160.g6439 ⟨trivial, a6438, a6437, trivial⟩

theorem a6440 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0161.g6440 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6441 : GoodAt (mkPar 11 4) tab11 [2, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0161.g6441 ⟨a6440, trivial⟩

theorem a6442 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0161.g6442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6443 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 3, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0161.g6443 ⟨trivial, trivial, trivial, trivial⟩

theorem a6444 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0161.g6444 ⟨trivial, a6443, trivial, trivial, trivial, trivial, trivial⟩

theorem a6445 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6445 ⟨trivial, a6444, trivial⟩

theorem a6446 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0161.g6446 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6447 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0161.g6447 ⟨a6446, a6445, trivial, a6442, trivial⟩

theorem a6448 : GoodAt (mkPar 11 4) tab11 [3, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0161.g6448 ⟨a6447, trivial⟩

theorem a6449 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 18 Block0161.g6449 ⟨trivial, a6448, a6441, trivial, a6439, trivial⟩

theorem a6450 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 0 Block0161.g6450 ⟨a6449, a6435, a6407, a6400, a6390, trivial⟩

theorem a6451 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0161.g6451 ⟨a6450, a6375, a6307, a6285, trivial⟩

theorem a6452 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0161.g6452 ⟨a6451, a6270, trivial⟩

theorem a6453 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0161.g6453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6454 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0161.g6454 ⟨a6453, trivial, trivial, trivial, trivial, trivial⟩

theorem a6455 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0161.g6455 ⟨a6454, trivial, trivial, trivial⟩

theorem a6456 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0161.g6456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6457 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0161.g6457 ⟨a6456, trivial, trivial, trivial, trivial⟩

theorem a6458 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0161.g6458 ⟨a6457, a6455, trivial⟩

theorem a6459 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6459 ⟨trivial, a6458, trivial⟩

theorem a6460 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0161.g6460 ⟨trivial, trivial, trivial⟩

theorem a6461 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0161.g6461 ⟨trivial, trivial, trivial, trivial⟩

theorem a6462 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6462 ⟨trivial, a6461, trivial⟩

theorem a6463 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0161.g6463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6464 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0161.g6464 ⟨a6463, a6462, trivial, trivial, trivial, a6460, trivial⟩

theorem a6465 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0161.g6465 ⟨a6464, a6459, trivial, trivial⟩

theorem a6466 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0161.g6466 ⟨trivial, trivial, trivial⟩

theorem a6467 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6467 ⟨trivial, a6466, trivial⟩

theorem a6468 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0161.g6468 ⟨trivial, a6467, trivial, trivial⟩

theorem a6469 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6469 ⟨trivial, a6468, trivial⟩

theorem a6470 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0161.g6470 ⟨a6469, trivial⟩

theorem a6471 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0161.g6471 ⟨trivial, trivial, trivial, trivial⟩

theorem a6472 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0161.g6472 ⟨trivial, trivial, trivial⟩

theorem a6473 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6473 ⟨trivial, a6472, trivial⟩

theorem a6474 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0161.g6474 ⟨trivial, a6473, trivial, trivial⟩

theorem a6475 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6475 ⟨trivial, a6474, trivial⟩

theorem a6476 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0161.g6476 ⟨trivial, a6475, a6471, trivial⟩

theorem a6477 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0161.g6477 ⟨a6476, a6470, a6465, trivial⟩

theorem a6478 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0161.g6478 ⟨trivial, trivial, trivial⟩

theorem a6479 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0161.g6479 ⟨trivial, a6478, trivial⟩

theorem a6480 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0162.g6480 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6481 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0162.g6481 ⟨a6480, trivial, trivial, trivial⟩

theorem a6482 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0162.g6482 ⟨trivial, trivial, trivial⟩

theorem a6483 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6483 ⟨trivial, a6482, trivial⟩

theorem a6484 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0162.g6484 ⟨trivial, trivial, trivial, trivial, a6483, trivial⟩

theorem a6485 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0162.g6485 ⟨a6484, trivial, a6481, trivial⟩

theorem a6486 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0162.g6486 ⟨trivial, trivial, trivial⟩

theorem a6487 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6487 ⟨trivial, a6486, trivial⟩

theorem a6488 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6488 ⟨trivial, a6487, trivial⟩

theorem a6489 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0162.g6489 ⟨trivial, trivial, trivial, trivial⟩

theorem a6490 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0162.g6490 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6491 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6491 ⟨trivial, a6490, trivial⟩

theorem a6492 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6492 ⟨trivial, a6491, trivial⟩

theorem a6493 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0162.g6493 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6494 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0162.g6494 ⟨trivial, trivial, trivial, a6493, trivial⟩

theorem a6495 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0162.g6495 ⟨trivial, trivial, a6494, trivial⟩

theorem a6496 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6496 ⟨trivial, a6495, trivial⟩

theorem a6497 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0162.g6497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6498 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0162.g6498 ⟨trivial, trivial, trivial, trivial, trivial, a6497, trivial⟩

theorem a6499 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0162.g6499 ⟨trivial, trivial, trivial, a6498, trivial⟩

theorem a6500 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0162.g6500 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6501 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0162.g6501 ⟨trivial, trivial, trivial, a6500, trivial⟩

theorem a6502 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6502 ⟨trivial, a6501, trivial⟩

theorem a6503 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0162.g6503 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6504 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0162.g6504 ⟨a6503, a6502, trivial, trivial, trivial, trivial, a6499, trivial⟩

theorem a6505 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 3 Block0162.g6505 ⟨a6504, a6496, a6492, a6489, trivial, trivial, trivial⟩

theorem a6506 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0162.g6506 ⟨a6505, a6488, a6485, trivial, trivial⟩

theorem a6507 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0162.g6507 ⟨trivial, trivial, trivial⟩

theorem a6508 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0162.g6508 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6509 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0162.g6509 ⟨a6508, a6507, trivial, trivial, trivial⟩

theorem a6510 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0162.g6510 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6511 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0162.g6511 ⟨trivial, trivial, a6510, trivial⟩

theorem a6512 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0162.g6512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6513 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0162.g6513 ⟨trivial, trivial, trivial, a6512, trivial⟩

theorem a6514 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6514 ⟨trivial, a6513, trivial⟩

theorem a6515 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0162.g6515 ⟨trivial, a6514, trivial, trivial, trivial, trivial, trivial, a6511, trivial⟩

theorem a6516 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0162.g6516 ⟨a6515, trivial, a6509, trivial, trivial⟩

theorem a6517 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0162.g6517 ⟨trivial, trivial, trivial, trivial⟩

theorem a6518 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0162.g6518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6519 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0162.g6519 ⟨trivial, a6518, trivial⟩

theorem a6520 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6520 ⟨trivial, a6519, trivial⟩

theorem a6521 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0163.g6521 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6522 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6522 ⟨trivial, a6521, trivial⟩

theorem a6523 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0163.g6523 ⟨trivial, a6522, a6520, trivial⟩

theorem a6524 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0163.g6524 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6525 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0163.g6525 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6526 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0163.g6526 ⟨trivial, trivial, a6525, trivial⟩

theorem a6527 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6527 ⟨trivial, a6526, trivial⟩

theorem a6528 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0163.g6528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6529 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0163.g6529 ⟨a6528, a6527, trivial, a6524, trivial, trivial⟩

theorem a6530 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0163.g6530 ⟨trivial, trivial, trivial, trivial⟩

theorem a6531 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0163.g6531 ⟨trivial, trivial, trivial, trivial⟩

theorem a6532 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6532 ⟨trivial, a6531, trivial⟩

theorem a6533 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0163.g6533 ⟨trivial, a6532, trivial, trivial, trivial, trivial, trivial⟩

theorem a6534 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6534 ⟨trivial, a6533, trivial⟩

theorem a6535 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0163.g6535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6536 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0163.g6536 ⟨a6535, a6534, trivial, a6530, trivial, trivial, trivial, a6529, trivial⟩

theorem a6537 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0163.g6537 ⟨a6536, a6523, a6517, trivial, a6516, trivial⟩

theorem a6538 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0163.g6538 ⟨a6537, a6506, trivial⟩

theorem a6539 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0163.g6539 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6540 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0163.g6540 ⟨a6539, trivial, trivial⟩

theorem a6541 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6541 ⟨trivial, a6540, trivial⟩

theorem a6542 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0163.g6542 ⟨a6541, a6538, trivial⟩

theorem a6543 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0163.g6543 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6544 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0163.g6544 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6545 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0163.g6545 ⟨a6544, trivial, a6543, trivial⟩

theorem a6546 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0163.g6546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6547 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0163.g6547 ⟨a6546, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6548 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0163.g6548 ⟨a6547, trivial, a6545, trivial, trivial⟩

theorem a6549 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0163.g6549 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6550 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0163.g6550 ⟨trivial, trivial, a6549, trivial, trivial⟩

theorem a6551 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0163.g6551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6552 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0163.g6552 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6553 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0163.g6553 ⟨trivial, a6552, trivial⟩

theorem a6554 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0163.g6554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6555 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0163.g6555 ⟨a6554, a6553, trivial, a6551, trivial, trivial, a6550, trivial⟩

theorem a6556 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0163.g6556 ⟨a6555, a6548, trivial⟩

theorem a6557 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0163.g6557 ⟨trivial, trivial, trivial, trivial⟩

theorem a6558 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0163.g6558 ⟨trivial, trivial, a6557, trivial⟩

theorem a6559 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0163.g6559 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
