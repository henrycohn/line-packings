module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1536
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1537
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1538
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1539
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0383

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a61440 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1536.g61440 ⟨trivial, a61439, trivial⟩

theorem a61441 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1536.g61441 ⟨trivial, a61440, trivial⟩

theorem a61442 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1536.g61442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61443 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1536.g61443 ⟨a61442, a61441, a61436, trivial⟩

theorem a61444 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1536.g61444 ⟨trivial, trivial, trivial, trivial⟩

theorem a61445 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1536.g61445 ⟨trivial, a61444, trivial⟩

theorem a61446 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1536.g61446 ⟨a61445, trivial⟩

theorem a61447 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1536.g61447 ⟨trivial, a61446, trivial, trivial⟩

theorem a61448 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1536.g61448 ⟨trivial, a61447, trivial⟩

theorem a61449 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1536.g61449 ⟨trivial, trivial, trivial⟩

theorem a61450 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1536.g61450 ⟨trivial, trivial, trivial⟩

theorem a61451 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1536.g61451 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61452 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1536.g61452 ⟨a61451, a61450, a61449, trivial⟩

theorem a61453 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1536.g61453 ⟨trivial, a61452, trivial⟩

theorem a61454 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1536.g61454 ⟨trivial, a61453, trivial, trivial⟩

theorem a61455 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1536.g61455 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61456 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1536.g61456 ⟨trivial, trivial, a61455, trivial⟩

theorem a61457 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1536.g61457 ⟨trivial, a61456, trivial⟩

theorem a61458 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1536.g61458 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61459 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1536.g61459 ⟨a61458, a61457, trivial⟩

theorem a61460 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1536.g61460 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61461 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1536.g61461 ⟨a61460, a61459, trivial⟩

theorem a61462 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1536.g61462 ⟨trivial, trivial, trivial⟩

theorem a61463 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1536.g61463 ⟨trivial, a61462, trivial⟩

theorem a61464 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1536.g61464 ⟨trivial, a61463, trivial⟩

theorem a61465 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1536.g61465 ⟨trivial, a61464, trivial⟩

theorem a61466 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1536.g61466 ⟨trivial, trivial, trivial, trivial⟩

theorem a61467 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1536.g61467 ⟨trivial, trivial, trivial, trivial⟩

theorem a61468 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1536.g61468 ⟨trivial, a61467, trivial⟩

theorem a61469 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1536.g61469 ⟨trivial, a61468, trivial, trivial, trivial, a61466, trivial⟩

theorem a61470 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1536.g61470 ⟨a61469, a61465, a61461, trivial⟩

theorem a61471 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1536.g61471 ⟨trivial, a61470, trivial⟩

theorem a61472 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1536.g61472 ⟨trivial, trivial, trivial⟩

theorem a61473 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1536.g61473 ⟨trivial, trivial, a61472, trivial⟩

theorem a61474 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1536.g61474 ⟨trivial, trivial, trivial, a61473, trivial⟩

theorem a61475 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1536.g61475 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61476 : GoodAt (mkPar 12 5) tab12 [1, 4, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1536.g61476 ⟨a61475, trivial⟩

theorem a61477 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1536.g61477 ⟨trivial, a61476, trivial, trivial⟩

theorem a61478 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1536.g61478 ⟨trivial, trivial, trivial, trivial⟩

theorem a61479 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1536.g61479 ⟨trivial, trivial, trivial, a61478, trivial⟩

theorem a61480 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1537.g61480 ⟨trivial, a61479, trivial⟩

theorem a61481 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 174 Block1537.g61481 ⟨trivial, a61480, trivial, a61477, trivial, trivial, trivial, a61474, trivial⟩

theorem a61482 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 38 Block1537.g61482 ⟨a61481, a61471, trivial, a61454, a61448, trivial, trivial, a61443, trivial⟩

theorem a61483 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1537.g61483 ⟨a61482, a61428, a61383, trivial, trivial, a61370, trivial⟩

theorem a61484 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1537.g61484 ⟨a61483, trivial, trivial⟩

theorem a61485 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1537.g61485 ⟨trivial, trivial, trivial⟩

theorem a61486 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1537.g61486 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61487 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1537.g61487 ⟨a61486, trivial, a61485, trivial⟩

theorem a61488 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1537.g61488 ⟨trivial, trivial, trivial⟩

theorem a61489 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1537.g61489 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61490 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1537.g61490 ⟨a61489, trivial, trivial, trivial⟩

theorem a61491 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1537.g61491 ⟨a61490, trivial, trivial⟩

theorem a61492 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1537.g61492 ⟨trivial, a61491, trivial⟩

theorem a61493 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1537.g61493 ⟨trivial, trivial, trivial, trivial⟩

theorem a61494 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1537.g61494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61495 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1537.g61495 ⟨a61494, trivial, trivial, trivial, a61493, trivial⟩

theorem a61496 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1537.g61496 ⟨a61495, a61492, trivial⟩

theorem a61497 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1537.g61497 ⟨trivial, a61496, trivial⟩

theorem a61498 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1537.g61498 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61499 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1537.g61499 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61500 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1537.g61500 ⟨a61499, trivial, trivial⟩

theorem a61501 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1537.g61501 ⟨trivial, a61500, trivial⟩

theorem a61502 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1537.g61502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61503 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1537.g61503 ⟨a61502, trivial, a61501, trivial⟩

theorem a61504 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1537.g61504 ⟨trivial, a61503, trivial⟩

theorem a61505 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1537.g61505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61506 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 126 Block1537.g61506 ⟨a61505, a61504, trivial, trivial, trivial, trivial, trivial, trivial, a61498, trivial⟩

theorem a61507 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1537.g61507 ⟨a61506, a61497, a61488, trivial, trivial, a61487, trivial⟩

theorem a61508 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1537.g61508 ⟨a61507, trivial, trivial⟩

theorem a61509 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1537.g61509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61510 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1537.g61510 ⟨a61509, trivial, trivial⟩

theorem a61511 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1537.g61511 ⟨trivial, a61510, trivial⟩

theorem a61512 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1537.g61512 ⟨a61511, a61508, trivial⟩

theorem a61513 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1537.g61513 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61514 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1537.g61514 ⟨trivial, a61513, trivial⟩

theorem a61515 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1537.g61515 ⟨a61514, trivial⟩

theorem a61516 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1537.g61516 ⟨a61515, trivial, trivial⟩

theorem a61517 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1537.g61517 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61518 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1537.g61518 ⟨a61517, trivial⟩

theorem a61519 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1537.g61519 ⟨a61518, trivial, trivial, trivial⟩

theorem a61520 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1538.g61520 ⟨a61519, a61516, trivial⟩

theorem a61521 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1538.g61521 ⟨trivial, a61520, trivial⟩

theorem a61522 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1538.g61522 ⟨trivial, a61521, trivial⟩

theorem a61523 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1538.g61523 ⟨trivial, a61522, trivial⟩

theorem a61524 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1538.g61524 ⟨trivial, trivial, trivial⟩

theorem a61525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1538.g61525 ⟨trivial, trivial, a61524, trivial⟩

theorem a61526 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1538.g61526 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61527 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1538.g61527 ⟨a61526, trivial, trivial, trivial, a61525, trivial⟩

theorem a61528 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1538.g61528 ⟨a61527, a61523, trivial⟩

theorem a61529 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1538.g61529 ⟨trivial, a61528, trivial⟩

theorem a61530 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1538.g61530 ⟨trivial, trivial, trivial, trivial⟩

theorem a61531 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1538.g61531 ⟨a61530, trivial⟩

theorem a61532 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1538.g61532 ⟨a61531, trivial, trivial⟩

theorem a61533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1538.g61533 ⟨trivial, a61532, trivial⟩

theorem a61534 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1538.g61534 ⟨a61533, trivial⟩

theorem a61535 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1538.g61535 ⟨trivial, a61534, trivial⟩

theorem a61536 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1538.g61536 ⟨trivial, a61535, trivial⟩

theorem a61537 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1538.g61537 ⟨trivial, trivial, a61536, trivial⟩

theorem a61538 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1538.g61538 ⟨trivial, trivial, trivial, trivial⟩

theorem a61539 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1538.g61539 ⟨trivial, trivial, a61538, trivial⟩

theorem a61540 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1538.g61540 ⟨trivial, trivial, trivial⟩

theorem a61541 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1538.g61541 ⟨trivial, a61540, trivial⟩

theorem a61542 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1538.g61542 ⟨trivial, a61541, trivial, trivial, trivial⟩

theorem a61543 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1538.g61543 ⟨trivial, trivial, trivial, trivial⟩

theorem a61544 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1538.g61544 ⟨a61543, trivial⟩

theorem a61545 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1538.g61545 ⟨trivial, a61544, trivial, trivial⟩

theorem a61546 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1538.g61546 ⟨trivial, a61545, trivial⟩

theorem a61547 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1538.g61547 ⟨trivial, a61546, trivial⟩

theorem a61548 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1538.g61548 ⟨trivial, a61547, trivial⟩

theorem a61549 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1538.g61549 ⟨trivial, a61548, trivial⟩

theorem a61550 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1538.g61550 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61551 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1538.g61551 ⟨a61550, trivial, a61549, trivial⟩

theorem a61552 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1538.g61552 ⟨trivial, a61551, trivial⟩

theorem a61553 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1538.g61553 ⟨trivial, trivial, trivial, trivial⟩

theorem a61554 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1538.g61554 ⟨trivial, trivial, trivial, a61553, trivial⟩

theorem a61555 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 9, 7, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1538.g61555 ⟨trivial, trivial, trivial⟩

theorem a61556 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 7, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1538.g61556 ⟨trivial, trivial, a61555, trivial⟩

theorem a61557 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1538.g61557 ⟨trivial, trivial, trivial, a61556, trivial⟩

theorem a61558 : GoodAt (mkPar 12 5) tab12 [9, 7, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1538.g61558 ⟨trivial, a61557, trivial⟩

theorem a61559 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 11 1534 Block1538.g61559 ⟨trivial, a61558, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a61554, trivial⟩

theorem a61560 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 38 Block1539.g61560 ⟨a61559, a61552, trivial, a61542, a61539, trivial, trivial, a61537, trivial⟩

theorem a61561 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1539.g61561 ⟨a61560, a61529, trivial, trivial⟩

theorem a61562 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1539.g61562 ⟨trivial, trivial, trivial⟩

theorem a61563 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1539.g61563 ⟨a61562, trivial⟩

theorem a61564 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1539.g61564 ⟨a61563, trivial, trivial⟩

theorem a61565 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61565 ⟨trivial, a61564, trivial⟩

theorem a61566 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61566 ⟨trivial, a61565, trivial⟩

theorem a61567 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1539.g61567 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61568 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1539.g61568 ⟨a61567, trivial, trivial, trivial⟩

theorem a61569 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1539.g61569 ⟨a61568, a61566, trivial⟩

theorem a61570 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61570 ⟨trivial, a61569, trivial⟩

theorem a61571 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1539.g61571 ⟨trivial, trivial, trivial, trivial⟩

theorem a61572 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1539.g61572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61573 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1539.g61573 ⟨a61572, trivial, trivial, trivial, a61571, trivial⟩

theorem a61574 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1539.g61574 ⟨a61573, a61570, trivial⟩

theorem a61575 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61575 ⟨trivial, a61574, trivial⟩

theorem a61576 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1539.g61576 ⟨trivial, trivial, trivial, trivial⟩

theorem a61577 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1539.g61577 ⟨trivial, trivial, trivial⟩

theorem a61578 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61578 ⟨trivial, a61577, trivial⟩

theorem a61579 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61579 ⟨trivial, a61578, trivial⟩

theorem a61580 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61580 ⟨trivial, a61579, trivial⟩

theorem a61581 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1539.g61581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61582 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1539.g61582 ⟨a61581, trivial, a61580, trivial⟩

theorem a61583 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61583 ⟨trivial, a61582, trivial⟩

theorem a61584 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1539.g61584 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61585 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61585 ⟨trivial, a61584, trivial⟩

theorem a61586 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 767 Block1539.g61586 ⟨trivial, a61585, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61587 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1539.g61587 ⟨a61586, a61583, trivial, trivial, trivial, trivial, a61576, trivial⟩

theorem a61588 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1539.g61588 ⟨a61587, a61575, trivial, trivial⟩

theorem a61589 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61589 ⟨trivial, a61588, trivial⟩

theorem a61590 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1539.g61590 ⟨trivial, trivial, trivial⟩

theorem a61591 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61591 ⟨trivial, a61590, trivial⟩

theorem a61592 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61592 ⟨trivial, a61591, trivial⟩

theorem a61593 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61593 ⟨trivial, a61592, trivial⟩

theorem a61594 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1539.g61594 ⟨trivial, trivial, a61593, trivial⟩

theorem a61595 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61595 ⟨trivial, a61594, trivial⟩

theorem a61596 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1539.g61596 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61597 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1539.g61597 ⟨trivial, a61596, trivial⟩

theorem a61598 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1539.g61598 ⟨trivial, a61597, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61599 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1539.g61599 ⟨a61598, a61595, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
