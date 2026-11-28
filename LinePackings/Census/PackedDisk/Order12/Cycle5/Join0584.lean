module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2336
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2337
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2338
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2339
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0583

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a93440 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2336.g93440 ⟨a93439, a93438, trivial⟩

theorem a93441 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2336.g93441 ⟨trivial, a93440, trivial⟩

theorem a93442 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2336.g93442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93443 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2336.g93443 ⟨a93442, a93441, trivial, trivial⟩

theorem a93444 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2336.g93444 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93445 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2336.g93445 ⟨a93444, trivial, trivial⟩

theorem a93446 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2336.g93446 ⟨trivial, a93445, trivial⟩

theorem a93447 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2336.g93447 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93448 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2336.g93448 ⟨a93447, a93446, trivial, trivial⟩

theorem a93449 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2336.g93449 ⟨a93448, trivial⟩

theorem a93450 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2336.g93450 ⟨trivial, a93449, a93443, trivial⟩

theorem a93451 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2336.g93451 ⟨a93450, a93437, a93430, trivial⟩

theorem a93452 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2336.g93452 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93453 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2336.g93453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93454 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2336.g93454 ⟨a93453, a93452, trivial⟩

theorem a93455 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2336.g93455 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93456 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2336.g93456 ⟨trivial, trivial, trivial, trivial, a93455, trivial⟩

theorem a93457 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2336.g93457 ⟨trivial, trivial, a93456, trivial⟩

theorem a93458 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2336.g93458 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93459 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2336.g93459 ⟨trivial, trivial, trivial, trivial, a93458, trivial⟩

theorem a93460 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2336.g93460 ⟨trivial, trivial, a93459, trivial⟩

theorem a93461 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2336.g93461 ⟨trivial, a93460, trivial⟩

theorem a93462 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2336.g93462 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93463 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2336.g93463 ⟨a93462, a93461, trivial, trivial, trivial, trivial, a93457, trivial⟩

theorem a93464 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2336.g93464 ⟨a93463, a93454, trivial, trivial⟩

theorem a93465 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2336.g93465 ⟨trivial, trivial, trivial, trivial⟩

theorem a93466 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2336.g93466 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93467 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2336.g93467 ⟨trivial, trivial, trivial, trivial, a93466, trivial⟩

theorem a93468 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2336.g93468 ⟨trivial, trivial, a93467, trivial⟩

theorem a93469 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2336.g93469 ⟨trivial, a93468, trivial⟩

theorem a93470 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2336.g93470 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93471 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2336.g93471 ⟨a93470, a93469, a93465, trivial, trivial⟩

theorem a93472 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2336.g93472 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93473 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2336.g93473 ⟨trivial, trivial, a93472, trivial⟩

theorem a93474 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2336.g93474 ⟨trivial, a93473, trivial⟩

theorem a93475 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2336.g93475 ⟨trivial, a93474, trivial, trivial, trivial⟩

theorem a93476 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2336.g93476 ⟨trivial, a93475, trivial⟩

theorem a93477 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2336.g93477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93478 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2336.g93478 ⟨a93477, a93476, trivial, trivial, trivial, trivial, a93471, trivial⟩

theorem a93479 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2336.g93479 ⟨a93478, trivial, a93464, trivial⟩

theorem a93480 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2337.g93480 ⟨trivial, trivial, trivial, trivial⟩

theorem a93481 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2337.g93481 ⟨trivial, a93480, trivial⟩

theorem a93482 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2337.g93482 ⟨trivial, a93481, trivial, trivial⟩

theorem a93483 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2337.g93483 ⟨trivial, trivial, a93482, trivial⟩

theorem a93484 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 4, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2337.g93484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93485 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2337.g93485 ⟨a93484, trivial, trivial, trivial, trivial⟩

theorem a93486 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2337.g93486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93487 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2337.g93487 ⟨a93486, a93485, trivial⟩

theorem a93488 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2337.g93488 ⟨trivial, a93487, trivial⟩

theorem a93489 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2337.g93489 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93490 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2337.g93490 ⟨a93489, a93488, trivial, trivial⟩

theorem a93491 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2337.g93491 ⟨trivial, trivial, trivial, trivial⟩

theorem a93492 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2337.g93492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93493 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2337.g93493 ⟨a93492, trivial, trivial, trivial, trivial⟩

theorem a93494 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2337.g93494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93495 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2337.g93495 ⟨a93494, trivial, trivial, trivial, a93493, trivial⟩

theorem a93496 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2337.g93496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93497 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2337.g93497 ⟨a93496, trivial, a93495, trivial⟩

theorem a93498 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2337.g93498 ⟨trivial, a93497, trivial⟩

theorem a93499 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2337.g93499 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93500 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2337.g93500 ⟨trivial, trivial, trivial, trivial, trivial, a93499, trivial⟩

theorem a93501 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2337.g93501 ⟨trivial, trivial, a93500, trivial⟩

theorem a93502 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2337.g93502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93503 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2337.g93503 ⟨trivial, trivial, trivial, a93502, trivial⟩

theorem a93504 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2337.g93504 ⟨trivial, a93503, trivial⟩

theorem a93505 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2337.g93505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93506 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2337.g93506 ⟨a93505, a93504, trivial, trivial, trivial, trivial, a93501, trivial⟩

theorem a93507 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2337.g93507 ⟨a93506, a93498, a93491, trivial, trivial⟩

theorem a93508 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2337.g93508 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93509 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2337.g93509 ⟨trivial, trivial, a93508, trivial⟩

theorem a93510 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2337.g93510 ⟨trivial, a93509, trivial⟩

theorem a93511 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2337.g93511 ⟨trivial, a93510, trivial, trivial, trivial, trivial⟩

theorem a93512 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2337.g93512 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93513 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2337.g93513 ⟨trivial, a93512, trivial⟩

theorem a93514 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2337.g93514 ⟨trivial, a93513, trivial, trivial, trivial, trivial⟩

theorem a93515 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2337.g93515 ⟨trivial, a93514, trivial⟩

theorem a93516 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2337.g93516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93517 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2337.g93517 ⟨a93516, a93515, trivial, trivial, trivial, a93511, trivial⟩

theorem a93518 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2337.g93518 ⟨a93517, a93507, trivial⟩

theorem a93519 : GoodAt (mkPar 12 5) tab12 [1, 5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2337.g93519 ⟨trivial, trivial, trivial⟩

theorem a93520 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2338.g93520 ⟨a93519, a93518, trivial⟩

theorem a93521 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2338.g93521 ⟨trivial, trivial, trivial, trivial⟩

theorem a93522 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2338.g93522 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93523 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2338.g93523 ⟨trivial, trivial, trivial, trivial, a93522, trivial⟩

theorem a93524 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2338.g93524 ⟨trivial, trivial, a93523, trivial⟩

theorem a93525 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2338.g93525 ⟨trivial, a93524, trivial⟩

theorem a93526 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2338.g93526 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93527 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2338.g93527 ⟨a93526, a93525, a93521, trivial, trivial⟩

theorem a93528 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2338.g93528 ⟨trivial, trivial, trivial, trivial⟩

theorem a93529 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2338.g93529 ⟨trivial, a93528, trivial⟩

theorem a93530 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2338.g93530 ⟨trivial, a93529, trivial, trivial, trivial⟩

theorem a93531 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2338.g93531 ⟨trivial, a93530, trivial⟩

theorem a93532 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2338.g93532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93533 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2338.g93533 ⟨a93532, a93531, trivial, a93527, trivial⟩

theorem a93534 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2338.g93534 ⟨trivial, trivial, trivial, trivial⟩

theorem a93535 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2338.g93535 ⟨trivial, trivial, trivial, trivial⟩

theorem a93536 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2338.g93536 ⟨trivial, a93535, trivial⟩

theorem a93537 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2338.g93537 ⟨trivial, a93536, trivial, trivial⟩

theorem a93538 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2338.g93538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93539 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2338.g93539 ⟨trivial, trivial, a93538, trivial⟩

theorem a93540 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2338.g93540 ⟨trivial, a93539, trivial⟩

theorem a93541 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2338.g93541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93542 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2338.g93542 ⟨a93541, a93540, trivial, trivial, trivial, trivial⟩

theorem a93543 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2338.g93543 ⟨trivial, trivial, trivial, trivial⟩

theorem a93544 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2338.g93544 ⟨trivial, a93543, trivial⟩

theorem a93545 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2338.g93545 ⟨trivial, a93544, trivial, trivial, trivial, trivial⟩

theorem a93546 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2338.g93546 ⟨trivial, a93545, trivial⟩

theorem a93547 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2338.g93547 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93548 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2338.g93548 ⟨a93547, a93546, a93542, trivial⟩

theorem a93549 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2338.g93549 ⟨trivial, a93548, trivial⟩

theorem a93550 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2338.g93550 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93551 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2338.g93551 ⟨trivial, trivial, trivial, trivial⟩

theorem a93552 : GoodAt (mkPar 12 5) tab12 [7, 8, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2338.g93552 ⟨a93551, trivial⟩

theorem a93553 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block2338.g93553 ⟨a93552, trivial, trivial, trivial, trivial, trivial, trivial, a93550, trivial⟩

theorem a93554 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block2338.g93554 ⟨a93553, a93549, trivial, a93537, a93534, trivial, trivial, trivial, a93533, trivial⟩

theorem a93555 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2338.g93555 ⟨a93554, a93520, a93490, a93483, trivial, trivial, a93479, trivial⟩

theorem a93556 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2338.g93556 ⟨a93555, trivial, trivial⟩

theorem a93557 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2338.g93557 ⟨trivial, trivial, trivial⟩

theorem a93558 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2338.g93558 ⟨trivial, a93557, trivial⟩

theorem a93559 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2338.g93559 ⟨trivial, a93558, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93560 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2339.g93560 ⟨a93559, trivial, trivial⟩

theorem a93561 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2339.g93561 ⟨trivial, a93560, trivial⟩

theorem a93562 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2339.g93562 ⟨a93561, a93556, trivial⟩

theorem a93563 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2339.g93563 ⟨trivial, trivial, trivial, trivial⟩

theorem a93564 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2339.g93564 ⟨trivial, trivial, a93563, trivial⟩

theorem a93565 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2339.g93565 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93566 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 1, 0, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2339.g93566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93567 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2339.g93567 ⟨trivial, trivial, a93566, trivial⟩

theorem a93568 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2339.g93568 ⟨trivial, a93567, trivial⟩

theorem a93569 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2339.g93569 ⟨trivial, a93568, trivial, trivial, trivial⟩

theorem a93570 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2339.g93570 ⟨trivial, a93569, trivial⟩

theorem a93571 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2339.g93571 ⟨trivial, a93570, trivial⟩

theorem a93572 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2339.g93572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93573 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2339.g93573 ⟨a93572, a93571, a93565, trivial, trivial, trivial, a93564, trivial⟩

theorem a93574 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2339.g93574 ⟨a93573, trivial, trivial⟩

theorem a93575 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2339.g93575 ⟨trivial, trivial, trivial, trivial⟩

theorem a93576 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2339.g93576 ⟨trivial, trivial, a93575, trivial⟩

theorem a93577 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2339.g93577 ⟨trivial, a93576, trivial⟩

theorem a93578 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2339.g93578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93579 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2339.g93579 ⟨a93578, a93577, trivial, trivial, trivial⟩

theorem a93580 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2339.g93580 ⟨a93579, trivial⟩

theorem a93581 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 2, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2339.g93581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93582 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2339.g93582 ⟨a93581, trivial, trivial, trivial⟩

theorem a93583 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2339.g93583 ⟨trivial, a93582, trivial⟩

theorem a93584 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2339.g93584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93585 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2339.g93585 ⟨a93584, a93583, trivial, trivial, trivial⟩

theorem a93586 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2339.g93586 ⟨a93585, trivial⟩

theorem a93587 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2339.g93587 ⟨trivial, a93586, a93580, trivial⟩

theorem a93588 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2339.g93588 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93589 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2339.g93589 ⟨a93588, trivial, trivial⟩

theorem a93590 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2339.g93590 ⟨trivial, a93589, trivial⟩

theorem a93591 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2339.g93591 ⟨trivial, a93590, trivial⟩

theorem a93592 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2339.g93592 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93593 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2339.g93593 ⟨a93592, a93591, trivial, trivial⟩

theorem a93594 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2339.g93594 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93595 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2339.g93595 ⟨a93594, trivial⟩

theorem a93596 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2339.g93596 ⟨a93595, trivial, a93593, trivial⟩

theorem a93597 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2339.g93597 ⟨trivial, trivial, trivial, trivial⟩

theorem a93598 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2339.g93598 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93599 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2339.g93599 ⟨trivial, trivial, trivial, trivial, trivial, a93598, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
