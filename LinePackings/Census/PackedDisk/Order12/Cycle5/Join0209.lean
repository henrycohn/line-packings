module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0836
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0837
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0838
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0839
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0208

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a33440 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 126 Block0836.g33440 ⟨a33439, a33438, trivial, trivial, trivial, trivial, trivial, trivial, a33432, trivial⟩

theorem a33441 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0836.g33441 ⟨a33440, a33430, trivial, a33415, trivial, trivial, a33414, trivial⟩

theorem a33442 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0836.g33442 ⟨a33441, trivial, trivial⟩

theorem a33443 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0836.g33443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33444 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0836.g33444 ⟨a33443, trivial, trivial⟩

theorem a33445 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0836.g33445 ⟨trivial, a33444, trivial⟩

theorem a33446 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0836.g33446 ⟨a33445, a33442, trivial⟩

theorem a33447 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0836.g33447 ⟨trivial, trivial, trivial, trivial⟩

theorem a33448 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0836.g33448 ⟨trivial, trivial, a33447, trivial⟩

theorem a33449 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0836.g33449 ⟨trivial, a33448, trivial⟩

theorem a33450 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0836.g33450 ⟨trivial, a33449, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33451 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0836.g33451 ⟨a33450, trivial, trivial⟩

theorem a33452 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0836.g33452 ⟨trivial, trivial, trivial⟩

theorem a33453 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0836.g33453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a33452, trivial⟩

theorem a33454 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0836.g33454 ⟨a33453, trivial, trivial, trivial, trivial⟩

theorem a33455 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0836.g33455 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33456 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0836.g33456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a33455, trivial⟩

theorem a33457 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0836.g33457 ⟨a33456, a33454, trivial⟩

theorem a33458 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0836.g33458 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33459 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0836.g33459 ⟨trivial, trivial, a33458, trivial⟩

theorem a33460 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0836.g33460 ⟨trivial, trivial, trivial, trivial⟩

theorem a33461 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0836.g33461 ⟨trivial, a33460, trivial⟩

theorem a33462 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0836.g33462 ⟨trivial, a33461, trivial, trivial, trivial, a33459, trivial⟩

theorem a33463 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0836.g33463 ⟨a33462, trivial, a33457, trivial⟩

theorem a33464 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0836.g33464 ⟨trivial, a33463, trivial⟩

theorem a33465 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0836.g33465 ⟨trivial, trivial, trivial⟩

theorem a33466 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0836.g33466 ⟨trivial, trivial, trivial, a33465, trivial⟩

theorem a33467 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0836.g33467 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33468 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0836.g33468 ⟨trivial, trivial, a33467, trivial⟩

theorem a33469 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0836.g33469 ⟨trivial, trivial, trivial, trivial⟩

theorem a33470 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0836.g33470 ⟨trivial, a33469, trivial⟩

theorem a33471 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0836.g33471 ⟨trivial, a33470, trivial, a33468, trivial⟩

theorem a33472 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0836.g33472 ⟨trivial, a33471, trivial⟩

theorem a33473 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0836.g33473 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33474 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0836.g33474 ⟨a33473, a33472, trivial, trivial, trivial, trivial, trivial, a33466, trivial⟩

theorem a33475 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0836.g33475 ⟨a33474, a33464, trivial, trivial⟩

theorem a33476 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0836.g33476 ⟨trivial, a33475, trivial⟩

theorem a33477 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0836.g33477 ⟨trivial, trivial, trivial, trivial⟩

theorem a33478 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0836.g33478 ⟨trivial, a33477, trivial⟩

theorem a33479 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0836.g33479 ⟨trivial, a33478, trivial, trivial⟩

theorem a33480 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0837.g33480 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33481 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0837.g33481 ⟨trivial, trivial, a33480, trivial⟩

theorem a33482 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0837.g33482 ⟨trivial, trivial, trivial, a33481, trivial⟩

theorem a33483 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0837.g33483 ⟨trivial, a33482, trivial⟩

theorem a33484 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0837.g33484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33485 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0837.g33485 ⟨a33484, a33483, trivial, trivial, trivial⟩

theorem a33486 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0837.g33486 ⟨a33485, trivial⟩

theorem a33487 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0837.g33487 ⟨trivial, a33486, trivial, trivial, trivial, a33479, trivial⟩

theorem a33488 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0837.g33488 ⟨a33487, a33476, trivial, trivial, trivial, a33451, trivial⟩

theorem a33489 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0837.g33489 ⟨a33488, a33446, trivial, trivial⟩

theorem a33490 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0837.g33490 ⟨a33489, trivial, trivial⟩

theorem a33491 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0837.g33491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33492 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0837.g33492 ⟨a33491, trivial, trivial⟩

theorem a33493 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0837.g33493 ⟨trivial, a33492, trivial⟩

theorem a33494 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0837.g33494 ⟨trivial, a33493, trivial, trivial, trivial, trivial⟩

theorem a33495 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0837.g33495 ⟨a33494, trivial, trivial⟩

theorem a33496 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0837.g33496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33497 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0837.g33497 ⟨a33496, trivial, trivial⟩

theorem a33498 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0837.g33498 ⟨trivial, a33497, trivial⟩

theorem a33499 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0837.g33499 ⟨trivial, a33498, trivial, trivial⟩

theorem a33500 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0837.g33500 ⟨trivial, trivial, trivial, trivial⟩

theorem a33501 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 223 Block0837.g33501 ⟨trivial, trivial, a33500, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33502 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0837.g33502 ⟨a33501, trivial, trivial, trivial⟩

theorem a33503 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0837.g33503 ⟨trivial, a33502, trivial⟩

theorem a33504 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0837.g33504 ⟨trivial, a33503, trivial, trivial, trivial⟩

theorem a33505 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0837.g33505 ⟨trivial, a33504, trivial⟩

theorem a33506 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0837.g33506 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33507 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0837.g33507 ⟨trivial, a33506, trivial⟩

theorem a33508 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0837.g33508 ⟨trivial, a33507, trivial, trivial, trivial, trivial⟩

theorem a33509 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0837.g33509 ⟨trivial, a33508, trivial⟩

theorem a33510 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0837.g33510 ⟨trivial, a33509, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33511 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0837.g33511 ⟨a33510, a33505, trivial, trivial, a33499, trivial⟩

theorem a33512 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0837.g33512 ⟨a33511, trivial, trivial, a33495, trivial⟩

theorem a33513 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0837.g33513 ⟨a33512, a33490, trivial⟩

theorem a33514 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0837.g33514 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33515 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0837.g33515 ⟨a33514, trivial, trivial⟩

theorem a33516 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0837.g33516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33517 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0837.g33517 ⟨a33516, trivial, trivial⟩

theorem a33518 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0837.g33518 ⟨trivial, a33517, trivial⟩

theorem a33519 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0837.g33519 ⟨trivial, a33518, trivial, trivial⟩

theorem a33520 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0838.g33520 ⟨trivial, trivial, trivial⟩

theorem a33521 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0838.g33521 ⟨trivial, trivial, a33520, trivial⟩

theorem a33522 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0838.g33522 ⟨trivial, a33521, trivial⟩

theorem a33523 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0838.g33523 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33524 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block0838.g33524 ⟨a33523, a33522, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33525 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0838.g33525 ⟨a33524, trivial, trivial⟩

theorem a33526 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0838.g33526 ⟨trivial, a33525, trivial⟩

theorem a33527 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0838.g33527 ⟨trivial, trivial, trivial, trivial⟩

theorem a33528 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0838.g33528 ⟨trivial, a33527, trivial⟩

theorem a33529 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block0838.g33529 ⟨trivial, a33528, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33530 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0838.g33530 ⟨a33529, a33526, a33519, trivial, trivial, a33515, trivial⟩

theorem a33531 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0838.g33531 ⟨a33530, trivial, trivial⟩

theorem a33532 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0838.g33532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33533 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0838.g33533 ⟨a33532, trivial, trivial⟩

theorem a33534 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0838.g33534 ⟨trivial, a33533, trivial⟩

theorem a33535 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0838.g33535 ⟨trivial, a33534, trivial, trivial, trivial, trivial⟩

theorem a33536 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0838.g33536 ⟨a33535, trivial, trivial⟩

theorem a33537 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0838.g33537 ⟨trivial, a33536, trivial⟩

theorem a33538 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0838.g33538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33539 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0838.g33539 ⟨a33538, trivial, trivial⟩

theorem a33540 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0838.g33540 ⟨trivial, a33539, trivial⟩

theorem a33541 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0838.g33541 ⟨trivial, a33540, trivial, trivial⟩

theorem a33542 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0838.g33542 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33543 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0838.g33543 ⟨a33542, trivial, trivial⟩

theorem a33544 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0838.g33544 ⟨trivial, a33543, trivial⟩

theorem a33545 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0838.g33545 ⟨trivial, a33544, trivial, trivial⟩

theorem a33546 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0838.g33546 ⟨trivial, a33545, trivial⟩

theorem a33547 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0838.g33547 ⟨trivial, a33546, trivial, trivial, trivial, a33541, trivial⟩

theorem a33548 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0838.g33548 ⟨a33547, a33537, a33531, trivial⟩

theorem a33549 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0838.g33549 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33550 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0838.g33550 ⟨a33549, trivial, trivial, trivial⟩

theorem a33551 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0838.g33551 ⟨trivial, a33550, trivial⟩

theorem a33552 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0838.g33552 ⟨trivial, trivial, trivial, trivial⟩

theorem a33553 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0838.g33553 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a33552, trivial⟩

theorem a33554 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0838.g33554 ⟨a33553, trivial, trivial, a33551, trivial⟩

theorem a33555 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0838.g33555 ⟨trivial, trivial, trivial⟩

theorem a33556 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0838.g33556 ⟨trivial, a33555, trivial, trivial⟩

theorem a33557 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0838.g33557 ⟨trivial, trivial, trivial, trivial⟩

theorem a33558 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0838.g33558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33559 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0838.g33559 ⟨a33558, trivial, a33557, trivial⟩

theorem a33560 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33560 ⟨trivial, a33559, trivial⟩

theorem a33561 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33561 ⟨trivial, a33560, trivial⟩

theorem a33562 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33562 ⟨trivial, a33561, trivial⟩

theorem a33563 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0839.g33563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33564 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0839.g33564 ⟨a33563, trivial, trivial, trivial⟩

theorem a33565 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33565 ⟨trivial, a33564, trivial⟩

theorem a33566 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0839.g33566 ⟨trivial, trivial, trivial, trivial⟩

theorem a33567 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0839.g33567 ⟨trivial, trivial, trivial, trivial, trivial, a33566, trivial⟩

theorem a33568 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0839.g33568 ⟨a33567, trivial, a33565, trivial⟩

theorem a33569 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33569 ⟨trivial, a33568, trivial⟩

theorem a33570 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0839.g33570 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33571 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0839.g33571 ⟨trivial, trivial, a33570, trivial⟩

theorem a33572 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0839.g33572 ⟨trivial, trivial, trivial, trivial, a33571, trivial⟩

theorem a33573 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0839.g33573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33574 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33574 ⟨trivial, a33573, trivial⟩

theorem a33575 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33575 ⟨trivial, a33574, trivial⟩

theorem a33576 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33576 ⟨trivial, a33575, trivial⟩

theorem a33577 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0839.g33577 ⟨trivial, trivial, trivial, trivial⟩

theorem a33578 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33578 ⟨trivial, a33577, trivial⟩

theorem a33579 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33579 ⟨trivial, a33578, trivial⟩

theorem a33580 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0839.g33580 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33581 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33581 ⟨trivial, a33580, trivial⟩

theorem a33582 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0839.g33582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33583 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 30 Block0839.g33583 ⟨a33582, a33581, a33579, a33576, trivial, trivial, trivial, trivial, a33572, trivial⟩

theorem a33584 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0839.g33584 ⟨a33583, a33569, a33562, a33556, trivial, trivial, a33554, trivial⟩

theorem a33585 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0839.g33585 ⟨a33584, trivial, trivial⟩

theorem a33586 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33586 ⟨trivial, a33585, trivial⟩

theorem a33587 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0839.g33587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33588 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0839.g33588 ⟨a33587, trivial, trivial⟩

theorem a33589 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0839.g33589 ⟨trivial, trivial, trivial⟩

theorem a33590 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0839.g33590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33591 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0839.g33591 ⟨a33590, trivial, a33589, trivial⟩

theorem a33592 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33592 ⟨trivial, a33591, trivial⟩

theorem a33593 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0839.g33593 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33594 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33594 ⟨trivial, a33593, trivial⟩

theorem a33595 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0839.g33595 ⟨trivial, a33594, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33596 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0839.g33596 ⟨a33595, a33592, trivial, trivial⟩

theorem a33597 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33597 ⟨trivial, a33596, trivial⟩

theorem a33598 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0839.g33598 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33599 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0839.g33599 ⟨trivial, a33598, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
