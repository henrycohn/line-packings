module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0884
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0885
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0886
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0887
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0220

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a35360 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0884.g35360 ⟨a35359, a35357, a35356, trivial⟩

theorem a35361 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35361 ⟨trivial, a35360, trivial⟩

theorem a35362 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0884.g35362 ⟨trivial, trivial, trivial, trivial⟩

theorem a35363 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 1, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0884.g35363 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35364 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 1, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35364 ⟨trivial, a35363, trivial⟩

theorem a35365 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0884.g35365 ⟨trivial, a35364, trivial, trivial, trivial, trivial, a35362, trivial⟩

theorem a35366 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0884.g35366 ⟨a35365, a35361, trivial, trivial, trivial, trivial⟩

theorem a35367 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35367 ⟨trivial, a35366, trivial⟩

theorem a35368 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0884.g35368 ⟨trivial, trivial, trivial, trivial⟩

theorem a35369 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0884.g35369 ⟨a35368, a35367, a35354, trivial⟩

theorem a35370 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0884.g35370 ⟨trivial, trivial, trivial⟩

theorem a35371 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0884.g35371 ⟨trivial, a35370, trivial, trivial⟩

theorem a35372 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0884.g35372 ⟨trivial, trivial, a35371, trivial⟩

theorem a35373 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0884.g35373 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35374 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0884.g35374 ⟨a35373, trivial, trivial⟩

theorem a35375 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35375 ⟨trivial, a35374, trivial⟩

theorem a35376 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0884.g35376 ⟨trivial, a35375, trivial, trivial, trivial⟩

theorem a35377 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0884.g35377 ⟨trivial, trivial, trivial, trivial⟩

theorem a35378 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0884.g35378 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35379 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0884.g35379 ⟨a35378, trivial, a35377, trivial, trivial⟩

theorem a35380 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0884.g35380 ⟨trivial, trivial, trivial, trivial⟩

theorem a35381 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0884.g35381 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35382 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0884.g35382 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35383 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 30 Block0884.g35383 ⟨a35382, trivial, trivial, trivial, trivial, a35381, trivial⟩

theorem a35384 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0884.g35384 ⟨a35383, a35380, a35379, trivial⟩

theorem a35385 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35385 ⟨trivial, a35384, trivial⟩

theorem a35386 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0884.g35386 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35387 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0884.g35387 ⟨trivial, trivial, a35386, trivial⟩

theorem a35388 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0884.g35388 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35389 : GoodAt (mkPar 11 4) tab11 [2, 4, 4, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0884.g35389 ⟨trivial, trivial, trivial⟩

theorem a35390 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0884.g35390 ⟨trivial, a35389, trivial, trivial, trivial⟩

theorem a35391 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0884.g35391 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35392 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0884.g35392 ⟨trivial, trivial, trivial, a35391, trivial⟩

theorem a35393 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35393 ⟨trivial, a35392, trivial⟩

theorem a35394 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0884.g35394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35395 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 38 Block0884.g35395 ⟨a35394, a35393, trivial, a35390, a35388, trivial, trivial, a35387, trivial⟩

theorem a35396 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0884.g35396 ⟨a35395, a35385, a35376, a35372, trivial, trivial⟩

theorem a35397 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0884.g35397 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35398 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35398 ⟨trivial, a35397, trivial⟩

theorem a35399 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0884.g35399 ⟨a35398, a35396, trivial⟩

theorem a35400 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0885.g35400 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35401 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0885.g35401 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35402 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0885.g35402 ⟨trivial, trivial, a35401, trivial⟩

theorem a35403 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35403 ⟨trivial, a35402, trivial⟩

theorem a35404 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0885.g35404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35405 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0885.g35405 ⟨a35404, a35403, a35400, trivial, trivial, trivial⟩

theorem a35406 : GoodAt (mkPar 11 4) tab11 [1, 4, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0885.g35406 ⟨trivial, trivial, trivial, trivial⟩

theorem a35407 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0885.g35407 ⟨trivial, trivial, a35406, trivial, trivial⟩

theorem a35408 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0885.g35408 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35409 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 5, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0885.g35409 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35410 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 5, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35410 ⟨trivial, a35409, trivial⟩

theorem a35411 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0885.g35411 ⟨trivial, a35410, trivial, trivial, trivial, trivial, trivial⟩

theorem a35412 : GoodAt (mkPar 11 4) tab11 [1, 5, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35412 ⟨trivial, a35411, trivial⟩

theorem a35413 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0885.g35413 ⟨trivial, a35412, a35408, trivial⟩

theorem a35414 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 6, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0885.g35414 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35415 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0885.g35415 ⟨trivial, trivial, a35414, trivial⟩

theorem a35416 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35416 ⟨trivial, a35415, trivial⟩

theorem a35417 : GoodAt (mkPar 11 4) tab11 [5, 0, 6, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0885.g35417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35418 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0885.g35418 ⟨a35417, a35416, trivial, trivial, trivial, trivial, trivial⟩

theorem a35419 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35419 ⟨trivial, a35418, trivial⟩

theorem a35420 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0885.g35420 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35421 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0885.g35421 ⟨a35420, a35419, a35413, a35407, trivial, trivial, trivial, a35405, trivial⟩

theorem a35422 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0885.g35422 ⟨a35421, a35399, a35369, a35349, trivial, a35340, trivial⟩

theorem a35423 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0885.g35423 ⟨a35422, a35318, a35260, trivial⟩

theorem a35424 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0885.g35424 ⟨trivial, trivial, trivial, trivial⟩

theorem a35425 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0885.g35425 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35426 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35426 ⟨trivial, a35425, trivial⟩

theorem a35427 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35427 ⟨trivial, a35426, trivial⟩

theorem a35428 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35428 ⟨trivial, a35427, trivial⟩

theorem a35429 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0885.g35429 ⟨trivial, trivial, trivial, trivial⟩

theorem a35430 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 55 Block0885.g35430 ⟨trivial, trivial, a35429, trivial, trivial, trivial, trivial⟩

theorem a35431 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0885.g35431 ⟨a35430, a35428, a35424, trivial, trivial⟩

theorem a35432 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0885.g35432 ⟨trivial, trivial, trivial, trivial⟩

theorem a35433 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35433 ⟨trivial, a35432, trivial⟩

theorem a35434 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0885.g35434 ⟨trivial, a35433, trivial, trivial⟩

theorem a35435 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0885.g35435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35436 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0885.g35436 ⟨trivial, trivial, trivial, trivial⟩

theorem a35437 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0885.g35437 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35438 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0885.g35438 ⟨a35437, trivial⟩

theorem a35439 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 38 Block0885.g35439 ⟨trivial, a35438, a35436, trivial, trivial, a35435, trivial⟩

theorem a35440 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0886.g35440 ⟨a35439, a35434, a35431, trivial⟩

theorem a35441 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35441 ⟨trivial, a35440, trivial⟩

theorem a35442 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0886.g35442 ⟨a35441, a35423, trivial⟩

theorem a35443 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0886.g35443 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35444 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0886.g35444 ⟨trivial, trivial, trivial, a35443, trivial⟩

theorem a35445 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0886.g35445 ⟨trivial, trivial, trivial⟩

theorem a35446 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0886.g35446 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35447 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35447 ⟨trivial, a35446, trivial⟩

theorem a35448 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35448 ⟨trivial, a35447, trivial⟩

theorem a35449 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0886.g35449 ⟨trivial, a35448, trivial, a35445, trivial⟩

theorem a35450 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35450 ⟨trivial, a35449, trivial⟩

theorem a35451 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0886.g35451 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35452 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0886.g35452 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35453 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0886.g35453 ⟨trivial, trivial, trivial, a35452, trivial, trivial⟩

theorem a35454 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0886.g35454 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35455 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0886.g35455 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35456 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0886.g35456 ⟨trivial, trivial, a35455, trivial⟩

theorem a35457 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35457 ⟨trivial, a35456, trivial⟩

theorem a35458 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0886.g35458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35459 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 3 Block0886.g35459 ⟨a35458, a35457, a35454, a35453, a35451, trivial, trivial, trivial⟩

theorem a35460 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0886.g35460 ⟨a35459, a35450, a35444, trivial, trivial⟩

theorem a35461 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0886.g35461 ⟨trivial, trivial, trivial, trivial⟩

theorem a35462 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0886.g35462 ⟨trivial, trivial, trivial, trivial⟩

theorem a35463 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35463 ⟨trivial, a35462, trivial⟩

theorem a35464 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0886.g35464 ⟨trivial, a35463, trivial, a35461, trivial⟩

theorem a35465 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0886.g35465 ⟨trivial, trivial, a35464, trivial, trivial⟩

theorem a35466 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0886.g35466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35467 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0886.g35467 ⟨a35466, trivial, trivial, trivial, trivial⟩

theorem a35468 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0886.g35468 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35469 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0886.g35469 ⟨trivial, trivial, trivial, a35468, trivial, trivial⟩

theorem a35470 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0886.g35470 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35471 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0886.g35471 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35472 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35472 ⟨trivial, a35471, trivial⟩

theorem a35473 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0886.g35473 ⟨trivial, a35472, trivial, a35470, trivial⟩

theorem a35474 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0886.g35474 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35475 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0886.g35475 ⟨trivial, trivial, a35474, trivial⟩

theorem a35476 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35476 ⟨trivial, a35475, trivial⟩

theorem a35477 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0886.g35477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35478 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0886.g35478 ⟨a35477, a35476, trivial, trivial, trivial, trivial⟩

theorem a35479 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35479 ⟨trivial, a35478, trivial⟩

theorem a35480 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0887.g35480 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35481 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0887.g35481 ⟨a35480, a35479, a35473, a35469, trivial, trivial, a35467, trivial⟩

theorem a35482 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0887.g35482 ⟨a35481, a35465, a35460, trivial⟩

theorem a35483 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0887.g35483 ⟨trivial, trivial, trivial, trivial⟩

theorem a35484 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0887.g35484 ⟨trivial, trivial, a35483, trivial⟩

theorem a35485 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0887.g35485 ⟨trivial, trivial, trivial, trivial⟩

theorem a35486 : GoodAt (mkPar 11 4) tab11 [2, 3, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0887.g35486 ⟨trivial, a35485, trivial⟩

theorem a35487 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0887.g35487 ⟨trivial, a35486, a35484, trivial, trivial⟩

theorem a35488 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0887.g35488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35489 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0887.g35489 ⟨a35488, trivial, trivial, trivial⟩

theorem a35490 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0887.g35490 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35491 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0887.g35491 ⟨a35490, trivial, trivial, trivial⟩

theorem a35492 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0887.g35492 ⟨trivial, a35491, trivial⟩

theorem a35493 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0887.g35493 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35494 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0887.g35494 ⟨a35493, a35492, a35489, trivial⟩

theorem a35495 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0887.g35495 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35496 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0887.g35496 ⟨trivial, a35495, trivial⟩

theorem a35497 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0887.g35497 ⟨a35496, trivial⟩

theorem a35498 : GoodAt (mkPar 11 4) tab11 [2, 4, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0887.g35498 ⟨trivial, trivial, trivial, trivial⟩

theorem a35499 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0887.g35499 ⟨a35498, a35497, a35494, trivial⟩

theorem a35500 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0887.g35500 ⟨trivial, trivial, trivial⟩

theorem a35501 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0887.g35501 ⟨trivial, a35500, trivial, trivial, trivial⟩

theorem a35502 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0887.g35502 ⟨trivial, trivial, trivial, a35501, trivial⟩

theorem a35503 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0887.g35503 ⟨trivial, trivial, trivial⟩

theorem a35504 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0887.g35504 ⟨trivial, trivial, a35503, trivial⟩

theorem a35505 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0887.g35505 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35506 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0887.g35506 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35507 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0887.g35507 ⟨a35506, a35505, trivial⟩

theorem a35508 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0887.g35508 ⟨trivial, a35507, trivial⟩

theorem a35509 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0887.g35509 ⟨trivial, a35508, a35504, trivial⟩

theorem a35510 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0887.g35510 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35511 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 3, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0887.g35511 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35512 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0887.g35512 ⟨trivial, a35511, trivial⟩

theorem a35513 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0887.g35513 ⟨trivial, a35512, trivial, trivial, trivial⟩

theorem a35514 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0887.g35514 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35515 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0887.g35515 ⟨trivial, trivial, a35514, trivial⟩

theorem a35516 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0887.g35516 ⟨trivial, a35515, trivial⟩

theorem a35517 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0887.g35517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35518 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 19 Block0887.g35518 ⟨a35517, a35516, trivial, a35513, a35510, trivial, trivial, trivial⟩

theorem a35519 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0887.g35519 ⟨a35518, a35509, a35502, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
