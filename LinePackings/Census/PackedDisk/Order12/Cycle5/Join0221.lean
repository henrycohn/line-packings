module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0884
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0885
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0886
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0887
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0220

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a35360 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0884.g35360 ⟨a35359, a35355, trivial, trivial, a35350, trivial⟩

theorem a35361 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0884.g35361 ⟨a35360, trivial, trivial⟩

theorem a35362 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0884.g35362 ⟨trivial, trivial, trivial⟩

theorem a35363 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35363 ⟨trivial, a35362, trivial⟩

theorem a35364 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0884.g35364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35365 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0884.g35365 ⟨a35364, a35363, trivial, trivial, trivial⟩

theorem a35366 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0884.g35366 ⟨a35365, trivial, trivial⟩

theorem a35367 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35367 ⟨trivial, a35366, trivial⟩

theorem a35368 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0884.g35368 ⟨trivial, trivial, trivial, trivial⟩

theorem a35369 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0884.g35369 ⟨trivial, trivial, trivial⟩

theorem a35370 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35370 ⟨trivial, a35369, trivial⟩

theorem a35371 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0884.g35371 ⟨trivial, a35370, trivial, trivial⟩

theorem a35372 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35372 ⟨trivial, a35371, trivial⟩

theorem a35373 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0884.g35373 ⟨trivial, a35372, trivial, trivial, trivial, a35368, trivial⟩

theorem a35374 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0884.g35374 ⟨a35373, a35367, a35361, trivial⟩

theorem a35375 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0884.g35375 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35376 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0884.g35376 ⟨a35375, trivial, trivial, trivial, trivial⟩

theorem a35377 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0884.g35377 ⟨a35376, trivial, trivial⟩

theorem a35378 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0884.g35378 ⟨trivial, trivial, trivial⟩

theorem a35379 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0884.g35379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35380 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0884.g35380 ⟨a35379, trivial, trivial, a35378, trivial⟩

theorem a35381 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35381 ⟨trivial, a35380, trivial⟩

theorem a35382 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0884.g35382 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35383 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35383 ⟨trivial, a35382, trivial⟩

theorem a35384 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35384 ⟨trivial, a35383, trivial⟩

theorem a35385 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35385 ⟨trivial, a35384, trivial⟩

theorem a35386 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0884.g35386 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35387 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0884.g35387 ⟨trivial, trivial, a35386, trivial⟩

theorem a35388 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0884.g35388 ⟨trivial, trivial, trivial, trivial⟩

theorem a35389 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35389 ⟨trivial, a35388, trivial⟩

theorem a35390 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35390 ⟨trivial, a35389, trivial⟩

theorem a35391 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 222 Block0884.g35391 ⟨trivial, trivial, a35390, trivial, trivial, trivial, trivial, a35387, trivial⟩

theorem a35392 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0884.g35392 ⟨a35391, a35385, trivial, trivial, trivial, a35381, trivial⟩

theorem a35393 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0884.g35393 ⟨a35392, a35377, trivial, trivial⟩

theorem a35394 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0884.g35394 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35395 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35395 ⟨trivial, a35394, trivial⟩

theorem a35396 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35396 ⟨trivial, a35395, trivial⟩

theorem a35397 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0884.g35397 ⟨trivial, trivial, trivial, trivial⟩

theorem a35398 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0884.g35398 ⟨trivial, a35397, trivial⟩

theorem a35399 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0884.g35399 ⟨trivial, a35398, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35400 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0885.g35400 ⟨a35399, a35396, trivial, trivial, trivial⟩

theorem a35401 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0885.g35401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35402 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0885.g35402 ⟨a35401, trivial, trivial, trivial⟩

theorem a35403 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35403 ⟨trivial, a35402, trivial⟩

theorem a35404 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0885.g35404 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35405 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0885.g35405 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35406 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35406 ⟨trivial, a35405, trivial⟩

theorem a35407 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35407 ⟨trivial, a35406, trivial⟩

theorem a35408 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 222 Block0885.g35408 ⟨trivial, trivial, a35407, trivial, trivial, trivial, trivial, a35404, trivial⟩

theorem a35409 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0885.g35409 ⟨a35408, a35403, trivial, trivial, trivial, a35400, trivial⟩

theorem a35410 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0885.g35410 ⟨a35409, a35393, trivial⟩

theorem a35411 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0885.g35411 ⟨trivial, trivial, trivial⟩

theorem a35412 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0885.g35412 ⟨a35411, a35410, trivial⟩

theorem a35413 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0885.g35413 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35414 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0885.g35414 ⟨a35413, trivial, trivial, trivial⟩

theorem a35415 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0885.g35415 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35416 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0885.g35416 ⟨a35415, a35414, trivial⟩

theorem a35417 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0885.g35417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35418 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0885.g35418 ⟨a35417, trivial, trivial, trivial⟩

theorem a35419 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0885.g35419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35420 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0885.g35420 ⟨a35419, trivial, trivial, trivial⟩

theorem a35421 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35421 ⟨trivial, a35420, trivial⟩

theorem a35422 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0885.g35422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35423 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0885.g35423 ⟨a35422, a35421, a35418, trivial⟩

theorem a35424 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35424 ⟨trivial, a35423, trivial⟩

theorem a35425 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0885.g35425 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35426 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35426 ⟨trivial, a35425, trivial⟩

theorem a35427 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0885.g35427 ⟨trivial, a35426, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35428 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0885.g35428 ⟨a35427, a35424, trivial, trivial, trivial, a35416, trivial⟩

theorem a35429 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0885.g35429 ⟨a35428, a35412, trivial, trivial⟩

theorem a35430 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0885.g35430 ⟨trivial, trivial, trivial, trivial⟩

theorem a35431 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35431 ⟨trivial, a35430, trivial⟩

theorem a35432 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35432 ⟨trivial, a35431, trivial⟩

theorem a35433 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0885.g35433 ⟨trivial, a35432, trivial, trivial, trivial⟩

theorem a35434 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0885.g35434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35435 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0885.g35435 ⟨a35434, trivial, trivial, trivial⟩

theorem a35436 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0885.g35436 ⟨trivial, trivial, a35435, trivial⟩

theorem a35437 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35437 ⟨trivial, a35436, trivial⟩

theorem a35438 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0885.g35438 ⟨trivial, a35437, trivial, trivial, trivial⟩

theorem a35439 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0885.g35439 ⟨trivial, a35438, trivial⟩

theorem a35440 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0886.g35440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35441 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0886.g35441 ⟨a35440, a35439, trivial, trivial, a35433, trivial⟩

theorem a35442 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0886.g35442 ⟨a35441, a35429, trivial⟩

theorem a35443 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0886.g35443 ⟨trivial, trivial, trivial⟩

theorem a35444 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35444 ⟨trivial, a35443, trivial⟩

theorem a35445 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0886.g35445 ⟨trivial, a35444, trivial, trivial⟩

theorem a35446 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35446 ⟨trivial, a35445, trivial⟩

theorem a35447 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35447 ⟨trivial, a35446, trivial⟩

theorem a35448 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0886.g35448 ⟨a35447, a35442, trivial⟩

theorem a35449 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0886.g35449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35450 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0886.g35450 ⟨a35449, trivial, trivial, trivial⟩

theorem a35451 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0886.g35451 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35452 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0886.g35452 ⟨a35451, a35450, trivial⟩

theorem a35453 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35453 ⟨trivial, a35452, trivial⟩

theorem a35454 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0886.g35454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35455 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0886.g35455 ⟨a35454, a35453, trivial, trivial⟩

theorem a35456 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0886.g35456 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35457 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0886.g35457 ⟨a35456, trivial, trivial, trivial⟩

theorem a35458 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35458 ⟨trivial, a35457, trivial⟩

theorem a35459 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35459 ⟨trivial, a35458, trivial⟩

theorem a35460 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0886.g35460 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35461 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0886.g35461 ⟨a35460, a35459, trivial, trivial⟩

theorem a35462 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35462 ⟨trivial, a35461, trivial⟩

theorem a35463 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0886.g35463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35464 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0886.g35464 ⟨a35463, a35462, trivial, a35455, trivial⟩

theorem a35465 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0886.g35465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35466 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0886.g35466 ⟨a35465, trivial, trivial, trivial⟩

theorem a35467 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0886.g35467 ⟨trivial, trivial, trivial, trivial⟩

theorem a35468 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0886.g35468 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35469 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0886.g35469 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a35468, trivial⟩

theorem a35470 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0886.g35470 ⟨a35469, a35467, a35466, trivial⟩

theorem a35471 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35471 ⟨trivial, a35470, trivial⟩

theorem a35472 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0886.g35472 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35473 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35473 ⟨trivial, a35472, trivial⟩

theorem a35474 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0886.g35474 ⟨trivial, a35473, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35475 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0886.g35475 ⟨a35474, a35471, trivial, trivial, trivial⟩

theorem a35476 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0886.g35476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35477 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0886.g35477 ⟨a35476, trivial, trivial, trivial⟩

theorem a35478 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35478 ⟨trivial, a35477, trivial⟩

theorem a35479 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0886.g35479 ⟨trivial, a35478, trivial⟩

theorem a35480 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0887.g35480 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35481 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0887.g35481 ⟨a35480, trivial, trivial, trivial⟩

theorem a35482 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0887.g35482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35483 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0887.g35483 ⟨a35482, trivial, a35481, trivial⟩

theorem a35484 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0887.g35484 ⟨trivial, a35483, trivial⟩

theorem a35485 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0887.g35485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35486 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0887.g35486 ⟨a35485, a35484, a35479, trivial, trivial⟩

theorem a35487 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0887.g35487 ⟨trivial, a35486, trivial⟩

theorem a35488 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0887.g35488 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35489 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0887.g35489 ⟨trivial, trivial, trivial, trivial, trivial, a35488, trivial⟩

theorem a35490 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0887.g35490 ⟨a35489, a35487, a35475, trivial⟩

theorem a35491 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0887.g35491 ⟨a35490, trivial⟩

theorem a35492 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0887.g35492 ⟨trivial, trivial, trivial, trivial⟩

theorem a35493 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0887.g35493 ⟨a35492, trivial⟩

theorem a35494 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0887.g35494 ⟨a35493, a35491, trivial, trivial⟩

theorem a35495 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0887.g35495 ⟨trivial, trivial, trivial, trivial⟩

theorem a35496 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0887.g35496 ⟨trivial, trivial, trivial, trivial⟩

theorem a35497 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0887.g35497 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35498 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0887.g35498 ⟨trivial, a35497, trivial⟩

theorem a35499 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0887.g35499 ⟨trivial, trivial, trivial⟩

theorem a35500 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0887.g35500 ⟨trivial, a35499, trivial, trivial⟩

theorem a35501 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0887.g35501 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35502 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0887.g35502 ⟨a35501, a35500, trivial, trivial, trivial, trivial, a35498, trivial⟩

theorem a35503 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0887.g35503 ⟨a35502, a35496, trivial, trivial⟩

theorem a35504 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0887.g35504 ⟨trivial, trivial, trivial⟩

theorem a35505 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0887.g35505 ⟨trivial, a35504, trivial⟩

theorem a35506 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0887.g35506 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35507 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0887.g35507 ⟨a35506, a35505, trivial, trivial, trivial⟩

theorem a35508 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0887.g35508 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35509 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0887.g35509 ⟨trivial, a35508, trivial⟩

theorem a35510 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0887.g35510 ⟨trivial, a35509, trivial, trivial⟩

theorem a35511 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0887.g35511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35512 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 46 Block0887.g35512 ⟨a35511, trivial, a35510, trivial, trivial, trivial, a35507, trivial⟩

theorem a35513 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0887.g35513 ⟨a35512, a35503, trivial⟩

theorem a35514 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0887.g35514 ⟨trivial, a35513, trivial⟩

theorem a35515 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0887.g35515 ⟨trivial, trivial, trivial⟩

theorem a35516 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0887.g35516 ⟨trivial, trivial, trivial, trivial⟩

theorem a35517 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0887.g35517 ⟨trivial, trivial, a35516, trivial⟩

theorem a35518 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0887.g35518 ⟨trivial, a35517, trivial⟩

theorem a35519 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0887.g35519 ⟨trivial, a35518, trivial, trivial, trivial, trivial, a35515, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
