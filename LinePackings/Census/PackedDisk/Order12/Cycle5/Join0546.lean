module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2184
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2185
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2186
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2187
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0543
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0544
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0545

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a87360 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2184.g87360 ⟨trivial, a87359, trivial⟩

theorem a87361 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2184.g87361 ⟨trivial, a87360, trivial⟩

theorem a87362 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2184.g87362 ⟨trivial, trivial, trivial, trivial⟩

theorem a87363 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2184.g87363 ⟨trivial, a87362, trivial⟩

theorem a87364 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2184.g87364 ⟨trivial, a87363, trivial, trivial, trivial, trivial, trivial⟩

theorem a87365 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2184.g87365 ⟨a87364, a87361, a87357, trivial⟩

theorem a87366 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2184.g87366 ⟨trivial, a87365, trivial⟩

theorem a87367 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2184.g87367 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87368 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2184.g87368 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87369 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2184.g87369 ⟨trivial, a87368, trivial⟩

theorem a87370 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2184.g87370 ⟨trivial, a87369, trivial, trivial, a87367, trivial⟩

theorem a87371 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2184.g87371 ⟨trivial, trivial, trivial, trivial⟩

theorem a87372 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2184.g87372 ⟨trivial, trivial, a87371, trivial⟩

theorem a87373 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2184.g87373 ⟨trivial, trivial, trivial, trivial⟩

theorem a87374 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2184.g87374 ⟨trivial, a87373, trivial⟩

theorem a87375 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2184.g87375 ⟨trivial, a87374, a87372, trivial⟩

theorem a87376 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2184.g87376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87377 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2184.g87377 ⟨trivial, trivial, trivial, trivial⟩

theorem a87378 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2184.g87378 ⟨trivial, a87377, trivial, trivial, trivial⟩

theorem a87379 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2184.g87379 ⟨trivial, a87378, trivial⟩

theorem a87380 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2184.g87380 ⟨trivial, a87379, trivial, trivial, trivial⟩

theorem a87381 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2184.g87381 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87382 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2184.g87382 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87383 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2184.g87383 ⟨trivial, a87382, trivial⟩

theorem a87384 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2184.g87384 ⟨trivial, a87383, trivial, trivial⟩

theorem a87385 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2184.g87385 ⟨trivial, trivial, trivial, trivial⟩

theorem a87386 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2184.g87386 ⟨trivial, a87385, trivial, trivial, trivial⟩

theorem a87387 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2184.g87387 ⟨trivial, a87386, trivial⟩

theorem a87388 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2184.g87388 ⟨trivial, a87387, a87384, a87381, trivial⟩

theorem a87389 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2184.g87389 ⟨trivial, a87388, trivial⟩

theorem a87390 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2184.g87390 ⟨trivial, a87389, trivial, a87380, trivial⟩

theorem a87391 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2184.g87391 ⟨trivial, a87390, trivial⟩

theorem a87392 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2184.g87392 ⟨trivial, a87391, a87376, trivial⟩

theorem a87393 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2184.g87393 ⟨trivial, trivial, trivial, trivial⟩

theorem a87394 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2184.g87394 ⟨trivial, a87393, trivial⟩

theorem a87395 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2184.g87395 ⟨trivial, a87394, trivial, trivial⟩

theorem a87396 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2184.g87396 ⟨trivial, trivial, trivial, trivial⟩

theorem a87397 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2184.g87397 ⟨trivial, trivial, a87396, trivial⟩

theorem a87398 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2184.g87398 ⟨trivial, a87397, trivial⟩

theorem a87399 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2184.g87399 ⟨trivial, a87398, trivial, a87395, trivial⟩

theorem a87400 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2185.g87400 ⟨trivial, a87399, trivial⟩

theorem a87401 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 8, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2185.g87401 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87402 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2185.g87402 ⟨a87401, trivial⟩

theorem a87403 : GoodAt (mkPar 12 5) tab12 [6, 8, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2185.g87403 ⟨a87402, trivial, trivial⟩

theorem a87404 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2185.g87404 ⟨trivial, a87403, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87405 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2185.g87405 ⟨a87404, a87400, a87392, a87375, trivial, trivial, trivial, trivial, a87370, trivial⟩

theorem a87406 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2185.g87406 ⟨a87405, a87366, a87351, a87297, a87284, trivial, trivial, a87282, trivial⟩

theorem a87407 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2185.g87407 ⟨a87406, a87252, a87187, trivial, trivial, a87133, trivial⟩

theorem a87408 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2185.g87408 ⟨a87407, a87036, trivial⟩

theorem a87409 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2185.g87409 ⟨trivial, trivial, trivial, trivial⟩

theorem a87410 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2185.g87410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87411 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2185.g87411 ⟨a87410, trivial, trivial, trivial, trivial⟩

theorem a87412 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2185.g87412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87413 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2185.g87413 ⟨a87412, a87411, trivial⟩

theorem a87414 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2185.g87414 ⟨a87413, trivial⟩

theorem a87415 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2185.g87415 ⟨trivial, a87414, trivial⟩

theorem a87416 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2185.g87416 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87417 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2185.g87417 ⟨a87416, a87415, a87409, trivial⟩

theorem a87418 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2185.g87418 ⟨a87417, trivial⟩

theorem a87419 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2185.g87419 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87420 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2185.g87420 ⟨a87419, trivial, trivial⟩

theorem a87421 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2185.g87421 ⟨a87420, a87418, trivial⟩

theorem a87422 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2185.g87422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87423 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2185.g87423 ⟨a87422, trivial, trivial, trivial, trivial⟩

theorem a87424 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2185.g87424 ⟨a87423, a87421, trivial⟩

theorem a87425 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2185.g87425 ⟨trivial, trivial, trivial⟩

theorem a87426 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2185.g87426 ⟨trivial, trivial, a87425, trivial⟩

theorem a87427 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2185.g87427 ⟨trivial, trivial, trivial, trivial⟩

theorem a87428 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2185.g87428 ⟨trivial, trivial, trivial⟩

theorem a87429 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2185.g87429 ⟨a87428, trivial⟩

theorem a87430 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2185.g87430 ⟨trivial, trivial, trivial, trivial⟩

theorem a87431 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block2185.g87431 ⟨trivial, trivial, a87430, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87432 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2185.g87432 ⟨a87431, a87429, a87427, trivial, trivial, a87426, trivial⟩

theorem a87433 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2185.g87433 ⟨a87432, a87424, trivial⟩

theorem a87434 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2185.g87434 ⟨trivial, trivial, trivial⟩

theorem a87435 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2185.g87435 ⟨a87434, a87433, trivial⟩

theorem a87436 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2185.g87436 ⟨a87435, a87408, trivial⟩

theorem a87437 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2185.g87437 ⟨trivial, trivial, trivial, trivial⟩

theorem a87438 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2185.g87438 ⟨trivial, a87437, trivial⟩

theorem a87439 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2185.g87439 ⟨a87438, trivial⟩

theorem a87440 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2186.g87440 ⟨trivial, trivial, trivial⟩

theorem a87441 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2186.g87441 ⟨a87440, trivial⟩

theorem a87442 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2186.g87442 ⟨trivial, a87441, trivial, a87439, trivial⟩

theorem a87443 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2186.g87443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87444 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2186.g87444 ⟨a87443, trivial, trivial, trivial, trivial⟩

theorem a87445 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2186.g87445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87446 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2186.g87446 ⟨a87445, a87444, trivial⟩

theorem a87447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2186.g87447 ⟨a87446, trivial⟩

theorem a87448 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 1, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2186.g87448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87449 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2186.g87449 ⟨a87448, trivial, trivial, trivial, trivial⟩

theorem a87450 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2186.g87450 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87451 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2186.g87451 ⟨trivial, trivial, trivial, trivial, trivial, a87450, trivial⟩

theorem a87452 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2186.g87452 ⟨a87451, a87449, trivial⟩

theorem a87453 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2186.g87453 ⟨a87452, trivial⟩

theorem a87454 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2186.g87454 ⟨trivial, trivial, trivial⟩

theorem a87455 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2186.g87455 ⟨a87454, trivial⟩

theorem a87456 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2186.g87456 ⟨a87455, a87453, a87447, trivial⟩

theorem a87457 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2186.g87457 ⟨trivial, trivial, trivial⟩

theorem a87458 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2186.g87458 ⟨a87457, trivial⟩

theorem a87459 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 3, 2, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2186.g87459 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87460 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 3, 2, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2186.g87460 ⟨trivial, trivial, trivial, trivial, a87459, trivial⟩

theorem a87461 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 2, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2186.g87461 ⟨trivial, a87460, trivial⟩

theorem a87462 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 3, 2, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2186.g87462 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87463 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2186.g87463 ⟨a87462, a87461, trivial, trivial, trivial, trivial, trivial⟩

theorem a87464 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 2, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2186.g87464 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87465 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2186.g87465 ⟨a87464, trivial, trivial, a87463, trivial⟩

theorem a87466 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2186.g87466 ⟨a87465, trivial⟩

theorem a87467 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block2186.g87467 ⟨trivial, a87466, a87458, trivial, trivial, trivial⟩

theorem a87468 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2186.g87468 ⟨a87467, a87456, a87442, trivial⟩

theorem a87469 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2186.g87469 ⟨a87468, trivial⟩

theorem a87470 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2186.g87470 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87471 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2186.g87471 ⟨trivial, a87470, trivial, trivial, trivial, trivial⟩

theorem a87472 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2186.g87472 ⟨a87471, trivial, trivial⟩

theorem a87473 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2186.g87473 ⟨a87472, a87469, trivial⟩

theorem a87474 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2186.g87474 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87475 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2186.g87475 ⟨a87474, trivial, trivial⟩

theorem a87476 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2186.g87476 ⟨trivial, a87475, trivial⟩

theorem a87477 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 3, 3, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2186.g87477 ⟨trivial, trivial, trivial, trivial⟩

theorem a87478 : GoodAt (mkPar 12 5) tab12 [2, 1, 3, 3, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2186.g87478 ⟨a87477, trivial⟩

theorem a87479 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2186.g87479 ⟨trivial, a87478, trivial, trivial, trivial⟩

theorem a87480 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2187.g87480 ⟨trivial, trivial, trivial, a87479, trivial, trivial⟩

theorem a87481 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2187.g87481 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87482 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2187.g87482 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87483 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2187.g87483 ⟨trivial, a87482, trivial⟩

theorem a87484 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2187.g87484 ⟨trivial, a87483, trivial, trivial⟩

theorem a87485 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2187.g87485 ⟨trivial, a87484, trivial⟩

theorem a87486 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2187.g87486 ⟨trivial, a87485, trivial⟩

theorem a87487 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2187.g87487 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87488 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 7 Block2187.g87488 ⟨a87487, a87486, a87481, a87480, trivial, trivial, trivial, trivial⟩

theorem a87489 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2187.g87489 ⟨a87488, trivial, trivial, a87476, trivial⟩

theorem a87490 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2187.g87490 ⟨a87489, a87473, trivial⟩

theorem a87491 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2187.g87491 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87492 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2187.g87492 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87493 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2187.g87493 ⟨a87492, trivial⟩

theorem a87494 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2187.g87494 ⟨trivial, a87493, trivial, trivial, trivial⟩

theorem a87495 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2187.g87495 ⟨trivial, trivial, trivial, a87494, trivial⟩

theorem a87496 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2187.g87496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87497 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2187.g87497 ⟨a87496, a87495, a87491, trivial, trivial⟩

theorem a87498 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2187.g87498 ⟨a87497, trivial, trivial⟩

theorem a87499 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2187.g87499 ⟨trivial, a87498, trivial⟩

theorem a87500 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2187.g87500 ⟨trivial, trivial, trivial⟩

theorem a87501 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2187.g87501 ⟨trivial, a87500, trivial⟩

theorem a87502 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2187.g87502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87503 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2187.g87503 ⟨a87502, a87501, a87499, trivial⟩

theorem a87504 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 3, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2187.g87504 ⟨trivial, trivial, trivial⟩

theorem a87505 : GoodAt (mkPar 12 5) tab12 [2, 1, 3, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2187.g87505 ⟨trivial, a87504, trivial⟩

theorem a87506 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2187.g87506 ⟨trivial, a87505, trivial, trivial, trivial⟩

theorem a87507 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2187.g87507 ⟨trivial, trivial, trivial, a87506, trivial, trivial⟩

theorem a87508 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2187.g87508 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87509 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2187.g87509 ⟨a87508, trivial, trivial⟩

theorem a87510 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2187.g87510 ⟨trivial, a87509, trivial⟩

theorem a87511 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2187.g87511 ⟨trivial, a87510, trivial⟩

theorem a87512 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 4, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2187.g87512 ⟨trivial, trivial, trivial⟩

theorem a87513 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 4, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2187.g87513 ⟨trivial, a87512, trivial, trivial, trivial, trivial⟩

theorem a87514 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 4, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2187.g87514 ⟨a87513, trivial, trivial⟩

theorem a87515 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2187.g87515 ⟨trivial, a87514, trivial⟩

theorem a87516 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2187.g87516 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87517 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2187.g87517 ⟨a87516, a87515, trivial⟩

theorem a87518 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2187.g87518 ⟨trivial, a87517, trivial⟩

theorem a87519 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2187.g87519 ⟨trivial, a87518, trivial, a87511, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
