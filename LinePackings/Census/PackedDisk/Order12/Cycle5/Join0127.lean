module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0508
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0509
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0510
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0511
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0126

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a20320 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0508.g20320 ⟨trivial, trivial, trivial, trivial⟩

theorem a20321 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0508.g20321 ⟨trivial, trivial, trivial, trivial⟩

theorem a20322 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0508.g20322 ⟨trivial, a20321, trivial⟩

theorem a20323 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0508.g20323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20324 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0508.g20324 ⟨a20323, a20322, a20320, trivial⟩

theorem a20325 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0508.g20325 ⟨a20324, trivial⟩

theorem a20326 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0508.g20326 ⟨trivial, a20325, a20319, trivial⟩

theorem a20327 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0508.g20327 ⟨trivial, trivial, trivial⟩

theorem a20328 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0508.g20328 ⟨trivial, trivial, a20327, trivial⟩

theorem a20329 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0508.g20329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20330 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0508.g20330 ⟨trivial, trivial, a20329, trivial⟩

theorem a20331 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0508.g20331 ⟨trivial, a20330, trivial⟩

theorem a20332 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0508.g20332 ⟨trivial, a20331, trivial, trivial, trivial, trivial, trivial⟩

theorem a20333 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0508.g20333 ⟨a20332, trivial, trivial, trivial⟩

theorem a20334 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0508.g20334 ⟨trivial, trivial, trivial, trivial⟩

theorem a20335 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0508.g20335 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20336 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0508.g20336 ⟨trivial, a20335, trivial⟩

theorem a20337 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0508.g20337 ⟨trivial, a20336, trivial, trivial, trivial, a20334, trivial⟩

theorem a20338 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0508.g20338 ⟨a20337, a20333, trivial⟩

theorem a20339 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0508.g20339 ⟨trivial, trivial, trivial, trivial⟩

theorem a20340 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0508.g20340 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a20339, trivial⟩

theorem a20341 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0508.g20341 ⟨a20340, trivial, trivial, trivial⟩

theorem a20342 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0508.g20342 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20343 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0508.g20343 ⟨trivial, trivial, trivial, trivial, trivial, a20342, trivial⟩

theorem a20344 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0508.g20344 ⟨a20343, a20341, trivial⟩

theorem a20345 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0508.g20345 ⟨trivial, a20344, trivial⟩

theorem a20346 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0508.g20346 ⟨trivial, trivial, trivial, trivial⟩

theorem a20347 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0508.g20347 ⟨trivial, trivial, a20346, trivial⟩

theorem a20348 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0508.g20348 ⟨trivial, trivial, trivial⟩

theorem a20349 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0508.g20349 ⟨trivial, a20348, trivial, trivial, trivial⟩

theorem a20350 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0508.g20350 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20351 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0508.g20351 ⟨trivial, a20350, trivial⟩

theorem a20352 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0508.g20352 ⟨trivial, a20351, a20349, trivial⟩

theorem a20353 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0508.g20353 ⟨trivial, a20352, trivial⟩

theorem a20354 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0508.g20354 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20355 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0508.g20355 ⟨a20354, a20353, trivial, trivial, trivial, a20347, trivial⟩

theorem a20356 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0508.g20356 ⟨a20355, a20345, a20338, trivial⟩

theorem a20357 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0508.g20357 ⟨trivial, a20356, trivial⟩

theorem a20358 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0508.g20358 ⟨trivial, trivial, trivial, trivial⟩

theorem a20359 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0508.g20359 ⟨trivial, trivial, trivial, trivial⟩

theorem a20360 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0509.g20360 ⟨a20359, trivial⟩

theorem a20361 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0509.g20361 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20362 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0509.g20362 ⟨trivial, a20361, trivial⟩

theorem a20363 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0509.g20363 ⟨trivial, a20362, trivial, trivial⟩

theorem a20364 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0509.g20364 ⟨trivial, trivial, trivial, trivial⟩

theorem a20365 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0509.g20365 ⟨trivial, a20364, trivial, trivial, trivial⟩

theorem a20366 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0509.g20366 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20367 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0509.g20367 ⟨trivial, a20366, trivial⟩

theorem a20368 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0509.g20368 ⟨trivial, a20367, a20365, trivial⟩

theorem a20369 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0509.g20369 ⟨trivial, a20368, trivial⟩

theorem a20370 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0509.g20370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20371 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0509.g20371 ⟨a20370, a20369, trivial, a20363, trivial⟩

theorem a20372 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0509.g20372 ⟨a20371, trivial⟩

theorem a20373 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 38 Block0509.g20373 ⟨trivial, a20372, a20360, trivial, trivial, a20358, trivial⟩

theorem a20374 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0509.g20374 ⟨a20373, a20357, a20328, a20326, trivial, a20313, trivial⟩

theorem a20375 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0509.g20375 ⟨a20374, a20301, trivial, trivial⟩

theorem a20376 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0509.g20376 ⟨a20375, trivial, trivial⟩

theorem a20377 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0509.g20377 ⟨trivial, trivial, trivial, trivial⟩

theorem a20378 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0509.g20378 ⟨trivial, a20377, trivial⟩

theorem a20379 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0509.g20379 ⟨trivial, trivial, a20378, trivial⟩

theorem a20380 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0509.g20380 ⟨trivial, trivial, trivial⟩

theorem a20381 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0509.g20381 ⟨trivial, a20380, trivial⟩

theorem a20382 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0509.g20382 ⟨trivial, a20381, trivial, trivial⟩

theorem a20383 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0509.g20383 ⟨trivial, trivial, trivial⟩

theorem a20384 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0509.g20384 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20385 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0509.g20385 ⟨trivial, trivial, a20384, trivial⟩

theorem a20386 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0509.g20386 ⟨trivial, a20385, trivial⟩

theorem a20387 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0509.g20387 ⟨trivial, a20386, trivial, trivial, trivial, trivial⟩

theorem a20388 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0509.g20388 ⟨a20387, a20383, trivial, trivial⟩

theorem a20389 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0509.g20389 ⟨trivial, a20388, trivial⟩

theorem a20390 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0509.g20390 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20391 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0509.g20391 ⟨a20390, a20389, trivial⟩

theorem a20392 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0509.g20392 ⟨trivial, a20391, trivial⟩

theorem a20393 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0509.g20393 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20394 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0509.g20394 ⟨trivial, trivial, trivial, trivial⟩

theorem a20395 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0509.g20395 ⟨trivial, a20394, trivial⟩

theorem a20396 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 10 766 Block0509.g20396 ⟨trivial, a20395, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a20393, trivial⟩

theorem a20397 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0509.g20397 ⟨a20396, a20392, a20382, trivial, trivial, a20379, trivial⟩

theorem a20398 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0509.g20398 ⟨a20397, trivial, trivial⟩

theorem a20399 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0509.g20399 ⟨trivial, trivial, trivial⟩

theorem a20400 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0510.g20400 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20401 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0510.g20401 ⟨trivial, a20400, trivial⟩

theorem a20402 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0510.g20402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a20401, trivial⟩

theorem a20403 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0510.g20403 ⟨a20402, trivial, trivial, trivial, trivial⟩

theorem a20404 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0510.g20404 ⟨a20403, a20399, trivial, trivial⟩

theorem a20405 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0510.g20405 ⟨trivial, trivial, trivial, trivial⟩

theorem a20406 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0510.g20406 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20407 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0510.g20407 ⟨a20406, trivial, trivial, trivial, a20405, trivial⟩

theorem a20408 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0510.g20408 ⟨a20407, a20404, trivial⟩

theorem a20409 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0510.g20409 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20410 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0510.g20410 ⟨a20409, trivial, trivial, trivial⟩

theorem a20411 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0510.g20411 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20412 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0510.g20412 ⟨a20411, trivial, a20410, trivial⟩

theorem a20413 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0510.g20413 ⟨trivial, trivial, trivial⟩

theorem a20414 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0510.g20414 ⟨trivial, a20413, trivial⟩

theorem a20415 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0510.g20415 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20416 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0510.g20416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a20415, trivial⟩

theorem a20417 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0510.g20417 ⟨a20416, a20414, trivial, trivial, a20412, trivial⟩

theorem a20418 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0510.g20418 ⟨a20417, a20408, trivial⟩

theorem a20419 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0510.g20419 ⟨trivial, a20418, trivial⟩

theorem a20420 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0510.g20420 ⟨trivial, trivial, trivial, trivial⟩

theorem a20421 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0510.g20421 ⟨trivial, a20420, trivial⟩

theorem a20422 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0510.g20422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20423 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0510.g20423 ⟨a20422, trivial, a20421, trivial⟩

theorem a20424 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0510.g20424 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20425 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0510.g20425 ⟨a20424, trivial, trivial, trivial⟩

theorem a20426 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0510.g20426 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20427 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0510.g20427 ⟨a20426, a20425, trivial⟩

theorem a20428 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0510.g20428 ⟨trivial, trivial, trivial⟩

theorem a20429 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0510.g20429 ⟨trivial, a20428, trivial⟩

theorem a20430 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0510.g20430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20431 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0510.g20431 ⟨a20430, a20429, a20427, trivial⟩

theorem a20432 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0510.g20432 ⟨trivial, a20431, trivial⟩

theorem a20433 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0510.g20433 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20434 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0510.g20434 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20435 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0510.g20435 ⟨trivial, a20434, trivial⟩

theorem a20436 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0510.g20436 ⟨trivial, a20435, trivial, trivial, trivial, trivial, trivial, trivial, a20433, trivial⟩

theorem a20437 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0510.g20437 ⟨a20436, a20432, trivial, trivial, trivial, a20423, trivial⟩

theorem a20438 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0510.g20438 ⟨a20437, a20419, trivial, trivial⟩

theorem a20439 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0510.g20439 ⟨trivial, trivial, trivial, trivial⟩

theorem a20440 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0511.g20440 ⟨trivial, a20439, trivial⟩

theorem a20441 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0511.g20441 ⟨a20440, a20438, trivial⟩

theorem a20442 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0511.g20442 ⟨trivial, trivial, trivial, trivial⟩

theorem a20443 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0511.g20443 ⟨trivial, a20442, trivial⟩

theorem a20444 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0511.g20444 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20445 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0511.g20445 ⟨a20444, a20443, trivial⟩

theorem a20446 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0511.g20446 ⟨trivial, a20445, trivial⟩

theorem a20447 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0511.g20447 ⟨trivial, trivial, trivial, trivial⟩

theorem a20448 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0511.g20448 ⟨trivial, a20447, trivial⟩

theorem a20449 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0511.g20449 ⟨trivial, a20448, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20450 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0511.g20450 ⟨a20449, a20446, trivial, trivial⟩

theorem a20451 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0511.g20451 ⟨trivial, trivial, trivial, trivial⟩

theorem a20452 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0511.g20452 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20453 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0511.g20453 ⟨a20452, trivial, trivial, trivial⟩

theorem a20454 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0511.g20454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20455 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0511.g20455 ⟨a20454, a20453, trivial⟩

theorem a20456 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0511.g20456 ⟨trivial, trivial, trivial, trivial⟩

theorem a20457 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0511.g20457 ⟨trivial, trivial, trivial, trivial, trivial, a20456, trivial⟩

theorem a20458 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0511.g20458 ⟨a20457, trivial, a20455, trivial⟩

theorem a20459 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0511.g20459 ⟨trivial, a20458, trivial⟩

theorem a20460 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0511.g20460 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20461 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0511.g20461 ⟨trivial, a20460, trivial⟩

theorem a20462 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0511.g20462 ⟨trivial, a20461, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20463 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0511.g20463 ⟨a20462, a20459, a20451, trivial, trivial⟩

theorem a20464 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0511.g20464 ⟨trivial, a20463, trivial⟩

theorem a20465 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0511.g20465 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20466 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0511.g20466 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20467 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0511.g20467 ⟨a20466, trivial⟩

theorem a20468 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0511.g20468 ⟨trivial, a20467, trivial, trivial⟩

theorem a20469 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0511.g20469 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20470 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0511.g20470 ⟨trivial, a20469, trivial⟩

theorem a20471 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0511.g20471 ⟨trivial, a20470, trivial, trivial, trivial, trivial⟩

theorem a20472 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0511.g20472 ⟨trivial, a20471, trivial⟩

theorem a20473 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 86 Block0511.g20473 ⟨trivial, a20472, trivial, a20468, trivial, trivial, a20465, trivial⟩

theorem a20474 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0511.g20474 ⟨a20473, a20464, trivial, trivial, trivial, a20450, trivial⟩

theorem a20475 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0511.g20475 ⟨a20474, a20441, trivial, trivial, a20398, trivial⟩

theorem a20476 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0511.g20476 ⟨a20475, a20376, trivial⟩

theorem a20477 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0511.g20477 ⟨trivial, trivial, trivial, trivial⟩

theorem a20478 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0511.g20478 ⟨a20477, trivial⟩

theorem a20479 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0511.g20479 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
