module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0408
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0409
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0410
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0411
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0101

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a16320 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0408.g16320 ⟨a16319, trivial, trivial, trivial⟩

theorem a16321 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0408.g16321 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16322 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0408.g16322 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16323 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0408.g16323 ⟨a16322, trivial, trivial, a16321, trivial⟩

theorem a16324 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0408.g16324 ⟨a16323, trivial, trivial, a16320, trivial⟩

theorem a16325 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0408.g16325 ⟨a16324, a16318, trivial⟩

theorem a16326 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0408.g16326 ⟨trivial, trivial, trivial⟩

theorem a16327 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0408.g16327 ⟨a16326, a16325, trivial⟩

theorem a16328 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0408.g16328 ⟨trivial, trivial, trivial⟩

theorem a16329 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0408.g16329 ⟨trivial, trivial, trivial⟩

theorem a16330 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0408.g16330 ⟨trivial, a16329, a16328, trivial⟩

theorem a16331 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0408.g16331 ⟨a16330, a16327, trivial⟩

theorem a16332 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0408.g16332 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16333 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0408.g16333 ⟨a16332, trivial, trivial, trivial⟩

theorem a16334 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0408.g16334 ⟨trivial, trivial, trivial⟩

theorem a16335 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0408.g16335 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16336 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0408.g16336 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16337 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0408.g16337 ⟨a16336, trivial, trivial, trivial, a16335, trivial⟩

theorem a16338 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0408.g16338 ⟨a16337, a16334, a16333, trivial⟩

theorem a16339 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0408.g16339 ⟨trivial, a16338, trivial⟩

theorem a16340 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0408.g16340 ⟨trivial, trivial, trivial, trivial⟩

theorem a16341 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0408.g16341 ⟨a16340, a16339, trivial⟩

theorem a16342 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0408.g16342 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16343 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0408.g16343 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16344 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0408.g16344 ⟨trivial, trivial, trivial, trivial, a16343, trivial⟩

theorem a16345 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0408.g16345 ⟨a16344, trivial, a16342, trivial⟩

theorem a16346 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0408.g16346 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16347 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0408.g16347 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16348 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0408.g16348 ⟨trivial, a16347, trivial⟩

theorem a16349 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0408.g16349 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16350 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0408.g16350 ⟨a16349, a16348, trivial, a16346, trivial⟩

theorem a16351 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0408.g16351 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16352 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0408.g16352 ⟨trivial, a16351, trivial⟩

theorem a16353 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0408.g16353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16354 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0408.g16354 ⟨trivial, trivial, trivial, trivial, trivial, a16353, trivial⟩

theorem a16355 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0408.g16355 ⟨a16354, a16352, trivial, trivial, a16350, trivial⟩

theorem a16356 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0408.g16356 ⟨a16355, a16345, trivial⟩

theorem a16357 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0408.g16357 ⟨trivial, a16356, trivial⟩

theorem a16358 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0408.g16358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16359 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0408.g16359 ⟨trivial, trivial, trivial, trivial, a16358, trivial⟩

theorem a16360 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0409.g16360 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16361 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16361 ⟨trivial, a16360, trivial⟩

theorem a16362 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0409.g16362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16363 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0409.g16363 ⟨trivial, trivial, trivial, trivial, trivial, a16362, trivial⟩

theorem a16364 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0409.g16364 ⟨a16363, a16361, a16359, trivial⟩

theorem a16365 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0409.g16365 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16366 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0409.g16366 ⟨trivial, trivial, trivial, trivial, a16365, trivial⟩

theorem a16367 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0409.g16367 ⟨a16366, a16364, trivial⟩

theorem a16368 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0409.g16368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16369 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0409.g16369 ⟨a16368, trivial, trivial, trivial, trivial⟩

theorem a16370 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0409.g16370 ⟨a16369, trivial⟩

theorem a16371 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16371 ⟨trivial, a16370, trivial⟩

theorem a16372 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0409.g16372 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16373 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0409.g16373 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16374 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16374 ⟨trivial, a16373, trivial⟩

theorem a16375 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0409.g16375 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16376 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0409.g16376 ⟨trivial, trivial, trivial, trivial, trivial, a16375, trivial⟩

theorem a16377 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0409.g16377 ⟨a16376, a16374, a16372, trivial⟩

theorem a16378 : GoodAt (mkPar 10 4) tab10 [2, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16378 ⟨trivial, a16377, trivial⟩

theorem a16379 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0409.g16379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16380 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0409.g16380 ⟨trivial, trivial, trivial, a16379, trivial⟩

theorem a16381 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0409.g16381 ⟨trivial, trivial, a16380, trivial⟩

theorem a16382 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0409.g16382 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16383 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0409.g16383 ⟨a16382, trivial⟩

theorem a16384 : GoodAt (mkPar 10 4) tab10 [3, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0409.g16384 ⟨trivial, a16383, trivial, a16381, trivial⟩

theorem a16385 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0409.g16385 ⟨a16384, a16378, a16371, a16367, trivial⟩

theorem a16386 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0409.g16386 ⟨a16385, a16357, a16341, trivial⟩

theorem a16387 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0409.g16387 ⟨a16386, a16331, trivial⟩

theorem a16388 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0409.g16388 ⟨trivial, trivial, trivial⟩

theorem a16389 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16389 ⟨trivial, a16388, trivial⟩

theorem a16390 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0409.g16390 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16391 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0409.g16391 ⟨a16390, a16389, trivial, trivial⟩

theorem a16392 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0409.g16392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16393 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0409.g16393 ⟨a16392, trivial, trivial⟩

theorem a16394 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0409.g16394 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16395 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0409.g16395 ⟨a16394, trivial, trivial, trivial, a16393, trivial⟩

theorem a16396 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0409.g16396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16397 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0409.g16397 ⟨a16396, a16395, trivial⟩

theorem a16398 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0409.g16398 ⟨trivial, trivial, trivial, trivial⟩

theorem a16399 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0409.g16399 ⟨trivial, trivial, trivial, trivial, a16398, trivial⟩

theorem a16400 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0410.g16400 ⟨a16399, trivial, a16397, trivial⟩

theorem a16401 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0410.g16401 ⟨trivial, trivial, trivial, trivial⟩

theorem a16402 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0410.g16402 ⟨trivial, trivial, trivial, trivial⟩

theorem a16403 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0410.g16403 ⟨trivial, trivial, trivial, trivial, a16402, trivial⟩

theorem a16404 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0410.g16404 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16405 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16405 ⟨trivial, a16404, trivial⟩

theorem a16406 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0410.g16406 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16407 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0410.g16407 ⟨a16406, a16405, a16403, trivial⟩

theorem a16408 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0410.g16408 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16409 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0410.g16409 ⟨trivial, trivial, trivial, trivial, a16408, trivial⟩

theorem a16410 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0410.g16410 ⟨a16409, a16407, trivial⟩

theorem a16411 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16411 ⟨trivial, a16410, trivial⟩

theorem a16412 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0410.g16412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16413 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0410.g16413 ⟨trivial, trivial, a16412, trivial⟩

theorem a16414 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0410.g16414 ⟨trivial, trivial, trivial, a16413, trivial⟩

theorem a16415 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 6, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0410.g16415 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16416 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0410.g16416 ⟨trivial, trivial, trivial, a16415, trivial⟩

theorem a16417 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0410.g16417 ⟨trivial, trivial, a16416, trivial⟩

theorem a16418 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16418 ⟨trivial, a16417, trivial⟩

theorem a16419 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0410.g16419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16420 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0410.g16420 ⟨a16419, a16418, trivial, trivial, trivial, trivial, trivial, a16414, trivial⟩

theorem a16421 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block0410.g16421 ⟨a16420, a16411, trivial, a16401, trivial, trivial, a16400, trivial⟩

theorem a16422 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0410.g16422 ⟨a16421, a16391, trivial, trivial⟩

theorem a16423 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0410.g16423 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16424 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0410.g16424 ⟨a16423, trivial, trivial⟩

theorem a16425 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0410.g16425 ⟨trivial, trivial, trivial, trivial⟩

theorem a16426 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0410.g16426 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16427 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0410.g16427 ⟨a16426, trivial, trivial, trivial, a16425, trivial⟩

theorem a16428 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0410.g16428 ⟨a16427, trivial, a16424, trivial⟩

theorem a16429 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16429 ⟨trivial, a16428, trivial⟩

theorem a16430 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0410.g16430 ⟨trivial, trivial, trivial⟩

theorem a16431 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0410.g16431 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16432 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0410.g16432 ⟨a16431, trivial, trivial, a16430, trivial⟩

theorem a16433 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0410.g16433 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16434 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0410.g16434 ⟨a16433, trivial, trivial, trivial, trivial⟩

theorem a16435 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16435 ⟨trivial, a16434, trivial⟩

theorem a16436 : GoodAt (mkPar 10 4) tab10 [4, 5, 3, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0410.g16436 ⟨trivial, trivial, trivial⟩

theorem a16437 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0410.g16437 ⟨trivial, a16436, trivial, trivial, trivial, trivial, trivial⟩

theorem a16438 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0410.g16438 ⟨a16437, a16435, trivial, trivial, trivial, a16432, trivial⟩

theorem a16439 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0410.g16439 ⟨a16438, a16429, trivial, trivial, trivial⟩

theorem a16440 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0411.g16440 ⟨trivial, trivial, trivial⟩

theorem a16441 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0411.g16441 ⟨a16440, a16439, trivial⟩

theorem a16442 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0411.g16442 ⟨trivial, trivial, trivial, trivial⟩

theorem a16443 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0411.g16443 ⟨a16442, a16441, trivial⟩

theorem a16444 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0411.g16444 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16445 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0411.g16445 ⟨trivial, trivial, trivial, trivial⟩

theorem a16446 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0411.g16446 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16447 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0411.g16447 ⟨a16446, trivial, trivial, trivial, a16445, trivial⟩

theorem a16448 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0411.g16448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16449 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0411.g16449 ⟨trivial, trivial, trivial, trivial, trivial, a16448, trivial⟩

theorem a16450 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0411.g16450 ⟨a16449, a16447, trivial⟩

theorem a16451 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0411.g16451 ⟨trivial, trivial, trivial, trivial⟩

theorem a16452 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0411.g16452 ⟨trivial, trivial, trivial, trivial, a16451, trivial⟩

theorem a16453 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0411.g16453 ⟨a16452, a16450, trivial⟩

theorem a16454 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0411.g16454 ⟨trivial, a16453, trivial⟩

theorem a16455 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0411.g16455 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16456 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0411.g16456 ⟨trivial, a16455, trivial⟩

theorem a16457 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0411.g16457 ⟨trivial, trivial, a16456, trivial⟩

theorem a16458 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 3, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0411.g16458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16459 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0411.g16459 ⟨trivial, trivial, a16458, trivial⟩

theorem a16460 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0411.g16460 ⟨trivial, trivial, a16459, trivial⟩

theorem a16461 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0411.g16461 ⟨trivial, a16460, trivial⟩

theorem a16462 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0411.g16462 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16463 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0411.g16463 ⟨a16462, a16461, trivial, trivial, trivial, trivial, trivial, a16457, trivial⟩

theorem a16464 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0411.g16464 ⟨a16463, a16454, a16444, trivial, trivial⟩

theorem a16465 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0411.g16465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16466 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0411.g16466 ⟨a16465, trivial, trivial, trivial, trivial⟩

theorem a16467 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0411.g16467 ⟨trivial, a16466, trivial⟩

theorem a16468 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0411.g16468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16469 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0411.g16469 ⟨a16468, a16467, trivial, trivial, trivial, trivial⟩

theorem a16470 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0411.g16470 ⟨trivial, a16469, trivial⟩

theorem a16471 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0411.g16471 ⟨trivial, a16470, trivial⟩

theorem a16472 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0411.g16472 ⟨trivial, trivial, trivial, trivial⟩

theorem a16473 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0411.g16473 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16474 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0411.g16474 ⟨a16473, trivial, a16472, trivial⟩

theorem a16475 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0411.g16475 ⟨trivial, a16474, trivial⟩

theorem a16476 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0411.g16476 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16477 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0411.g16477 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16478 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0411.g16478 ⟨trivial, a16477, trivial⟩

theorem a16479 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block0411.g16479 ⟨trivial, a16478, trivial, trivial, trivial, trivial, trivial, a16476, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
