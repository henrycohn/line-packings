module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0408
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0409
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0410
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0411
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0095
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0098
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0099
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0101

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a16320 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0408.g16320 ⟨trivial, trivial, trivial, trivial⟩

theorem a16321 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 4, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0408.g16321 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16322 : GoodAt (mkPar 11 4) tab11 [1, 5, 4, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0408.g16322 ⟨trivial, a16321, trivial⟩

theorem a16323 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0408.g16323 ⟨trivial, a16322, trivial, trivial⟩

theorem a16324 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0408.g16324 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16325 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0408.g16325 ⟨trivial, a16324, trivial⟩

theorem a16326 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block0408.g16326 ⟨trivial, a16325, a16323, trivial, trivial, trivial, trivial, a16320, trivial⟩

theorem a16327 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0408.g16327 ⟨a16326, a16319, a16311, trivial, a16306, trivial⟩

theorem a16328 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0408.g16328 ⟨a16327, a16302, trivial⟩

theorem a16329 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0408.g16329 ⟨trivial, trivial, trivial⟩

theorem a16330 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0408.g16330 ⟨trivial, a16329, trivial⟩

theorem a16331 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0408.g16331 ⟨a16330, a16328, trivial⟩

theorem a16332 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0408.g16332 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16333 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0408.g16333 ⟨a16332, trivial, trivial⟩

theorem a16334 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0408.g16334 ⟨trivial, trivial, trivial, trivial⟩

theorem a16335 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0408.g16335 ⟨trivial, a16334, trivial⟩

theorem a16336 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0408.g16336 ⟨trivial, a16335, trivial, trivial, trivial, trivial, trivial⟩

theorem a16337 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0408.g16337 ⟨a16336, a16333, trivial⟩

theorem a16338 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0408.g16338 ⟨trivial, trivial, trivial, trivial⟩

theorem a16339 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0408.g16339 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16340 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0408.g16340 ⟨a16339, trivial, trivial⟩

theorem a16341 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0408.g16341 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16342 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0408.g16342 ⟨a16341, trivial, trivial⟩

theorem a16343 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0408.g16343 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16344 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0408.g16344 ⟨a16343, a16342, trivial⟩

theorem a16345 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0408.g16345 ⟨trivial, a16344, trivial⟩

theorem a16346 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0408.g16346 ⟨trivial, trivial, trivial, trivial⟩

theorem a16347 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0408.g16347 ⟨trivial, a16346, trivial⟩

theorem a16348 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0408.g16348 ⟨trivial, a16347, trivial, trivial, trivial, trivial, trivial⟩

theorem a16349 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0408.g16349 ⟨a16348, a16345, a16340, trivial⟩

theorem a16350 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0408.g16350 ⟨trivial, a16349, trivial⟩

theorem a16351 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0408.g16351 ⟨trivial, trivial, trivial, trivial⟩

theorem a16352 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0408.g16352 ⟨trivial, trivial, trivial, trivial⟩

theorem a16353 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0408.g16353 ⟨trivial, a16352, trivial⟩

theorem a16354 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0408.g16354 ⟨trivial, a16353, trivial, trivial, trivial⟩

theorem a16355 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0408.g16355 ⟨trivial, a16354, trivial⟩

theorem a16356 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0408.g16356 ⟨trivial, a16355, trivial, trivial, trivial, trivial, trivial, a16351, trivial⟩

theorem a16357 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0408.g16357 ⟨a16356, a16350, a16338, trivial, trivial, a16337, trivial⟩

theorem a16358 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0408.g16358 ⟨a16357, a16331, a16286, a16283, trivial⟩

theorem a16359 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0408.g16359 ⟨trivial, trivial, trivial⟩

theorem a16360 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0409.g16360 ⟨trivial, trivial, trivial⟩

theorem a16361 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16361 ⟨trivial, a16360, trivial⟩

theorem a16362 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0409.g16362 ⟨trivial, a16361, trivial, a16359, trivial⟩

theorem a16363 : GoodAt (mkPar 11 4) tab11 [1, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16363 ⟨trivial, a16362, trivial⟩

theorem a16364 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0409.g16364 ⟨a16363, a16358, trivial⟩

theorem a16365 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0409.g16365 ⟨trivial, trivial, trivial, trivial⟩

theorem a16366 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16366 ⟨trivial, a16365, trivial⟩

theorem a16367 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0409.g16367 ⟨trivial, a16366, trivial, trivial, trivial, trivial⟩

theorem a16368 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0409.g16368 ⟨a16367, trivial, trivial, trivial⟩

theorem a16369 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0409.g16369 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16370 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0409.g16370 ⟨a16369, trivial⟩

theorem a16371 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16371 ⟨trivial, a16370, trivial⟩

theorem a16372 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0409.g16372 ⟨trivial, trivial, trivial⟩

theorem a16373 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16373 ⟨trivial, a16372, trivial⟩

theorem a16374 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16374 ⟨trivial, a16373, trivial⟩

theorem a16375 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0409.g16375 ⟨trivial, a16374, trivial, trivial⟩

theorem a16376 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0409.g16376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16377 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0409.g16377 ⟨a16376, a16375, a16371, trivial⟩

theorem a16378 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16378 ⟨trivial, a16377, trivial⟩

theorem a16379 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0409.g16379 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16380 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16380 ⟨trivial, a16379, trivial⟩

theorem a16381 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0409.g16381 ⟨trivial, a16380, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16382 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0409.g16382 ⟨a16381, a16378, trivial, a16368, trivial⟩

theorem a16383 : GoodAt (mkPar 11 4) tab11 [4, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0409.g16383 ⟨trivial, trivial, trivial⟩

theorem a16384 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0409.g16384 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16385 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0409.g16385 ⟨a16384, trivial, trivial⟩

theorem a16386 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0409.g16386 ⟨trivial, trivial, trivial⟩

theorem a16387 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0409.g16387 ⟨trivial, a16386, trivial, trivial, trivial⟩

theorem a16388 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16388 ⟨trivial, a16387, trivial⟩

theorem a16389 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0409.g16389 ⟨trivial, a16388, trivial, trivial, trivial, trivial⟩

theorem a16390 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0409.g16390 ⟨a16389, trivial, a16385, trivial⟩

theorem a16391 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0409.g16391 ⟨trivial, trivial, trivial⟩

theorem a16392 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0409.g16392 ⟨trivial, trivial, a16391, trivial⟩

theorem a16393 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0409.g16393 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16394 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0409.g16394 ⟨a16393, trivial, trivial⟩

theorem a16395 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0409.g16395 ⟨trivial, trivial, trivial⟩

theorem a16396 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16396 ⟨trivial, a16395, trivial⟩

theorem a16397 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0409.g16397 ⟨trivial, a16396, trivial⟩

theorem a16398 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0409.g16398 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16399 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0409.g16399 ⟨a16398, a16397, a16394, trivial⟩

theorem a16400 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0410.g16400 ⟨trivial, trivial, trivial, trivial⟩

theorem a16401 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0410.g16401 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16402 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0410.g16402 ⟨a16401, trivial, a16400, trivial⟩

theorem a16403 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16403 ⟨trivial, a16402, trivial⟩

theorem a16404 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0410.g16404 ⟨trivial, a16403, trivial, trivial⟩

theorem a16405 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0410.g16405 ⟨trivial, trivial, trivial, trivial⟩

theorem a16406 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0410.g16406 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16407 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16407 ⟨trivial, a16406, trivial⟩

theorem a16408 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0410.g16408 ⟨trivial, a16407, trivial, trivial⟩

theorem a16409 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0410.g16409 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16410 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16410 ⟨trivial, a16409, trivial⟩

theorem a16411 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 38 Block0410.g16411 ⟨trivial, a16410, a16408, trivial, trivial, a16405, trivial⟩

theorem a16412 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0410.g16412 ⟨a16411, a16404, a16399, trivial⟩

theorem a16413 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16413 ⟨trivial, a16412, trivial⟩

theorem a16414 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0410.g16414 ⟨trivial, trivial, trivial, trivial⟩

theorem a16415 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0410.g16415 ⟨trivial, trivial, trivial, trivial⟩

theorem a16416 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16416 ⟨trivial, a16415, trivial⟩

theorem a16417 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0410.g16417 ⟨trivial, a16416, trivial, trivial, trivial⟩

theorem a16418 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16418 ⟨trivial, a16417, trivial⟩

theorem a16419 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0410.g16419 ⟨trivial, a16418, trivial, trivial, trivial, trivial, a16414, trivial⟩

theorem a16420 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0410.g16420 ⟨a16419, a16413, a16392, trivial, a16390, trivial⟩

theorem a16421 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0410.g16421 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16422 : GoodAt (mkPar 11 4) tab11 [1, 5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16422 ⟨trivial, a16421, trivial⟩

theorem a16423 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0410.g16423 ⟨a16422, a16420, trivial⟩

theorem a16424 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0410.g16424 ⟨trivial, trivial, trivial, trivial⟩

theorem a16425 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0410.g16425 ⟨trivial, a16424, trivial, trivial, trivial⟩

theorem a16426 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16426 ⟨trivial, a16425, trivial⟩

theorem a16427 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0410.g16427 ⟨trivial, a16426, trivial, trivial, trivial, trivial⟩

theorem a16428 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0410.g16428 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16429 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 5, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0410.g16429 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16430 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 0, 5, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0410.g16430 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16431 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 0, 5, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16431 ⟨trivial, a16430, trivial⟩

theorem a16432 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 5, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0410.g16432 ⟨trivial, a16431, trivial, trivial⟩

theorem a16433 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0410.g16433 ⟨trivial, a16432, trivial, a16429, trivial⟩

theorem a16434 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16434 ⟨trivial, a16433, trivial⟩

theorem a16435 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0410.g16435 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16436 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0410.g16436 ⟨a16435, a16434, trivial, trivial, trivial, a16428, trivial⟩

theorem a16437 : GoodAt (mkPar 11 4) tab11 [5, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0410.g16437 ⟨trivial, a16436, trivial⟩

theorem a16438 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0410.g16438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16439 : GoodAt (mkPar 11 4) tab11 [5, 6, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0410.g16439 ⟨a16438, trivial⟩

theorem a16440 : GoodAt (mkPar 11 4) tab11 [6, 6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block0411.g16440 ⟨a16439, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16441 : GoodAt (mkPar 11 4) tab11 [6, 6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0411.g16441 ⟨a16440, a16437, trivial, trivial, trivial, trivial, a16427, trivial⟩

theorem a16442 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0411.g16442 ⟨a16441, a16423, a16383, trivial, trivial, trivial, a16382, trivial⟩

theorem a16443 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0411.g16443 ⟨a16442, a16364, a16251, trivial, trivial, trivial, a16244, trivial⟩

theorem a16444 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0411.g16444 ⟨a16443, a16189, a15929, trivial, a15921, trivial⟩

theorem a16445 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0411.g16445 ⟨a16444, a15700, a15226, trivial⟩

theorem a16446 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0411.g16446 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16447 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0411.g16447 ⟨a16446, trivial, trivial⟩

theorem a16448 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0411.g16448 ⟨trivial, a16447, trivial⟩

theorem a16449 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0411.g16449 ⟨trivial, a16448, trivial, trivial⟩

theorem a16450 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0411.g16450 ⟨trivial, a16449, trivial⟩

theorem a16451 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0411.g16451 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16452 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0411.g16452 ⟨a16451, trivial⟩

theorem a16453 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0411.g16453 ⟨trivial, a16452, trivial, trivial, trivial⟩

theorem a16454 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0411.g16454 ⟨a16453, a16450, trivial, trivial, trivial⟩

theorem a16455 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0411.g16455 ⟨a16454, trivial⟩

theorem a16456 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0411.g16456 ⟨a16455, trivial⟩

theorem a16457 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0411.g16457 ⟨trivial, trivial, trivial, trivial⟩

theorem a16458 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0411.g16458 ⟨a16457, trivial, trivial⟩

theorem a16459 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0411.g16459 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16460 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0411.g16460 ⟨a16459, a16458, trivial⟩

theorem a16461 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0411.g16461 ⟨trivial, a16460, trivial⟩

theorem a16462 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0411.g16462 ⟨trivial, trivial, trivial, trivial⟩

theorem a16463 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0411.g16463 ⟨trivial, trivial, trivial, trivial⟩

theorem a16464 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0411.g16464 ⟨trivial, a16463, trivial⟩

theorem a16465 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0411.g16465 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16466 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0411.g16466 ⟨a16465, a16464, trivial, trivial, a16462, trivial⟩

theorem a16467 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0411.g16467 ⟨a16466, a16461, trivial, trivial⟩

theorem a16468 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0411.g16468 ⟨a16467, a16456, trivial⟩

theorem a16469 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0411.g16469 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16470 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0411.g16470 ⟨a16469, trivial⟩

theorem a16471 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0411.g16471 ⟨a16470, trivial⟩

theorem a16472 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0411.g16472 ⟨trivial, trivial, trivial, trivial⟩

theorem a16473 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 1, 0, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0411.g16473 ⟨trivial, trivial, trivial, trivial⟩

theorem a16474 : GoodAt (mkPar 11 4) tab11 [3, 1, 1, 0, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0411.g16474 ⟨trivial, a16473, trivial⟩

theorem a16475 : GoodAt (mkPar 11 4) tab11 [4, 1, 1, 0, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0411.g16475 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16476 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0411.g16476 ⟨a16475, a16474, trivial, trivial, a16472, trivial⟩

theorem a16477 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0411.g16477 ⟨a16476, trivial, trivial⟩

theorem a16478 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0411.g16478 ⟨a16477, a16471, trivial⟩

theorem a16479 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0411.g16479 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
