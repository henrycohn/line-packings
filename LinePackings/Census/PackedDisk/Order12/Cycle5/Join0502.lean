module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2008
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2009
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2010
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2011
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0501

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a80320 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2008.g80320 ⟨trivial, a80319, trivial⟩

theorem a80321 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2008.g80321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80322 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2008.g80322 ⟨a80321, a80320, trivial, trivial, trivial⟩

theorem a80323 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2008.g80323 ⟨a80322, a80318, trivial⟩

theorem a80324 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2008.g80324 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80325 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2008.g80325 ⟨trivial, a80324, trivial⟩

theorem a80326 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2008.g80326 ⟨trivial, trivial, trivial, trivial⟩

theorem a80327 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2008.g80327 ⟨trivial, trivial, trivial, trivial, trivial, a80326, trivial⟩

theorem a80328 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2008.g80328 ⟨a80327, trivial, trivial, a80325, trivial⟩

theorem a80329 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2008.g80329 ⟨a80328, a80323, trivial⟩

theorem a80330 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2008.g80330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80331 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2008.g80331 ⟨a80330, trivial, trivial⟩

theorem a80332 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2008.g80332 ⟨trivial, trivial, trivial⟩

theorem a80333 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2008.g80333 ⟨trivial, a80332, trivial⟩

theorem a80334 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2008.g80334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80335 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2008.g80335 ⟨a80334, a80333, a80331, trivial⟩

theorem a80336 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2008.g80336 ⟨trivial, trivial, trivial, trivial⟩

theorem a80337 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2008.g80337 ⟨trivial, a80336, trivial⟩

theorem a80338 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2008.g80338 ⟨trivial, a80337, trivial⟩

theorem a80339 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2008.g80339 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80340 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2008.g80340 ⟨trivial, trivial, trivial, trivial⟩

theorem a80341 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2008.g80341 ⟨trivial, a80340, trivial⟩

theorem a80342 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2008.g80342 ⟨trivial, a80341, trivial, trivial, trivial, trivial, a80339, trivial⟩

theorem a80343 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2008.g80343 ⟨a80342, a80338, trivial, trivial, a80335, trivial⟩

theorem a80344 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2008.g80344 ⟨a80343, a80329, trivial⟩

theorem a80345 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2008.g80345 ⟨trivial, trivial, trivial⟩

theorem a80346 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2008.g80346 ⟨a80345, a80344, trivial⟩

theorem a80347 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2008.g80347 ⟨trivial, trivial, trivial, trivial⟩

theorem a80348 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2008.g80348 ⟨trivial, a80347, trivial⟩

theorem a80349 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2008.g80349 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80350 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2008.g80350 ⟨a80349, a80348, trivial, trivial⟩

theorem a80351 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2008.g80351 ⟨trivial, a80350, trivial⟩

theorem a80352 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2008.g80352 ⟨trivial, trivial, trivial, trivial⟩

theorem a80353 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2008.g80353 ⟨trivial, a80352, trivial⟩

theorem a80354 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2008.g80354 ⟨trivial, a80353, trivial⟩

theorem a80355 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2008.g80355 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80356 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2008.g80356 ⟨trivial, a80355, trivial⟩

theorem a80357 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2008.g80357 ⟨trivial, trivial, trivial, trivial⟩

theorem a80358 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2008.g80358 ⟨trivial, a80357, trivial⟩

theorem a80359 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2008.g80359 ⟨trivial, a80358, trivial, trivial, trivial, a80356, trivial⟩

theorem a80360 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2009.g80360 ⟨a80359, a80354, a80351, trivial⟩

theorem a80361 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2009.g80361 ⟨trivial, trivial, trivial⟩

theorem a80362 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2009.g80362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80363 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2009.g80363 ⟨a80362, trivial, a80361, trivial⟩

theorem a80364 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2009.g80364 ⟨trivial, a80363, trivial⟩

theorem a80365 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2009.g80365 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80366 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2009.g80366 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80367 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2009.g80367 ⟨trivial, a80366, trivial⟩

theorem a80368 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2009.g80368 ⟨trivial, a80367, trivial, trivial, trivial, trivial, a80365, trivial⟩

theorem a80369 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2009.g80369 ⟨a80368, a80364, trivial, a80360, trivial⟩

theorem a80370 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2009.g80370 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80371 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2009.g80371 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80372 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2009.g80372 ⟨trivial, a80371, trivial⟩

theorem a80373 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2009.g80373 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80374 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2009.g80374 ⟨trivial, trivial, trivial, trivial, trivial, a80373, trivial⟩

theorem a80375 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2009.g80375 ⟨a80374, a80372, a80370, trivial⟩

theorem a80376 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2009.g80376 ⟨trivial, a80375, trivial⟩

theorem a80377 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2009.g80377 ⟨trivial, trivial, trivial, trivial⟩

theorem a80378 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2009.g80378 ⟨a80377, a80376, trivial⟩

theorem a80379 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2009.g80379 ⟨trivial, trivial, trivial, trivial⟩

theorem a80380 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2009.g80380 ⟨a80379, a80378, trivial⟩

theorem a80381 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2009.g80381 ⟨trivial, trivial, trivial, trivial⟩

theorem a80382 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2009.g80382 ⟨trivial, a80381, trivial⟩

theorem a80383 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2009.g80383 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80384 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2009.g80384 ⟨a80383, a80382, trivial, trivial⟩

theorem a80385 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2009.g80385 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80386 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2009.g80386 ⟨a80385, a80384, trivial⟩

theorem a80387 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2009.g80387 ⟨trivial, a80386, trivial⟩

theorem a80388 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2009.g80388 ⟨trivial, a80387, trivial⟩

theorem a80389 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2009.g80389 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80390 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2009.g80390 ⟨trivial, a80389, trivial⟩

theorem a80391 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2009.g80391 ⟨trivial, trivial, trivial⟩

theorem a80392 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2009.g80392 ⟨trivial, trivial, trivial, trivial, a80391, trivial⟩

theorem a80393 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2009.g80393 ⟨a80392, a80390, trivial⟩

theorem a80394 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2009.g80394 ⟨trivial, trivial, trivial⟩

theorem a80395 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2009.g80395 ⟨trivial, a80394, trivial⟩

theorem a80396 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2009.g80396 ⟨trivial, a80395, trivial⟩

theorem a80397 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2009.g80397 ⟨trivial, trivial, trivial, trivial⟩

theorem a80398 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2009.g80398 ⟨trivial, trivial, trivial, trivial⟩

theorem a80399 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2009.g80399 ⟨trivial, a80398, trivial⟩

theorem a80400 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2010.g80400 ⟨trivial, a80399, trivial, trivial, trivial, a80397, trivial⟩

theorem a80401 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2010.g80401 ⟨a80400, a80396, a80393, trivial⟩

theorem a80402 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2010.g80402 ⟨trivial, a80401, trivial⟩

theorem a80403 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2010.g80403 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80404 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2010.g80404 ⟨trivial, a80403, trivial⟩

theorem a80405 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2010.g80405 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80406 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2010.g80406 ⟨trivial, a80405, trivial⟩

theorem a80407 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2010.g80407 ⟨trivial, a80406, trivial⟩

theorem a80408 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2010.g80408 ⟨trivial, a80407, trivial, a80404, trivial⟩

theorem a80409 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2010.g80409 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80410 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2010.g80410 ⟨trivial, a80409, trivial⟩

theorem a80411 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2010.g80411 ⟨trivial, a80410, trivial, trivial, a80408, trivial⟩

theorem a80412 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2010.g80412 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80413 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2010.g80413 ⟨a80412, trivial⟩

theorem a80414 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2010.g80414 ⟨trivial, a80413, trivial⟩

theorem a80415 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2010.g80415 ⟨trivial, a80414, trivial⟩

theorem a80416 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2010.g80416 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80417 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2010.g80417 ⟨trivial, trivial, a80416, trivial⟩

theorem a80418 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2010.g80418 ⟨trivial, a80417, trivial⟩

theorem a80419 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2010.g80419 ⟨trivial, a80418, trivial⟩

theorem a80420 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2010.g80420 ⟨trivial, trivial, trivial, trivial⟩

theorem a80421 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2010.g80421 ⟨trivial, trivial, trivial, trivial⟩

theorem a80422 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2010.g80422 ⟨trivial, a80421, trivial⟩

theorem a80423 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2010.g80423 ⟨trivial, a80422, trivial, a80420, trivial⟩

theorem a80424 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2010.g80424 ⟨trivial, a80423, trivial⟩

theorem a80425 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2010.g80425 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80426 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2010.g80426 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a80425, trivial⟩

theorem a80427 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2010.g80427 ⟨a80426, a80424, a80419, a80415, trivial, trivial, trivial, a80411, trivial⟩

theorem a80428 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2010.g80428 ⟨a80427, a80402, a80388, a80380, trivial, trivial, trivial, a80369, trivial⟩

theorem a80429 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2010.g80429 ⟨a80428, a80346, a80315, trivial, trivial, a80296, trivial⟩

theorem a80430 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2010.g80430 ⟨a80429, trivial, trivial⟩

theorem a80431 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2010.g80431 ⟨trivial, trivial, trivial, trivial⟩

theorem a80432 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2010.g80432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80433 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2010.g80433 ⟨a80432, trivial, trivial, trivial, trivial, a80431, trivial⟩

theorem a80434 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2010.g80434 ⟨a80433, trivial, trivial⟩

theorem a80435 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2010.g80435 ⟨trivial, a80434, trivial⟩

theorem a80436 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2010.g80436 ⟨a80435, a80430, trivial⟩

theorem a80437 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2010.g80437 ⟨trivial, trivial, trivial, trivial⟩

theorem a80438 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2010.g80438 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80439 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2010.g80439 ⟨trivial, a80438, trivial⟩

theorem a80440 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2011.g80440 ⟨trivial, a80439, trivial, trivial, trivial, a80437, trivial⟩

theorem a80441 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2011.g80441 ⟨a80440, trivial, trivial⟩

theorem a80442 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2011.g80442 ⟨trivial, a80441, trivial⟩

theorem a80443 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2011.g80443 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80444 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2011.g80444 ⟨a80443, a80442, trivial⟩

theorem a80445 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2011.g80445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80446 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2011.g80446 ⟨a80445, trivial, a80444, trivial⟩

theorem a80447 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2011.g80447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80448 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2011.g80448 ⟨trivial, trivial, a80447, trivial⟩

theorem a80449 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2011.g80449 ⟨trivial, a80448, trivial⟩

theorem a80450 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2011.g80450 ⟨trivial, trivial, trivial⟩

theorem a80451 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2011.g80451 ⟨trivial, trivial, trivial⟩

theorem a80452 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2011.g80452 ⟨trivial, a80451, trivial⟩

theorem a80453 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2011.g80453 ⟨trivial, a80452, trivial, a80450, trivial⟩

theorem a80454 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2011.g80454 ⟨trivial, trivial, trivial, trivial⟩

theorem a80455 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2011.g80455 ⟨trivial, a80454, trivial⟩

theorem a80456 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2011.g80456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80457 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2011.g80457 ⟨a80456, a80455, trivial, trivial⟩

theorem a80458 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2011.g80458 ⟨trivial, a80457, trivial⟩

theorem a80459 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2011.g80459 ⟨trivial, a80458, trivial⟩

theorem a80460 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2011.g80460 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80461 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2011.g80461 ⟨a80460, a80459, trivial⟩

theorem a80462 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2011.g80462 ⟨trivial, a80461, trivial⟩

theorem a80463 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2011.g80463 ⟨trivial, trivial, trivial, trivial⟩

theorem a80464 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2011.g80464 ⟨trivial, a80463, trivial⟩

theorem a80465 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2011.g80465 ⟨trivial, trivial, a80464, trivial⟩

theorem a80466 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2011.g80466 ⟨trivial, trivial, trivial, a80465, trivial⟩

theorem a80467 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2011.g80467 ⟨trivial, trivial, trivial, trivial⟩

theorem a80468 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2011.g80468 ⟨trivial, a80467, trivial⟩

theorem a80469 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2011.g80469 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80470 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2011.g80470 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80471 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2011.g80471 ⟨trivial, a80470, trivial⟩

theorem a80472 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2011.g80472 ⟨trivial, a80471, trivial⟩

theorem a80473 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2011.g80473 ⟨trivial, trivial, a80472, trivial⟩

theorem a80474 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2011.g80474 ⟨trivial, a80473, trivial⟩

theorem a80475 : GoodAt (mkPar 12 5) tab12 [9, 6, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2011.g80475 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80476 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 10 174 Block2011.g80476 ⟨a80475, a80474, trivial, a80469, trivial, a80468, trivial, trivial, trivial, a80466, trivial⟩

theorem a80477 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2011.g80477 ⟨a80476, a80462, a80453, a80449, trivial, trivial, a80446, trivial⟩

theorem a80478 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2011.g80478 ⟨a80477, trivial, trivial⟩

theorem a80479 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2011.g80479 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
