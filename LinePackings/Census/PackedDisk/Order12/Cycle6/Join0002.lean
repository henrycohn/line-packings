module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0008
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0009
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0010
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0011
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Join0001

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6

theorem a320 : GoodAt (mkPar 12 6) tab12 [2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0008.g320 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a321 : GoodAt (mkPar 12 6) tab12 [0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0008.g321 ⟨a320, a319, trivial, trivial⟩

theorem a322 : GoodAt (mkPar 12 6) tab12 [5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0008.g322 ⟨trivial, a321, trivial⟩

theorem a323 : GoodAt (mkPar 12 6) tab12 [0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0008.g323 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a324 : GoodAt (mkPar 12 6) tab12 [0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0008.g324 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a325 : GoodAt (mkPar 12 6) tab12 [7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0008.g325 ⟨trivial, a324, trivial⟩

theorem a326 : GoodAt (mkPar 12 6) tab12 [8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 11 2047 Block0008.g326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a327 : GoodAt (mkPar 12 6) tab12 [6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 126 Block0008.g327 ⟨a326, a325, trivial, trivial, trivial, trivial, trivial, trivial, a323, trivial⟩

theorem a328 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0008.g328 ⟨a327, a322, trivial, a317, trivial, trivial, a316, trivial⟩

theorem a329 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0008.g329 ⟨a328, a312, a299, trivial⟩

theorem a330 : GoodAt (mkPar 12 6) tab12 [1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0008.g330 ⟨trivial, trivial, trivial, trivial⟩

theorem a331 : GoodAt (mkPar 12 6) tab12 [3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0008.g331 ⟨a330, trivial, trivial⟩

theorem a332 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0008.g332 ⟨trivial, trivial, trivial⟩

theorem a333 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0008.g333 ⟨trivial, trivial, trivial⟩

theorem a334 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0008.g334 ⟨trivial, a333, trivial⟩

theorem a335 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0008.g335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a336 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0008.g336 ⟨a335, a334, trivial, trivial, a332, trivial⟩

theorem a337 : GoodAt (mkPar 12 6) tab12 [0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0008.g337 ⟨a336, trivial, trivial⟩

theorem a338 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0008.g338 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a339 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0008.g339 ⟨a338, trivial, trivial⟩

theorem a340 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0008.g340 ⟨trivial, trivial, trivial, trivial⟩

theorem a341 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0008.g341 ⟨trivial, trivial, trivial⟩

theorem a342 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0008.g342 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a343 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0008.g343 ⟨a342, a341, trivial, trivial, a340, trivial⟩

theorem a344 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0008.g344 ⟨a343, a339, trivial⟩

theorem a345 : GoodAt (mkPar 12 6) tab12 [1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0008.g345 ⟨trivial, a344, trivial⟩

theorem a346 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0008.g346 ⟨trivial, trivial, trivial⟩

theorem a347 : GoodAt (mkPar 12 6) tab12 [1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0008.g347 ⟨trivial, a346, trivial⟩

theorem a348 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0008.g348 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a349 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0008.g349 ⟨a348, a347, trivial, trivial⟩

theorem a350 : GoodAt (mkPar 12 6) tab12 [3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0008.g350 ⟨trivial, trivial, trivial, trivial⟩

theorem a351 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0008.g351 ⟨trivial, trivial, trivial⟩

theorem a352 : GoodAt (mkPar 12 6) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0008.g352 ⟨trivial, a351, trivial⟩

theorem a353 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0008.g353 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a354 : GoodAt (mkPar 12 6) tab12 [0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0008.g354 ⟨a353, a352, trivial, trivial⟩

theorem a355 : GoodAt (mkPar 12 6) tab12 [4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0008.g355 ⟨trivial, a354, trivial⟩

theorem a356 : GoodAt (mkPar 12 6) tab12 [0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0008.g356 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a357 : GoodAt (mkPar 12 6) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0008.g357 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a358 : GoodAt (mkPar 12 6) tab12 [6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0008.g358 ⟨trivial, a357, trivial⟩

theorem a359 : GoodAt (mkPar 12 6) tab12 [7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block0008.g359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a360 : GoodAt (mkPar 12 6) tab12 [5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0009.g360 ⟨a359, a358, trivial, trivial, trivial, trivial, trivial, a356, trivial⟩

theorem a361 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0009.g361 ⟨a360, a355, a350, trivial, trivial, a349, trivial⟩

theorem a362 : GoodAt (mkPar 12 6) tab12 [0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0009.g362 ⟨a361, a345, a337, trivial⟩

theorem a363 : GoodAt (mkPar 12 6) tab12 [2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0009.g363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a364 : GoodAt (mkPar 12 6) tab12 [0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0009.g364 ⟨a363, trivial, trivial, trivial⟩

theorem a365 : GoodAt (mkPar 12 6) tab12 [1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0009.g365 ⟨trivial, a364, trivial⟩

theorem a366 : GoodAt (mkPar 12 6) tab12 [4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0009.g366 ⟨a365, a362, trivial⟩

theorem a367 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0009.g367 ⟨trivial, trivial, trivial⟩

theorem a368 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0009.g368 ⟨trivial, a367, trivial⟩

theorem a369 : GoodAt (mkPar 12 6) tab12 [2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0009.g369 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a370 : GoodAt (mkPar 12 6) tab12 [0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0009.g370 ⟨a369, a368, trivial, trivial⟩

theorem a371 : GoodAt (mkPar 12 6) tab12 [1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0009.g371 ⟨trivial, trivial, trivial, trivial⟩

theorem a372 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0009.g372 ⟨trivial, trivial, trivial⟩

theorem a373 : GoodAt (mkPar 12 6) tab12 [1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0009.g373 ⟨trivial, a372, trivial⟩

theorem a374 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0009.g374 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a375 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0009.g375 ⟨a374, a373, trivial, trivial⟩

theorem a376 : GoodAt (mkPar 12 6) tab12 [2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0009.g376 ⟨trivial, a375, trivial⟩

theorem a377 : GoodAt (mkPar 12 6) tab12 [0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0009.g377 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a378 : GoodAt (mkPar 12 6) tab12 [0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0009.g378 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a379 : GoodAt (mkPar 12 6) tab12 [6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0009.g379 ⟨trivial, a378, trivial⟩

theorem a380 : GoodAt (mkPar 12 6) tab12 [7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block0009.g380 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a381 : GoodAt (mkPar 12 6) tab12 [3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0009.g381 ⟨a380, a379, trivial, trivial, trivial, trivial, trivial, a377, trivial⟩

theorem a382 : GoodAt (mkPar 12 6) tab12 [0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0009.g382 ⟨a381, a376, a371, a370, trivial⟩

theorem a383 : GoodAt (mkPar 12 6) tab12 [1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0009.g383 ⟨trivial, trivial, trivial⟩

theorem a384 : GoodAt (mkPar 12 6) tab12 [4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0009.g384 ⟨trivial, a383, trivial, trivial⟩

theorem a385 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0009.g385 ⟨trivial, trivial, trivial⟩

theorem a386 : GoodAt (mkPar 12 6) tab12 [2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0009.g386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a387 : GoodAt (mkPar 12 6) tab12 [0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0009.g387 ⟨a386, a385, trivial, trivial⟩

theorem a388 : GoodAt (mkPar 12 6) tab12 [1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0009.g388 ⟨trivial, trivial, trivial, trivial⟩

theorem a389 : GoodAt (mkPar 12 6) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0009.g389 ⟨trivial, trivial, trivial⟩

theorem a390 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0009.g390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a391 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0009.g391 ⟨a390, a389, trivial, trivial⟩

theorem a392 : GoodAt (mkPar 12 6) tab12 [2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0009.g392 ⟨trivial, a391, trivial⟩

theorem a393 : GoodAt (mkPar 12 6) tab12 [0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0009.g393 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a394 : GoodAt (mkPar 12 6) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0009.g394 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a395 : GoodAt (mkPar 12 6) tab12 [5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0009.g395 ⟨trivial, a394, trivial⟩

theorem a396 : GoodAt (mkPar 12 6) tab12 [6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0009.g396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a397 : GoodAt (mkPar 12 6) tab12 [3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0009.g397 ⟨a396, a395, trivial, trivial, trivial, trivial, a393, trivial⟩

theorem a398 : GoodAt (mkPar 12 6) tab12 [0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0009.g398 ⟨a397, a392, a388, a387, trivial⟩

theorem a399 : GoodAt (mkPar 12 6) tab12 [0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0009.g399 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a400 : GoodAt (mkPar 12 6) tab12 [1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0010.g400 ⟨trivial, a399, trivial⟩

theorem a401 : GoodAt (mkPar 12 6) tab12 [6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0010.g401 ⟨a400, a398, trivial⟩

theorem a402 : GoodAt (mkPar 12 6) tab12 [3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0010.g402 ⟨trivial, trivial, trivial⟩

theorem a403 : GoodAt (mkPar 12 6) tab12 [4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0010.g403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a404 : GoodAt (mkPar 12 6) tab12 [0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0010.g404 ⟨a403, a402, trivial, trivial, trivial, trivial⟩

theorem a405 : GoodAt (mkPar 12 6) tab12 [3, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0010.g405 ⟨trivial, trivial, trivial⟩

theorem a406 : GoodAt (mkPar 12 6) tab12 [0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0010.g406 ⟨trivial, a405, trivial, trivial, trivial, trivial⟩

theorem a407 : GoodAt (mkPar 12 6) tab12 [8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0010.g407 ⟨trivial, a406, trivial⟩

theorem a408 : GoodAt (mkPar 12 6) tab12 [0, 9, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0010.g408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a409 : GoodAt (mkPar 12 6) tab12 [9, 9, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0010.g409 ⟨trivial, trivial, trivial⟩

theorem a410 : GoodAt (mkPar 12 6) tab12 [9, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 11 1534 Block0010.g410 ⟨trivial, a409, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a408, trivial⟩

theorem a411 : GoodAt (mkPar 12 6) tab12 [7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 254 Block0010.g411 ⟨a410, a407, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a404, trivial⟩

theorem a412 : GoodAt (mkPar 12 6) tab12 [5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block0010.g412 ⟨a411, a401, trivial, a384, trivial, trivial, trivial, a382, trivial⟩

theorem a413 : GoodAt (mkPar 12 6) tab12 [2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0010.g413 ⟨a412, a366, a331, trivial, trivial, a329, trivial⟩

theorem a414 : GoodAt (mkPar 12 6) tab12 [0, 1] :=
  good_split _ _ 300 _ 3 0 Block0010.g414 ⟨a413, a293, a221, trivial⟩

theorem a415 : GoodAt (mkPar 12 6) tab12 [0, 1, 1, 1] :=
  good_split _ _ 300 _ 2 3 Block0010.g415 ⟨trivial, trivial, trivial⟩

theorem a416 : GoodAt (mkPar 12 6) tab12 [1, 1, 1] :=
  good_split _ _ 300 _ 4 14 Block0010.g416 ⟨trivial, trivial, trivial, a415, trivial⟩

theorem a417 : GoodAt (mkPar 12 6) tab12 [1, 1] :=
  good_split _ _ 300 _ 2 1 Block0010.g417 ⟨a416, trivial, trivial⟩

theorem a418 : GoodAt (mkPar 12 6) tab12 [0, 2, 1, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0010.g418 ⟨trivial, trivial, trivial, trivial⟩

theorem a419 : GoodAt (mkPar 12 6) tab12 [2, 1, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0010.g419 ⟨trivial, trivial, trivial, a418, trivial⟩

theorem a420 : GoodAt (mkPar 12 6) tab12 [1, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0010.g420 ⟨a419, trivial, trivial, trivial⟩

theorem a421 : GoodAt (mkPar 12 6) tab12 [2, 1] :=
  good_split _ _ 300 _ 2 1 Block0010.g421 ⟨a420, trivial, trivial⟩

theorem a422 : GoodAt (mkPar 12 6) tab12 [2, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0010.g422 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a423 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0010.g423 ⟨a422, trivial, trivial, trivial⟩

theorem a424 : GoodAt (mkPar 12 6) tab12 [0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0010.g424 ⟨a423, trivial, trivial⟩

theorem a425 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0010.g425 ⟨trivial, trivial, trivial⟩

theorem a426 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0010.g426 ⟨trivial, trivial, trivial, trivial⟩

theorem a427 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0010.g427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a428 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0010.g428 ⟨a427, trivial, trivial, trivial, a426, trivial⟩

theorem a429 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0010.g429 ⟨a428, a425, trivial⟩

theorem a430 : GoodAt (mkPar 12 6) tab12 [2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0010.g430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a431 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0010.g431 ⟨a430, trivial, trivial, trivial⟩

theorem a432 : GoodAt (mkPar 12 6) tab12 [1, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0010.g432 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a433 : GoodAt (mkPar 12 6) tab12 [0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0010.g433 ⟨a432, trivial, trivial⟩

theorem a434 : GoodAt (mkPar 12 6) tab12 [4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0010.g434 ⟨trivial, a433, trivial⟩

theorem a435 : GoodAt (mkPar 12 6) tab12 [0, 5, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0010.g435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a436 : GoodAt (mkPar 12 6) tab12 [5, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0010.g436 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a435, trivial⟩

theorem a437 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0010.g437 ⟨a436, a434, trivial, trivial, trivial, a431, trivial⟩

theorem a438 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0010.g438 ⟨a437, trivial, trivial, a429, trivial⟩

theorem a439 : GoodAt (mkPar 12 6) tab12 [0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0010.g439 ⟨a438, a424, trivial⟩

theorem a440 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0011.g440 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a441 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0011.g441 ⟨a440, trivial, trivial⟩

theorem a442 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0011.g442 ⟨trivial, trivial, trivial, trivial⟩

theorem a443 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0011.g443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a444 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0011.g444 ⟨a443, trivial, trivial, trivial, a442, trivial⟩

theorem a445 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0011.g445 ⟨a444, trivial, trivial⟩

theorem a446 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0011.g446 ⟨trivial, a445, trivial⟩

theorem a447 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0011.g447 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a448 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0011.g448 ⟨a447, trivial, trivial, trivial⟩

theorem a449 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0011.g449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a450 : GoodAt (mkPar 12 6) tab12 [0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0011.g450 ⟨a449, trivial, trivial, trivial⟩

theorem a451 : GoodAt (mkPar 12 6) tab12 [4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0011.g451 ⟨trivial, a450, trivial⟩

theorem a452 : GoodAt (mkPar 12 6) tab12 [0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0011.g452 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a453 : GoodAt (mkPar 12 6) tab12 [0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0011.g453 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a454 : GoodAt (mkPar 12 6) tab12 [6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0011.g454 ⟨trivial, a453, trivial⟩

theorem a455 : GoodAt (mkPar 12 6) tab12 [5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block0011.g455 ⟨trivial, a454, trivial, trivial, trivial, trivial, trivial, a452, trivial⟩

theorem a456 : GoodAt (mkPar 12 6) tab12 [2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0011.g456 ⟨a455, a451, trivial, trivial, trivial, a448, trivial⟩

theorem a457 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0011.g457 ⟨a456, a446, a441, trivial⟩

theorem a458 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0011.g458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a459 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0011.g459 ⟨a458, trivial, trivial, trivial, trivial⟩

theorem a460 : GoodAt (mkPar 12 6) tab12 [0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0011.g460 ⟨a459, trivial, trivial⟩

theorem a461 : GoodAt (mkPar 12 6) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0011.g461 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a462 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0011.g462 ⟨a461, trivial, trivial, trivial⟩

theorem a463 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0011.g463 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a464 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0011.g464 ⟨a463, trivial, trivial⟩

theorem a465 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0011.g465 ⟨trivial, a464, trivial⟩

theorem a466 : GoodAt (mkPar 12 6) tab12 [0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0011.g466 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a467 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0011.g467 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a466, trivial⟩

theorem a468 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0011.g468 ⟨a467, a465, trivial, trivial, a462, trivial⟩

theorem a469 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0011.g469 ⟨a468, a460, trivial⟩

theorem a470 : GoodAt (mkPar 12 6) tab12 [1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0011.g470 ⟨trivial, trivial, trivial⟩

theorem a471 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0011.g471 ⟨a470, a469, trivial⟩

theorem a472 : GoodAt (mkPar 12 6) tab12 [0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0011.g472 ⟨trivial, trivial, trivial, trivial⟩

theorem a473 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0011.g473 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a474 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0011.g474 ⟨a473, trivial, trivial, trivial⟩

theorem a475 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0011.g475 ⟨trivial, a474, trivial⟩

theorem a476 : GoodAt (mkPar 12 6) tab12 [0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0011.g476 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a477 : GoodAt (mkPar 12 6) tab12 [5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0011.g477 ⟨trivial, a476, trivial⟩

theorem a478 : GoodAt (mkPar 12 6) tab12 [3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block0011.g478 ⟨trivial, a477, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a479 : GoodAt (mkPar 12 6) tab12 [0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block0011.g479 ⟨a478, a475, trivial, a472, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6
