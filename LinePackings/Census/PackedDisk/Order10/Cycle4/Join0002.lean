module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0008
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0009
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0010
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0011
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0000
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0001

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a320 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0008.g320 ⟨trivial, trivial, trivial, trivial⟩

theorem a321 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0008.g321 ⟨trivial, trivial, trivial, a320, trivial⟩

theorem a322 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g322 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a323 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g323 ⟨trivial, a322, trivial⟩

theorem a324 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0008.g324 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a325 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0008.g325 ⟨a324, a323, trivial, trivial, trivial, trivial, trivial, a321, trivial⟩

theorem a326 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0008.g326 ⟨a325, a319, a312, a310, trivial, trivial⟩

theorem a327 : GoodAt (mkPar 10 4) tab10 [3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g327 ⟨trivial, a326, trivial⟩

theorem a328 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0008.g328 ⟨trivial, trivial, trivial, trivial⟩

theorem a329 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0008.g329 ⟨trivial, trivial, a328, trivial⟩

theorem a330 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g330 ⟨trivial, a329, trivial⟩

theorem a331 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0008.g331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a332 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0008.g332 ⟨a331, a330, trivial, trivial, trivial, trivial⟩

theorem a333 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 4, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g333 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a334 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 4, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g334 ⟨trivial, a333, trivial⟩

theorem a335 : GoodAt (mkPar 10 4) tab10 [5, 0, 3, 4, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0008.g335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a336 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0008.g336 ⟨a335, a334, trivial, trivial, trivial, trivial, trivial⟩

theorem a337 : GoodAt (mkPar 10 4) tab10 [3, 4, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g337 ⟨trivial, a336, trivial⟩

theorem a338 : GoodAt (mkPar 10 4) tab10 [4, 4, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g338 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a339 : GoodAt (mkPar 10 4) tab10 [4, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0008.g339 ⟨a338, a337, trivial, trivial, a332, trivial⟩

theorem a340 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 2 Block0008.g340 ⟨a339, a327, a309, trivial, a308, trivial⟩

theorem a341 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 2 Block0008.g341 ⟨a340, a288, a218, trivial, a210, trivial⟩

theorem a342 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0008.g342 ⟨a341, a149, trivial, trivial⟩

theorem a343 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0008.g343 ⟨trivial, trivial, trivial⟩

theorem a344 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0008.g344 ⟨trivial, trivial, trivial⟩

theorem a345 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0008.g345 ⟨trivial, trivial, a344, trivial⟩

theorem a346 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0008.g346 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a347 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 30 Block0008.g347 ⟨a346, trivial, trivial, trivial, trivial, a345, trivial⟩

theorem a348 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0008.g348 ⟨a347, trivial, trivial, trivial⟩

theorem a349 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g349 ⟨trivial, a348, trivial⟩

theorem a350 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g350 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a351 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0008.g351 ⟨a350, a349, a343, trivial⟩

theorem a352 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g352 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a353 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0008.g353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a354 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g354 ⟨trivial, a353, trivial⟩

theorem a355 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g355 ⟨trivial, a354, trivial⟩

theorem a356 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g356 ⟨trivial, a355, trivial⟩

theorem a357 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0008.g357 ⟨trivial, trivial, trivial, trivial, a356, trivial⟩

theorem a358 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0008.g358 ⟨a357, a352, trivial⟩

theorem a359 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0008.g359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a360 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0009.g360 ⟨a359, trivial, trivial, trivial, trivial, trivial⟩

theorem a361 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g361 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a362 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g362 ⟨trivial, a361, trivial⟩

theorem a363 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0009.g363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a364 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0009.g364 ⟨a363, a362, trivial, a360, trivial⟩

theorem a365 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g365 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a366 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0009.g366 ⟨trivial, trivial, trivial, trivial, a365, trivial⟩

theorem a367 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0009.g367 ⟨a366, a364, trivial⟩

theorem a368 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0009.g368 ⟨trivial, trivial, trivial, trivial⟩

theorem a369 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0009.g369 ⟨trivial, trivial, trivial, trivial, trivial, a368, trivial⟩

theorem a370 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0009.g370 ⟨a369, trivial, a367, trivial⟩

theorem a371 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0009.g371 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a372 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g372 ⟨trivial, a371, trivial⟩

theorem a373 : GoodAt (mkPar 10 4) tab10 [2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0009.g373 ⟨trivial, trivial, trivial⟩

theorem a374 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0009.g374 ⟨trivial, a373, trivial, trivial, trivial⟩

theorem a375 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0009.g375 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a376 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0009.g376 ⟨trivial, trivial, trivial, a375, trivial⟩

theorem a377 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g377 ⟨trivial, a376, trivial⟩

theorem a378 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g378 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a379 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0009.g379 ⟨a378, a377, trivial⟩

theorem a380 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g380 ⟨trivial, a379, trivial⟩

theorem a381 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g381 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a382 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0009.g382 ⟨trivial, trivial, a381, trivial⟩

theorem a383 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0009.g383 ⟨trivial, trivial, trivial, a382, trivial⟩

theorem a384 : GoodAt (mkPar 10 4) tab10 [4, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0009.g384 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a385 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g385 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a386 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0009.g386 ⟨trivial, trivial, a385, trivial⟩

theorem a387 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0009.g387 ⟨trivial, trivial, a386, trivial⟩

theorem a388 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g388 ⟨trivial, a387, trivial⟩

theorem a389 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0009.g389 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a390 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0009.g390 ⟨a389, a388, trivial, a384, trivial, trivial, trivial, a383, trivial⟩

theorem a391 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0009.g391 ⟨a390, a380, a374, a372, trivial, trivial, a370, trivial⟩

theorem a392 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0009.g392 ⟨a391, a358, trivial, trivial⟩

theorem a393 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0009.g393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a394 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0009.g394 ⟨a393, trivial, trivial, trivial⟩

theorem a395 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g395 ⟨trivial, a394, trivial⟩

theorem a396 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0009.g396 ⟨a395, a392, trivial⟩

theorem a397 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g397 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a398 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0009.g398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a399 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0009.g399 ⟨a398, a397, trivial⟩

theorem a400 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0010.g400 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a401 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0010.g401 ⟨trivial, trivial, trivial, a400, trivial⟩

theorem a402 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0010.g402 ⟨a401, trivial⟩

theorem a403 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0010.g403 ⟨trivial, trivial, a402, trivial⟩

theorem a404 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0010.g404 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a405 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0010.g405 ⟨a404, trivial⟩

theorem a406 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0010.g406 ⟨trivial, trivial, a405, trivial⟩

theorem a407 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g407 ⟨trivial, a406, trivial⟩

theorem a408 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0010.g408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a409 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0010.g409 ⟨a408, a407, trivial, trivial, trivial, trivial, a403, trivial⟩

theorem a410 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0010.g410 ⟨a409, trivial, a399, trivial, trivial⟩

theorem a411 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0010.g411 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a412 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g412 ⟨trivial, a411, trivial⟩

theorem a413 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0010.g413 ⟨trivial, a412, trivial, trivial⟩

theorem a414 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g414 ⟨trivial, a413, trivial⟩

theorem a415 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0010.g415 ⟨trivial, trivial, trivial⟩

theorem a416 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0010.g416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a417 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0010.g417 ⟨a416, a415, trivial, trivial, trivial⟩

theorem a418 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g418 ⟨trivial, a417, trivial⟩

theorem a419 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0010.g419 ⟨trivial, a418, trivial, trivial⟩

theorem a420 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0010.g420 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a421 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0010.g421 ⟨trivial, trivial, a420, trivial⟩

theorem a422 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0010.g422 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a423 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0010.g423 ⟨trivial, trivial, trivial, a422, trivial⟩

theorem a424 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g424 ⟨trivial, a423, trivial⟩

theorem a425 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0010.g425 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a426 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0010.g426 ⟨a425, a424, trivial⟩

theorem a427 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g427 ⟨trivial, a426, trivial⟩

theorem a428 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0010.g428 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a429 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g429 ⟨trivial, a428, trivial⟩

theorem a430 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0010.g430 ⟨trivial, trivial, a429, trivial⟩

theorem a431 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0010.g431 ⟨trivial, trivial, trivial, trivial⟩

theorem a432 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0010.g432 ⟨trivial, trivial, a431, trivial⟩

theorem a433 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g433 ⟨trivial, a432, trivial⟩

theorem a434 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0010.g434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a435 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0010.g435 ⟨a434, a433, trivial, trivial, trivial, trivial, trivial, a430, trivial⟩

theorem a436 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0010.g436 ⟨a435, a427, a421, trivial, trivial⟩

theorem a437 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g437 ⟨trivial, a436, trivial⟩

theorem a438 : GoodAt (mkPar 10 4) tab10 [1, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0010.g438 ⟨trivial, trivial, trivial, trivial⟩

theorem a439 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0010.g439 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a440 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0011.g440 ⟨a439, trivial⟩

theorem a441 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0011.g441 ⟨trivial, trivial, a440, trivial⟩

theorem a442 : GoodAt (mkPar 10 4) tab10 [3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g442 ⟨trivial, a441, trivial⟩

theorem a443 : GoodAt (mkPar 10 4) tab10 [4, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0011.g443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a444 : GoodAt (mkPar 10 4) tab10 [0, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0011.g444 ⟨a443, a442, trivial, a438, trivial, trivial⟩

theorem a445 : GoodAt (mkPar 10 4) tab10 [4, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0011.g445 ⟨trivial, trivial, trivial, trivial⟩

theorem a446 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 6, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0011.g446 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a447 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g447 ⟨trivial, a446, trivial⟩

theorem a448 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0011.g448 ⟨trivial, trivial, a447, trivial⟩

theorem a449 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g449 ⟨trivial, a448, trivial⟩

theorem a450 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0011.g450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a451 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0011.g451 ⟨a450, a449, trivial, trivial, trivial, trivial⟩

theorem a452 : GoodAt (mkPar 10 4) tab10 [6, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g452 ⟨trivial, a451, trivial⟩

theorem a453 : GoodAt (mkPar 10 4) tab10 [7, 7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0011.g453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a454 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0011.g454 ⟨a453, a452, trivial, a445, trivial, trivial, trivial, a444, trivial⟩

theorem a455 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 38 Block0011.g455 ⟨a454, a437, trivial, a419, a414, trivial, trivial, a410, trivial⟩

theorem a456 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0011.g456 ⟨a455, a396, a351, trivial, trivial⟩

theorem a457 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0011.g457 ⟨trivial, trivial, trivial⟩

theorem a458 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0011.g458 ⟨trivial, trivial, trivial, trivial⟩

theorem a459 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0011.g459 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a460 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0011.g460 ⟨a459, a458, trivial⟩

theorem a461 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0011.g461 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a462 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0011.g462 ⟨trivial, trivial, trivial, a461, trivial⟩

theorem a463 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0011.g463 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a464 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0011.g464 ⟨a463, a462, trivial⟩

theorem a465 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0011.g465 ⟨trivial, trivial, trivial, trivial⟩

theorem a466 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0011.g466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a465, trivial⟩

theorem a467 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0011.g467 ⟨a466, trivial, a464, trivial⟩

theorem a468 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0011.g468 ⟨trivial, trivial, trivial, trivial⟩

theorem a469 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g469 ⟨trivial, a468, trivial⟩

theorem a470 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0011.g470 ⟨trivial, trivial, trivial⟩

theorem a471 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g471 ⟨trivial, a470, trivial⟩

theorem a472 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0011.g472 ⟨trivial, a471, trivial, trivial⟩

theorem a473 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0011.g473 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a474 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g474 ⟨trivial, a473, trivial⟩

theorem a475 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0011.g475 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a476 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0011.g476 ⟨a475, trivial, a474, trivial⟩

theorem a477 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g477 ⟨trivial, a476, trivial⟩

theorem a478 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0011.g478 ⟨trivial, trivial, trivial, trivial⟩

theorem a479 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0011.g479 ⟨trivial, trivial, trivial, a478, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
