module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0008
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0009
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0010
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0011
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0001

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a320 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 6, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g320 ⟨trivial, a319, trivial⟩

theorem a321 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0008.g321 ⟨trivial, a320, trivial, trivial, trivial, trivial⟩

theorem a322 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g322 ⟨trivial, a321, trivial⟩

theorem a323 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0008.g323 ⟨trivial, trivial, a322, trivial⟩

theorem a324 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 7, 6, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0008.g324 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a325 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0008.g325 ⟨trivial, trivial, a324, trivial⟩

theorem a326 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0008.g326 ⟨trivial, trivial, trivial, a325, trivial⟩

theorem a327 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g327 ⟨trivial, a326, trivial⟩

theorem a328 : GoodAt (mkPar 11 4) tab11 [8, 6, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0008.g328 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a329 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 126 Block0008.g329 ⟨a328, a327, trivial, trivial, trivial, trivial, trivial, trivial, a323, trivial⟩

theorem a330 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0008.g330 ⟨a329, a318, trivial, trivial, trivial, trivial, a305, trivial⟩

theorem a331 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0008.g331 ⟨a330, a292, trivial, trivial⟩

theorem a332 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g332 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a333 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0008.g333 ⟨a332, trivial⟩

theorem a334 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0008.g334 ⟨a333, trivial⟩

theorem a335 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0008.g335 ⟨trivial, trivial, trivial⟩

theorem a336 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 2, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0008.g336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a337 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0008.g337 ⟨a336, a335, trivial, trivial, trivial⟩

theorem a338 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0008.g338 ⟨a337, trivial⟩

theorem a339 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g339 ⟨trivial, a338, trivial⟩

theorem a340 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0008.g340 ⟨a339, a334, trivial⟩

theorem a341 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0008.g341 ⟨trivial, trivial, trivial⟩

theorem a342 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0008.g342 ⟨trivial, trivial, trivial, trivial⟩

theorem a343 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0008.g343 ⟨a342, a341, trivial⟩

theorem a344 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0008.g344 ⟨trivial, trivial, a343, trivial⟩

theorem a345 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0008.g345 ⟨trivial, trivial, trivial, trivial⟩

theorem a346 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g346 ⟨trivial, a345, trivial⟩

theorem a347 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0008.g347 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a348 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0008.g348 ⟨trivial, trivial, trivial, a347, trivial⟩

theorem a349 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0008.g349 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a350 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0008.g350 ⟨a349, trivial, trivial, trivial, a348, trivial⟩

theorem a351 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0008.g351 ⟨a350, a346, trivial, trivial, trivial⟩

theorem a352 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0008.g352 ⟨trivial, trivial, trivial, trivial⟩

theorem a353 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g353 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a354 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g354 ⟨trivial, a353, trivial⟩

theorem a355 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0008.g355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a356 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0008.g356 ⟨trivial, trivial, trivial, trivial, trivial, a355, trivial⟩

theorem a357 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0008.g357 ⟨a356, a354, a352, trivial, trivial⟩

theorem a358 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0008.g358 ⟨a357, a351, trivial⟩

theorem a359 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0008.g359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a360 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0009.g360 ⟨a359, trivial, trivial, trivial, trivial⟩

theorem a361 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g361 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a362 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g362 ⟨trivial, a361, trivial⟩

theorem a363 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 47 Block0009.g363 ⟨trivial, a362, trivial, trivial, trivial, trivial, trivial⟩

theorem a364 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0009.g364 ⟨a363, a360, trivial⟩

theorem a365 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0009.g365 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a366 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0009.g366 ⟨a365, trivial, trivial, trivial⟩

theorem a367 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g367 ⟨trivial, a366, trivial⟩

theorem a368 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0009.g368 ⟨trivial, trivial, trivial, trivial⟩

theorem a369 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0009.g369 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a370 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g370 ⟨trivial, a369, trivial⟩

theorem a371 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0009.g371 ⟨trivial, a370, trivial, trivial, trivial, trivial, a368, trivial⟩

theorem a372 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0009.g372 ⟨a371, a367, trivial, trivial, a364, trivial⟩

theorem a373 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0009.g373 ⟨a372, a358, trivial⟩

theorem a374 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0009.g374 ⟨trivial, trivial, trivial⟩

theorem a375 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g375 ⟨trivial, a374, trivial⟩

theorem a376 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0009.g376 ⟨a375, a373, trivial⟩

theorem a377 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g377 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a378 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0009.g378 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a379 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g379 ⟨trivial, a378, trivial⟩

theorem a380 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g380 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a381 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0009.g381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a380, trivial⟩

theorem a382 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0009.g382 ⟨a381, a379, trivial, a377, trivial, trivial⟩

theorem a383 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g383 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a384 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0009.g384 ⟨a383, a382, trivial⟩

theorem a385 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0009.g385 ⟨trivial, trivial, trivial⟩

theorem a386 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0009.g386 ⟨trivial, trivial, trivial, trivial⟩

theorem a387 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g387 ⟨trivial, a386, trivial⟩

theorem a388 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0009.g388 ⟨trivial, a387, trivial, trivial, trivial, a385, trivial⟩

theorem a389 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0009.g389 ⟨a388, a384, trivial⟩

theorem a390 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0009.g390 ⟨trivial, trivial, trivial, trivial⟩

theorem a391 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0009.g391 ⟨trivial, trivial, a390, trivial⟩

theorem a392 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0009.g392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a393 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0009.g393 ⟨a392, trivial, trivial, trivial, trivial, trivial⟩

theorem a394 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g394 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a395 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0009.g395 ⟨a394, a393, trivial⟩

theorem a396 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0009.g396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a397 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0009.g397 ⟨a396, trivial, trivial⟩

theorem a398 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g398 ⟨trivial, a397, trivial⟩

theorem a399 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0009.g399 ⟨trivial, trivial, trivial⟩

theorem a400 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0010.g400 ⟨trivial, trivial, trivial, trivial, trivial, a399, trivial⟩

theorem a401 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0010.g401 ⟨a400, a398, a395, trivial⟩

theorem a402 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g402 ⟨trivial, a401, trivial⟩

theorem a403 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0010.g403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a404 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g404 ⟨trivial, a403, trivial⟩

theorem a405 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0010.g405 ⟨trivial, trivial, a404, trivial⟩

theorem a406 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0010.g406 ⟨trivial, trivial, trivial, trivial⟩

theorem a407 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 6, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0010.g407 ⟨trivial, trivial, trivial⟩

theorem a408 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0010.g408 ⟨trivial, a407, trivial, a406, trivial⟩

theorem a409 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g409 ⟨trivial, a408, trivial⟩

theorem a410 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0010.g410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a411 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0010.g411 ⟨a410, a409, trivial, trivial, trivial, trivial, trivial, a405, trivial⟩

theorem a412 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0010.g412 ⟨a411, a402, a391, trivial, trivial, trivial, a389, trivial⟩

theorem a413 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0010.g413 ⟨a412, a376, a344, trivial, trivial⟩

theorem a414 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0010.g414 ⟨trivial, trivial, trivial⟩

theorem a415 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g415 ⟨trivial, a414, trivial⟩

theorem a416 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g416 ⟨trivial, a415, trivial⟩

theorem a417 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0010.g417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a418 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0010.g418 ⟨a417, a416, trivial, trivial, trivial⟩

theorem a419 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g419 ⟨trivial, a418, trivial⟩

theorem a420 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0010.g420 ⟨a419, a413, trivial⟩

theorem a421 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0010.g421 ⟨trivial, trivial, trivial, trivial⟩

theorem a422 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0010.g422 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a423 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g423 ⟨trivial, a422, trivial⟩

theorem a424 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0010.g424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a425 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0010.g425 ⟨a424, a423, trivial, trivial, trivial⟩

theorem a426 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0010.g426 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a427 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0010.g427 ⟨a426, trivial, a425, trivial⟩

theorem a428 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0010.g428 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a429 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0010.g429 ⟨a428, a427, trivial⟩

theorem a430 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g430 ⟨trivial, a429, trivial⟩

theorem a431 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0010.g431 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a432 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0010.g432 ⟨trivial, trivial, a431, trivial⟩

theorem a433 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g433 ⟨trivial, a432, trivial⟩

theorem a434 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 3, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0010.g434 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a435 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0010.g435 ⟨trivial, trivial, a434, trivial⟩

theorem a436 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0010.g436 ⟨trivial, trivial, a435, trivial⟩

theorem a437 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g437 ⟨trivial, a436, trivial⟩

theorem a438 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0010.g438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a439 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0010.g439 ⟨a438, a437, trivial, trivial, trivial, trivial, trivial, a433, trivial⟩

theorem a440 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0011.g440 ⟨a439, a430, a421, trivial, trivial⟩

theorem a441 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0011.g441 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a442 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0011.g442 ⟨trivial, trivial, trivial⟩

theorem a443 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0011.g443 ⟨trivial, trivial, a442, trivial⟩

theorem a444 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0011.g444 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a445 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0011.g445 ⟨a444, trivial, trivial, trivial, trivial, trivial⟩

theorem a446 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0011.g446 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a447 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0011.g447 ⟨a446, trivial, a445, trivial⟩

theorem a448 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0011.g448 ⟨trivial, trivial, trivial, trivial⟩

theorem a449 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0011.g449 ⟨trivial, trivial, trivial, trivial⟩

theorem a450 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0011.g450 ⟨trivial, trivial, trivial, trivial, trivial, a449, trivial⟩

theorem a451 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0011.g451 ⟨a450, a448, a447, trivial⟩

theorem a452 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g452 ⟨trivial, a451, trivial⟩

theorem a453 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0011.g453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a454 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0011.g454 ⟨trivial, trivial, a453, trivial⟩

theorem a455 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0011.g455 ⟨trivial, trivial, a454, trivial⟩

theorem a456 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0011.g456 ⟨trivial, trivial, trivial, trivial⟩

theorem a457 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0011.g457 ⟨trivial, trivial, trivial, a456, trivial⟩

theorem a458 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g458 ⟨trivial, a457, trivial⟩

theorem a459 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0011.g459 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a460 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0011.g460 ⟨a459, a458, trivial, trivial, trivial, trivial, trivial, a455, trivial⟩

theorem a461 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0011.g461 ⟨a460, a452, a443, a441, trivial, trivial⟩

theorem a462 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0011.g462 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a463 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0011.g463 ⟨a462, trivial⟩

theorem a464 : GoodAt (mkPar 11 4) tab11 [3, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0011.g464 ⟨a463, a461, trivial⟩

theorem a465 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0011.g465 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a466 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0011.g466 ⟨trivial, trivial, trivial, a465, trivial⟩

theorem a467 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0011.g467 ⟨trivial, trivial, a466, trivial⟩

theorem a468 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g468 ⟨trivial, a467, trivial⟩

theorem a469 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0011.g469 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a470 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0011.g470 ⟨a469, a468, trivial, trivial, trivial, trivial⟩

theorem a471 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 3, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0011.g471 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a472 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 3, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0011.g472 ⟨trivial, trivial, trivial, a471, trivial⟩

theorem a473 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g473 ⟨trivial, a472, trivial⟩

theorem a474 : GoodAt (mkPar 11 4) tab11 [5, 0, 3, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0011.g474 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a475 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0011.g475 ⟨a474, a473, trivial, trivial, trivial, trivial, trivial⟩

theorem a476 : GoodAt (mkPar 11 4) tab11 [3, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0011.g476 ⟨a475, trivial⟩

theorem a477 : GoodAt (mkPar 11 4) tab11 [4, 4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0011.g477 ⟨trivial, a476, trivial, trivial, a470, trivial⟩

theorem a478 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0011.g478 ⟨a477, a464, trivial, trivial, a440, trivial⟩

theorem a479 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 2 Block0011.g479 ⟨a478, a420, a340, trivial, a331, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
