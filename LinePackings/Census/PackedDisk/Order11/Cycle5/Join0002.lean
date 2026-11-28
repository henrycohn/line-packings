module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0008
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0009
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0010
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0011
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0000
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0001

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a320 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g320 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a321 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0008.g321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a320, trivial⟩

theorem a322 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0008.g322 ⟨a321, a319, trivial, trivial⟩

theorem a323 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g323 ⟨trivial, a322, trivial⟩

theorem a324 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g324 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a325 : GoodAt (mkPar 11 5) tab11 [0, 6, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g325 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a326 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g326 ⟨trivial, a325, trivial⟩

theorem a327 : GoodAt (mkPar 11 5) tab11 [3, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0008.g327 ⟨trivial, a326, trivial, trivial, trivial, trivial, trivial, a324, trivial⟩

theorem a328 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0008.g328 ⟨a327, a323, a317, trivial, trivial⟩

theorem a329 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0008.g329 ⟨trivial, trivial, trivial, trivial⟩

theorem a330 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g330 ⟨trivial, a329, trivial⟩

theorem a331 : GoodAt (mkPar 11 5) tab11 [3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0008.g331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a332 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0008.g332 ⟨a331, trivial, a330, trivial, trivial⟩

theorem a333 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g333 ⟨trivial, a332, trivial⟩

theorem a334 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0008.g334 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a335 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g335 ⟨trivial, a334, trivial⟩

theorem a336 : GoodAt (mkPar 11 5) tab11 [3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 95 Block0008.g336 ⟨trivial, a335, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a337 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0008.g337 ⟨a336, a333, trivial, trivial, trivial⟩

theorem a338 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g338 ⟨trivial, a337, trivial⟩

theorem a339 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g339 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a340 : GoodAt (mkPar 11 5) tab11 [3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g340 ⟨trivial, a339, trivial⟩

theorem a341 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0008.g341 ⟨trivial, a340, trivial, trivial, trivial, trivial⟩

theorem a342 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0008.g342 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a343 : GoodAt (mkPar 11 5) tab11 [3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g343 ⟨trivial, a342, trivial⟩

theorem a344 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0008.g344 ⟨trivial, a343, trivial, trivial, trivial, trivial⟩

theorem a345 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g345 ⟨trivial, a344, trivial⟩

theorem a346 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0008.g346 ⟨trivial, a345, trivial, trivial, trivial, trivial, a341, trivial⟩

theorem a347 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0008.g347 ⟨a346, a338, trivial, trivial, a328, trivial⟩

theorem a348 : GoodAt (mkPar 11 5) tab11 [0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0008.g348 ⟨a347, a314, trivial⟩

theorem a349 : GoodAt (mkPar 11 5) tab11 [2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0008.g349 ⟨a348, trivial⟩

theorem a350 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0008.g350 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a351 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0008.g351 ⟨a350, trivial, trivial, trivial⟩

theorem a352 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0008.g352 ⟨trivial, trivial, trivial, trivial⟩

theorem a353 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g353 ⟨trivial, a352, trivial⟩

theorem a354 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g354 ⟨trivial, a353, trivial⟩

theorem a355 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 1, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0008.g355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a356 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0008.g356 ⟨a355, a354, trivial, trivial⟩

theorem a357 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g357 ⟨trivial, a356, trivial⟩

theorem a358 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g358 ⟨trivial, a357, trivial⟩

theorem a359 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0008.g359 ⟨trivial, trivial, trivial⟩

theorem a360 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g360 ⟨trivial, a359, trivial⟩

theorem a361 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 111 Block0009.g361 ⟨trivial, trivial, a360, trivial, trivial, trivial, trivial, trivial⟩

theorem a362 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0009.g362 ⟨a361, a358, trivial, trivial⟩

theorem a363 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g363 ⟨trivial, a362, trivial⟩

theorem a364 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0009.g364 ⟨trivial, trivial, trivial, trivial⟩

theorem a365 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0009.g365 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a366 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g366 ⟨trivial, a365, trivial⟩

theorem a367 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0009.g367 ⟨trivial, a366, trivial, trivial, trivial, a364, trivial⟩

theorem a368 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0009.g368 ⟨a367, a363, a351, trivial⟩

theorem a369 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0009.g369 ⟨trivial, trivial, trivial⟩

theorem a370 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0009.g370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a371 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0009.g371 ⟨a370, a369, trivial, trivial⟩

theorem a372 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0009.g372 ⟨trivial, trivial, trivial, trivial⟩

theorem a373 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g373 ⟨trivial, a372, trivial⟩

theorem a374 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g374 ⟨trivial, a373, trivial⟩

theorem a375 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0009.g375 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a376 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0009.g376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a375, trivial⟩

theorem a377 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0009.g377 ⟨a376, a374, trivial, trivial⟩

theorem a378 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g378 ⟨trivial, a377, trivial⟩

theorem a379 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0009.g379 ⟨trivial, a378, a371, trivial⟩

theorem a380 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0009.g380 ⟨trivial, trivial, trivial, trivial⟩

theorem a381 : GoodAt (mkPar 11 5) tab11 [0, 1, 4, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0009.g381 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a382 : GoodAt (mkPar 11 5) tab11 [1, 4, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g382 ⟨trivial, a381, trivial⟩

theorem a383 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0009.g383 ⟨trivial, a382, trivial, trivial⟩

theorem a384 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0009.g384 ⟨trivial, trivial, trivial, trivial⟩

theorem a385 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g385 ⟨trivial, a384, trivial⟩

theorem a386 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 78 Block0009.g386 ⟨trivial, a385, a383, trivial, trivial, trivial, a380, trivial⟩

theorem a387 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0009.g387 ⟨a386, a379, trivial, trivial⟩

theorem a388 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0009.g388 ⟨trivial, trivial, trivial⟩

theorem a389 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g389 ⟨trivial, a388, trivial⟩

theorem a390 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0009.g390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a391 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0009.g391 ⟨a390, a389, trivial, trivial⟩

theorem a392 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g392 ⟨trivial, a391, trivial⟩

theorem a393 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g393 ⟨trivial, a392, trivial⟩

theorem a394 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0009.g394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a395 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0009.g395 ⟨a394, a393, trivial, trivial⟩

theorem a396 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g396 ⟨trivial, a395, trivial⟩

theorem a397 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0009.g397 ⟨trivial, trivial, trivial, trivial⟩

theorem a398 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g398 ⟨trivial, a397, trivial⟩

theorem a399 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0009.g399 ⟨trivial, a398, trivial, trivial, trivial⟩

theorem a400 : GoodAt (mkPar 11 5) tab11 [3, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0010.g400 ⟨trivial, trivial, trivial, trivial⟩

theorem a401 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0010.g401 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a402 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g402 ⟨trivial, a401, trivial⟩

theorem a403 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 38 Block0010.g403 ⟨trivial, a402, a400, trivial, trivial, a399, trivial⟩

theorem a404 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0010.g404 ⟨a403, a396, a387, trivial⟩

theorem a405 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g405 ⟨trivial, a404, trivial⟩

theorem a406 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0010.g406 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a407 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0010.g407 ⟨trivial, a406, trivial, trivial⟩

theorem a408 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0010.g408 ⟨trivial, trivial, trivial, trivial⟩

theorem a409 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g409 ⟨trivial, a408, trivial⟩

theorem a410 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0010.g410 ⟨trivial, a409, trivial, a407, trivial⟩

theorem a411 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0010.g411 ⟨trivial, trivial, trivial, trivial⟩

theorem a412 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g412 ⟨trivial, a411, trivial⟩

theorem a413 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0010.g413 ⟨trivial, a412, trivial, trivial, trivial⟩

theorem a414 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0010.g414 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a415 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g415 ⟨trivial, a414, trivial⟩

theorem a416 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0010.g416 ⟨trivial, a415, trivial, a413, trivial⟩

theorem a417 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g417 ⟨trivial, a416, trivial⟩

theorem a418 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0010.g418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a419 : GoodAt (mkPar 11 5) tab11 [3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0010.g419 ⟨a418, a417, trivial, trivial, trivial, trivial, a410, trivial⟩

theorem a420 : GoodAt (mkPar 11 5) tab11 [0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0010.g420 ⟨a419, a405, trivial, a368, trivial⟩

theorem a421 : GoodAt (mkPar 11 5) tab11 [3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0010.g421 ⟨a420, trivial⟩

theorem a422 : GoodAt (mkPar 11 5) tab11 [2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0010.g422 ⟨a421, a349, trivial, a244, trivial⟩

theorem a423 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0010.g423 ⟨a422, trivial, a191, trivial⟩

theorem a424 : GoodAt (mkPar 11 5) tab11 [1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0010.g424 ⟨a423, trivial, trivial⟩

theorem a425 : GoodAt (mkPar 11 5) tab11 [0, 0] :=
  good_split _ _ 300 _ 2 0 Block0010.g425 ⟨a424, a107, trivial⟩

theorem a426 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0010.g426 ⟨trivial, trivial, trivial⟩

theorem a427 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g427 ⟨trivial, a426, trivial⟩

theorem a428 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g428 ⟨trivial, a427, trivial⟩

theorem a429 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0010.g429 ⟨trivial, trivial, trivial⟩

theorem a430 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0010.g430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a431 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0010.g431 ⟨a430, trivial, a429, trivial⟩

theorem a432 : GoodAt (mkPar 11 5) tab11 [3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0010.g432 ⟨trivial, trivial, trivial⟩

theorem a433 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0010.g433 ⟨trivial, trivial, trivial⟩

theorem a434 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g434 ⟨trivial, a433, trivial⟩

theorem a435 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0010.g435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a436 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0010.g436 ⟨trivial, trivial, trivial, trivial, trivial, a435, trivial⟩

theorem a437 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0010.g437 ⟨a436, a434, a432, trivial, trivial, a431, trivial⟩

theorem a438 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0010.g438 ⟨a437, a428, trivial, trivial⟩

theorem a439 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g439 ⟨trivial, a438, trivial⟩

theorem a440 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0011.g440 ⟨trivial, trivial, trivial, trivial⟩

theorem a441 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0011.g441 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a442 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0011.g442 ⟨a441, a440, trivial, trivial⟩

theorem a443 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0011.g443 ⟨trivial, trivial, trivial⟩

theorem a444 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g444 ⟨trivial, a443, trivial⟩

theorem a445 : GoodAt (mkPar 11 5) tab11 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0011.g445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a446 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0011.g446 ⟨a445, a444, trivial, trivial, trivial⟩

theorem a447 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g447 ⟨trivial, a446, trivial⟩

theorem a448 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0011.g448 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a449 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0011.g449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a448, trivial⟩

theorem a450 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0011.g450 ⟨a449, a447, trivial, trivial, trivial, a442, trivial⟩

theorem a451 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0011.g451 ⟨a450, a439, trivial, trivial⟩

theorem a452 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0011.g452 ⟨trivial, trivial, trivial, trivial⟩

theorem a453 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0011.g453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a454 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0011.g454 ⟨a453, trivial, trivial, trivial⟩

theorem a455 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g455 ⟨trivial, a454, trivial⟩

theorem a456 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0011.g456 ⟨trivial, trivial, trivial⟩

theorem a457 : GoodAt (mkPar 11 5) tab11 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0011.g457 ⟨trivial, a456, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a458 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0011.g458 ⟨a457, a455, a452, trivial, trivial⟩

theorem a459 : GoodAt (mkPar 11 5) tab11 [3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0011.g459 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a460 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0011.g460 ⟨a459, trivial, trivial, trivial, trivial⟩

theorem a461 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g461 ⟨trivial, a460, trivial⟩

theorem a462 : GoodAt (mkPar 11 5) tab11 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0011.g462 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a463 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0011.g463 ⟨a462, a461, trivial, trivial, trivial⟩

theorem a464 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g464 ⟨trivial, a463, trivial⟩

theorem a465 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0011.g465 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a466 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0011.g466 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a467 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g467 ⟨trivial, a466, trivial⟩

theorem a468 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0011.g468 ⟨trivial, a467, trivial, trivial, trivial, trivial, a465, trivial⟩

theorem a469 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0011.g469 ⟨a468, a464, trivial, trivial, a458, trivial⟩

theorem a470 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0011.g470 ⟨a469, a451, trivial⟩

theorem a471 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0011.g471 ⟨a470, trivial⟩

theorem a472 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0011.g472 ⟨trivial, trivial, trivial, trivial⟩

theorem a473 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g473 ⟨trivial, a472, trivial⟩

theorem a474 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g474 ⟨trivial, a473, trivial⟩

theorem a475 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0011.g475 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a476 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0011.g476 ⟨a475, a474, trivial, trivial⟩

theorem a477 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g477 ⟨trivial, a476, trivial⟩

theorem a478 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0011.g478 ⟨trivial, trivial, trivial⟩

theorem a479 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0011.g479 ⟨trivial, a478, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
