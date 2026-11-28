module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0008
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0009
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0010
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0011
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0001

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a320 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0008.g320 ⟨trivial, a319, a317, trivial⟩

theorem a321 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g321 ⟨trivial, a320, trivial⟩

theorem a322 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0008.g322 ⟨trivial, trivial, trivial, trivial⟩

theorem a323 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0008.g323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a322, trivial⟩

theorem a324 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0008.g324 ⟨a323, a321, trivial, a316, trivial⟩

theorem a325 : GoodAt (mkPar 12 5) tab12 [4, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g325 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a326 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0008.g326 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a327 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0008.g327 ⟨trivial, trivial, trivial, trivial, a326, trivial⟩

theorem a328 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0008.g328 ⟨trivial, trivial, a327, trivial⟩

theorem a329 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0008.g329 ⟨trivial, trivial, trivial, trivial⟩

theorem a330 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g330 ⟨trivial, a329, trivial⟩

theorem a331 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0008.g331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a332 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0008.g332 ⟨a331, a330, trivial, a328, trivial⟩

theorem a333 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g333 ⟨trivial, a332, trivial⟩

theorem a334 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0008.g334 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a335 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0008.g335 ⟨trivial, trivial, a334, trivial⟩

theorem a336 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0008.g336 ⟨trivial, trivial, trivial, a335, trivial⟩

theorem a337 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g337 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a338 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0008.g338 ⟨a337, trivial⟩

theorem a339 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 126 Block0008.g339 ⟨a338, trivial, trivial, trivial, trivial, trivial, trivial, a336, trivial⟩

theorem a340 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 110 Block0008.g340 ⟨a339, a333, trivial, trivial, a325, trivial, trivial, trivial, a324, trivial⟩

theorem a341 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 38 Block0008.g341 ⟨a340, a308, trivial, a284, a277, trivial, trivial, a269, trivial⟩

theorem a342 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0008.g342 ⟨a341, a224, a220, trivial, trivial⟩

theorem a343 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g343 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a344 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g344 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a345 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g345 ⟨trivial, a344, trivial⟩

theorem a346 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0008.g346 ⟨trivial, a345, a343, trivial⟩

theorem a347 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0008.g347 ⟨a346, trivial, trivial⟩

theorem a348 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g348 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a349 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g349 ⟨trivial, a348, trivial⟩

theorem a350 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g350 ⟨trivial, a349, trivial⟩

theorem a351 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g351 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a352 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0008.g352 ⟨trivial, a351, trivial⟩

theorem a353 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0008.g353 ⟨trivial, a352, a350, trivial⟩

theorem a354 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0008.g354 ⟨a353, a347, trivial⟩

theorem a355 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0008.g355 ⟨trivial, trivial, trivial⟩

theorem a356 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0008.g356 ⟨trivial, trivial, a355, trivial⟩

theorem a357 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0008.g357 ⟨trivial, trivial, trivial⟩

theorem a358 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0008.g358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a359 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0008.g359 ⟨a358, a357, a356, trivial⟩

theorem a360 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0009.g360 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a361 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0009.g361 ⟨a360, trivial, trivial, trivial, trivial⟩

theorem a362 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0009.g362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a363 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0009.g363 ⟨a362, trivial, trivial, trivial, trivial, trivial⟩

theorem a364 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g364 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a365 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0009.g365 ⟨a364, trivial, trivial, trivial, a363, trivial⟩

theorem a366 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0009.g366 ⟨a365, a361, trivial⟩

theorem a367 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g367 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a368 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g368 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a369 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g369 ⟨trivial, a368, trivial⟩

theorem a370 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0009.g370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a371 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0009.g371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a370, trivial⟩

theorem a372 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0009.g372 ⟨a371, a369, a367, trivial⟩

theorem a373 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0009.g373 ⟨trivial, trivial, trivial, trivial⟩

theorem a374 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g374 ⟨trivial, a373, trivial⟩

theorem a375 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0009.g375 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a376 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0009.g376 ⟨trivial, trivial, trivial, trivial, trivial, a375, trivial⟩

theorem a377 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0009.g377 ⟨a376, a374, trivial, trivial, a372, trivial⟩

theorem a378 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0009.g378 ⟨a377, a366, trivial⟩

theorem a379 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0009.g379 ⟨trivial, trivial, trivial⟩

theorem a380 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g380 ⟨trivial, a379, trivial⟩

theorem a381 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0009.g381 ⟨a380, a378, trivial⟩

theorem a382 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0009.g382 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a383 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0009.g383 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a384 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0009.g384 ⟨a383, trivial, trivial, trivial, a382, trivial⟩

theorem a385 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0009.g385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a386 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0009.g386 ⟨trivial, trivial, trivial, trivial, trivial, a385, trivial⟩

theorem a387 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0009.g387 ⟨a386, a384, trivial⟩

theorem a388 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0009.g388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a389 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0009.g389 ⟨trivial, trivial, a388, trivial⟩

theorem a390 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0009.g390 ⟨trivial, trivial, trivial, trivial⟩

theorem a391 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0009.g391 ⟨trivial, a390, trivial⟩

theorem a392 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0009.g392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a393 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0009.g393 ⟨a392, a391, trivial, trivial, trivial, trivial, a389, trivial⟩

theorem a394 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0009.g394 ⟨a393, trivial, a387, trivial⟩

theorem a395 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0009.g395 ⟨trivial, trivial, trivial, trivial⟩

theorem a396 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0009.g396 ⟨trivial, trivial, a395, trivial⟩

theorem a397 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0009.g397 ⟨trivial, trivial, trivial, trivial⟩

theorem a398 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0009.g398 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a399 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0009.g399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a400 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0010.g400 ⟨a399, trivial, a398, trivial⟩

theorem a401 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0010.g401 ⟨trivial, trivial, trivial, trivial⟩

theorem a402 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g402 ⟨trivial, a401, trivial⟩

theorem a403 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0010.g403 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a404 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0010.g404 ⟨trivial, trivial, trivial, trivial, trivial, a403, trivial⟩

theorem a405 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0010.g405 ⟨a404, a402, a400, trivial⟩

theorem a406 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g406 ⟨trivial, a405, trivial⟩

theorem a407 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0010.g407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a408 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0010.g408 ⟨trivial, trivial, a407, trivial⟩

theorem a409 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0010.g409 ⟨trivial, trivial, trivial, trivial⟩

theorem a410 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g410 ⟨trivial, a409, trivial⟩

theorem a411 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0010.g411 ⟨trivial, a410, trivial, a408, trivial⟩

theorem a412 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0010.g412 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a413 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0010.g413 ⟨trivial, trivial, trivial, a412, trivial⟩

theorem a414 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g414 ⟨trivial, a413, trivial⟩

theorem a415 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0010.g415 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a416 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0010.g416 ⟨a415, a414, trivial, trivial, trivial, trivial, a411, trivial⟩

theorem a417 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0010.g417 ⟨a416, a406, a397, a396, trivial, trivial, a394, trivial⟩

theorem a418 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0010.g418 ⟨a417, a381, a359, trivial, trivial⟩

theorem a419 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0010.g419 ⟨trivial, trivial, trivial⟩

theorem a420 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g420 ⟨trivial, a419, trivial⟩

theorem a421 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0010.g421 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a422 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0010.g422 ⟨a421, a420, trivial, trivial, trivial⟩

theorem a423 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g423 ⟨trivial, a422, trivial⟩

theorem a424 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0010.g424 ⟨a423, a418, trivial⟩

theorem a425 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0010.g425 ⟨trivial, trivial, trivial⟩

theorem a426 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g426 ⟨trivial, a425, trivial⟩

theorem a427 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0010.g427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a428 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0010.g428 ⟨a427, a426, trivial, trivial, trivial⟩

theorem a429 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0010.g429 ⟨trivial, trivial, trivial⟩

theorem a430 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g430 ⟨trivial, a429, trivial⟩

theorem a431 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0010.g431 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a432 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0010.g432 ⟨a431, a430, trivial, trivial, trivial⟩

theorem a433 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g433 ⟨trivial, a432, trivial⟩

theorem a434 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0010.g434 ⟨trivial, trivial, trivial, trivial⟩

theorem a435 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0010.g435 ⟨a434, a433, a428, trivial⟩

theorem a436 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0010.g436 ⟨a435, a424, trivial⟩

theorem a437 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0010.g437 ⟨trivial, trivial, trivial⟩

theorem a438 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0010.g438 ⟨trivial, trivial, trivial⟩

theorem a439 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0010.g439 ⟨trivial, a438, trivial⟩

theorem a440 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0011.g440 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a441 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0011.g441 ⟨a440, a439, trivial, a437, trivial⟩

theorem a442 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0011.g442 ⟨trivial, trivial, trivial⟩

theorem a443 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g443 ⟨trivial, a442, trivial⟩

theorem a444 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0011.g444 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a445 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g445 ⟨trivial, a444, trivial⟩

theorem a446 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g446 ⟨trivial, a445, trivial⟩

theorem a447 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g447 ⟨trivial, a446, trivial⟩

theorem a448 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0011.g448 ⟨trivial, trivial, trivial, trivial, a447, trivial⟩

theorem a449 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0011.g449 ⟨a448, a443, a441, trivial⟩

theorem a450 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0011.g450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a451 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0011.g451 ⟨a450, trivial, trivial, trivial, trivial, trivial⟩

theorem a452 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0011.g452 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a453 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g453 ⟨trivial, a452, trivial⟩

theorem a454 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0011.g454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a455 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0011.g455 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a454, trivial⟩

theorem a456 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0011.g456 ⟨a455, a453, trivial, trivial, a451, trivial⟩

theorem a457 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0011.g457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a458 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0011.g458 ⟨trivial, trivial, trivial, trivial, trivial, a457, trivial⟩

theorem a459 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0011.g459 ⟨a458, a456, trivial⟩

theorem a460 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0011.g460 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a461 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0011.g461 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a462 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g462 ⟨trivial, a461, trivial⟩

theorem a463 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0011.g463 ⟨trivial, a462, a460, trivial⟩

theorem a464 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0011.g464 ⟨trivial, trivial, trivial, trivial⟩

theorem a465 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g465 ⟨trivial, a464, trivial⟩

theorem a466 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0011.g466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a467 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0011.g467 ⟨a466, a465, trivial, trivial, trivial, a463, trivial⟩

theorem a468 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0011.g468 ⟨a467, trivial, a459, trivial⟩

theorem a469 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0011.g469 ⟨trivial, trivial, trivial, trivial⟩

theorem a470 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0011.g470 ⟨trivial, trivial, trivial, a469, trivial⟩

theorem a471 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0011.g471 ⟨trivial, trivial, trivial⟩

theorem a472 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0011.g472 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a473 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0011.g473 ⟨a472, a471, a470, trivial⟩

theorem a474 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0011.g474 ⟨trivial, trivial, trivial⟩

theorem a475 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0011.g475 ⟨trivial, trivial, trivial⟩

theorem a476 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0011.g476 ⟨trivial, a475, trivial⟩

theorem a477 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0011.g477 ⟨trivial, a476, trivial, a474, trivial⟩

theorem a478 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0011.g478 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a479 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0011.g479 ⟨trivial, trivial, trivial, trivial, a478, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
