module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0208
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0209
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0210
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0211
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0051

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a8320 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0208.g8320 ⟨trivial, trivial, trivial, trivial⟩

theorem a8321 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0208.g8321 ⟨trivial, a8320, trivial⟩

theorem a8322 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0208.g8322 ⟨trivial, a8321, trivial⟩

theorem a8323 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0208.g8323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8324 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0208.g8324 ⟨a8323, a8322, trivial, trivial⟩

theorem a8325 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0208.g8325 ⟨a8324, trivial⟩

theorem a8326 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0208.g8326 ⟨trivial, a8325, trivial⟩

theorem a8327 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0208.g8327 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8328 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0208.g8328 ⟨a8327, trivial⟩

theorem a8329 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0208.g8329 ⟨trivial, a8328, trivial⟩

theorem a8330 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 47 Block0208.g8330 ⟨trivial, a8329, trivial, trivial, trivial, trivial, trivial⟩

theorem a8331 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0208.g8331 ⟨a8330, a8326, trivial, trivial⟩

theorem a8332 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0208.g8332 ⟨trivial, trivial, a8331, trivial⟩

theorem a8333 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0208.g8333 ⟨trivial, trivial, trivial⟩

theorem a8334 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0208.g8334 ⟨trivial, a8333, trivial⟩

theorem a8335 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0208.g8335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8336 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0208.g8336 ⟨a8335, a8334, trivial, trivial⟩

theorem a8337 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0208.g8337 ⟨trivial, trivial, trivial, trivial⟩

theorem a8338 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0208.g8338 ⟨trivial, a8337, trivial⟩

theorem a8339 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0208.g8339 ⟨trivial, a8338, trivial⟩

theorem a8340 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0208.g8340 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8341 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0208.g8341 ⟨a8340, a8339, trivial, trivial⟩

theorem a8342 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0208.g8342 ⟨trivial, a8341, trivial⟩

theorem a8343 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0208.g8343 ⟨trivial, a8342, a8336, trivial⟩

theorem a8344 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0208.g8344 ⟨trivial, trivial, trivial, trivial⟩

theorem a8345 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0208.g8345 ⟨trivial, a8344, trivial⟩

theorem a8346 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0208.g8346 ⟨trivial, a8345, trivial⟩

theorem a8347 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0208.g8347 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8348 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0208.g8348 ⟨a8347, a8346, trivial, trivial⟩

theorem a8349 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0208.g8349 ⟨trivial, a8348, trivial⟩

theorem a8350 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0208.g8350 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8351 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0208.g8351 ⟨a8350, a8349, a8343, trivial⟩

theorem a8352 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0208.g8352 ⟨trivial, trivial, trivial, trivial⟩

theorem a8353 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0208.g8353 ⟨trivial, trivial, trivial, trivial⟩

theorem a8354 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0208.g8354 ⟨a8353, trivial⟩

theorem a8355 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0208.g8355 ⟨trivial, a8354, trivial, a8352, trivial⟩

theorem a8356 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0208.g8356 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8357 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0208.g8357 ⟨a8356, a8355, trivial⟩

theorem a8358 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0208.g8358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8359 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0208.g8359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8360 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0209.g8360 ⟨a8359, trivial, trivial, a8358, trivial⟩

theorem a8361 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0209.g8361 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8362 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0209.g8362 ⟨trivial, trivial, a8361, trivial⟩

theorem a8363 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0209.g8363 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8364 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0209.g8364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8365 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 78 Block0209.g8365 ⟨a8364, trivial, a8363, a8362, trivial, trivial, trivial, a8360, trivial⟩

theorem a8366 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0209.g8366 ⟨a8365, a8357, trivial, trivial⟩

theorem a8367 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0209.g8367 ⟨trivial, a8366, trivial⟩

theorem a8368 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0209.g8368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8369 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0209.g8369 ⟨a8368, trivial, trivial, trivial, trivial⟩

theorem a8370 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0209.g8370 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8371 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0209.g8371 ⟨trivial, a8370, trivial⟩

theorem a8372 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0209.g8372 ⟨trivial, a8371, trivial, trivial⟩

theorem a8373 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0209.g8373 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8374 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0209.g8374 ⟨trivial, a8373, trivial⟩

theorem a8375 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0209.g8375 ⟨trivial, a8374, a8372, trivial⟩

theorem a8376 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0209.g8376 ⟨trivial, trivial, trivial, trivial⟩

theorem a8377 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0209.g8377 ⟨trivial, trivial, trivial, trivial⟩

theorem a8378 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0209.g8378 ⟨trivial, a8377, trivial⟩

theorem a8379 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0209.g8379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8380 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0209.g8380 ⟨a8379, a8378, trivial, trivial, trivial⟩

theorem a8381 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0209.g8381 ⟨trivial, a8380, trivial⟩

theorem a8382 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0209.g8382 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8383 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0209.g8383 ⟨a8382, a8381, a8376, a8375, trivial, trivial, trivial, a8369, trivial⟩

theorem a8384 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0209.g8384 ⟨a8383, a8367, a8351, trivial, trivial⟩

theorem a8385 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0209.g8385 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8386 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0209.g8386 ⟨trivial, a8385, trivial⟩

theorem a8387 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0209.g8387 ⟨a8386, a8384, trivial⟩

theorem a8388 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0209.g8388 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8389 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0209.g8389 ⟨trivial, trivial, trivial, trivial, a8388, trivial⟩

theorem a8390 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0209.g8390 ⟨trivial, trivial, trivial⟩

theorem a8391 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0209.g8391 ⟨trivial, a8390, trivial, trivial, trivial⟩

theorem a8392 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0209.g8392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8393 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0209.g8393 ⟨trivial, trivial, a8392, trivial⟩

theorem a8394 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0209.g8394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8395 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0209.g8395 ⟨a8394, a8393, trivial, trivial⟩

theorem a8396 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0209.g8396 ⟨trivial, a8395, trivial⟩

theorem a8397 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0209.g8397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8398 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0209.g8398 ⟨a8397, a8396, a8391, a8389, trivial, trivial⟩

theorem a8399 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0209.g8399 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8400 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0210.g8400 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8401 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0210.g8401 ⟨trivial, trivial, a8400, trivial⟩

theorem a8402 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0210.g8402 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8403 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0210.g8403 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8404 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0210.g8404 ⟨trivial, trivial, a8403, trivial⟩

theorem a8405 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0210.g8405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8406 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0210.g8406 ⟨a8405, trivial, a8404, trivial, trivial⟩

theorem a8407 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0210.g8407 ⟨trivial, a8406, trivial⟩

theorem a8408 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0210.g8408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8409 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0210.g8409 ⟨a8408, a8407, trivial, a8402, trivial, trivial⟩

theorem a8410 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0210.g8410 ⟨trivial, a8409, trivial⟩

theorem a8411 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0210.g8411 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8412 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0210.g8412 ⟨a8411, a8410, a8401, a8399, trivial, trivial, a8398, trivial⟩

theorem a8413 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 0 Block0210.g8413 ⟨a8412, a8387, a8332, a8319, trivial⟩

theorem a8414 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0210.g8414 ⟨trivial, trivial, trivial, trivial⟩

theorem a8415 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0210.g8415 ⟨trivial, a8414, trivial⟩

theorem a8416 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0210.g8416 ⟨trivial, a8415, trivial, trivial, trivial⟩

theorem a8417 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0210.g8417 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8418 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0210.g8418 ⟨trivial, a8417, trivial⟩

theorem a8419 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0210.g8419 ⟨trivial, a8418, trivial, a8416, trivial⟩

theorem a8420 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0210.g8420 ⟨trivial, a8419, trivial⟩

theorem a8421 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0210.g8421 ⟨a8420, a8413, trivial⟩

theorem a8422 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0210.g8422 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8423 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 29 Block0210.g8423 ⟨trivial, trivial, trivial, a8422, trivial, trivial⟩

theorem a8424 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0210.g8424 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8425 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0210.g8425 ⟨trivial, trivial, a8424, trivial⟩

theorem a8426 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0210.g8426 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8427 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0210.g8427 ⟨a8426, a8425, trivial, trivial⟩

theorem a8428 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0210.g8428 ⟨trivial, a8427, trivial⟩

theorem a8429 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0210.g8429 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8430 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0210.g8430 ⟨a8429, a8428, a8423, trivial, trivial⟩

theorem a8431 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0210.g8431 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8432 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0210.g8432 ⟨trivial, trivial, trivial, trivial⟩

theorem a8433 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0210.g8433 ⟨trivial, trivial, a8432, trivial⟩

theorem a8434 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0210.g8434 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8435 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0210.g8435 ⟨trivial, trivial, trivial, a8434, trivial⟩

theorem a8436 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0210.g8436 ⟨trivial, trivial, trivial, trivial⟩

theorem a8437 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0210.g8437 ⟨trivial, a8436, trivial⟩

theorem a8438 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0210.g8438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8439 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0210.g8439 ⟨a8438, a8437, a8435, trivial, trivial⟩

theorem a8440 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0211.g8440 ⟨trivial, a8439, trivial⟩

theorem a8441 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0211.g8441 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8442 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 0 Block0211.g8442 ⟨a8441, a8440, a8433, a8431, a8430, trivial⟩

theorem a8443 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0211.g8443 ⟨trivial, trivial, trivial, trivial⟩

theorem a8444 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0211.g8444 ⟨trivial, trivial, a8443, trivial⟩

theorem a8445 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0211.g8445 ⟨trivial, trivial, trivial, trivial⟩

theorem a8446 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0211.g8446 ⟨trivial, a8445, trivial⟩

theorem a8447 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 9 Block0211.g8447 ⟨trivial, a8446, a8444, trivial, trivial⟩

theorem a8448 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0211.g8448 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8449 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0211.g8449 ⟨trivial, trivial, a8448, trivial⟩

theorem a8450 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0211.g8450 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8451 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0211.g8451 ⟨trivial, trivial, trivial, trivial⟩

theorem a8452 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0211.g8452 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8453 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0211.g8453 ⟨trivial, trivial, trivial, a8452, trivial⟩

theorem a8454 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0211.g8454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8455 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0211.g8455 ⟨a8454, a8453, trivial, trivial⟩

theorem a8456 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0211.g8456 ⟨trivial, a8455, trivial⟩

theorem a8457 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0211.g8457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8458 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0211.g8458 ⟨a8457, a8456, a8451, a8450, trivial, trivial⟩

theorem a8459 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0211.g8459 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8460 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0211.g8460 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8461 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0211.g8461 ⟨trivial, trivial, a8460, trivial⟩

theorem a8462 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0211.g8462 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8463 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0211.g8463 ⟨trivial, trivial, trivial, trivial⟩

theorem a8464 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0211.g8464 ⟨trivial, a8463, trivial⟩

theorem a8465 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0211.g8465 ⟨trivial, a8464, trivial, trivial⟩

theorem a8466 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0211.g8466 ⟨trivial, trivial, trivial, trivial⟩

theorem a8467 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0211.g8467 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8468 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0211.g8468 ⟨a8467, a8466, trivial, trivial⟩

theorem a8469 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0211.g8469 ⟨trivial, a8468, trivial⟩

theorem a8470 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0211.g8470 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8471 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0211.g8471 ⟨a8470, a8469, a8465, a8462, trivial, trivial⟩

theorem a8472 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0211.g8472 ⟨trivial, a8471, trivial⟩

theorem a8473 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0211.g8473 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8474 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 0 Block0211.g8474 ⟨a8473, a8472, a8461, a8459, a8458, trivial⟩

theorem a8475 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0211.g8475 ⟨trivial, a8474, trivial⟩

theorem a8476 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0211.g8476 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8477 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 8, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0211.g8477 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8478 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 8, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0211.g8478 ⟨a8477, trivial⟩

theorem a8479 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0211.g8479 ⟨a8478, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
