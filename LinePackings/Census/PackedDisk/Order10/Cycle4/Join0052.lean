module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0208
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0209
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0210
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0211
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0051

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a8320 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0208.g8320 ⟨trivial, a8319, trivial, trivial, trivial⟩

theorem a8321 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0208.g8321 ⟨trivial, a8320, trivial⟩

theorem a8322 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0208.g8322 ⟨trivial, a8321, trivial, trivial, trivial, a8317, trivial⟩

theorem a8323 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0208.g8323 ⟨a8322, a8316, trivial, a8307, trivial⟩

theorem a8324 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0208.g8324 ⟨a8323, a8302, trivial⟩

theorem a8325 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0208.g8325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8326 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0208.g8326 ⟨a8325, trivial, trivial, trivial⟩

theorem a8327 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0208.g8327 ⟨a8326, trivial⟩

theorem a8328 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0208.g8328 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8329 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0208.g8329 ⟨a8328, trivial, trivial, trivial⟩

theorem a8330 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0208.g8330 ⟨trivial, trivial, trivial⟩

theorem a8331 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0208.g8331 ⟨trivial, trivial, trivial, trivial, a8330, trivial⟩

theorem a8332 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0208.g8332 ⟨a8331, trivial⟩

theorem a8333 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0208.g8333 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8334 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0208.g8334 ⟨a8333, trivial⟩

theorem a8335 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0208.g8335 ⟨trivial, a8334, trivial⟩

theorem a8336 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0208.g8336 ⟨trivial, a8335, trivial, trivial, trivial, a8332, trivial⟩

theorem a8337 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0208.g8337 ⟨a8336, a8329, a8327, trivial⟩

theorem a8338 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0208.g8338 ⟨trivial, trivial, trivial⟩

theorem a8339 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0208.g8339 ⟨trivial, trivial, trivial, trivial⟩

theorem a8340 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0208.g8340 ⟨trivial, trivial, trivial, trivial⟩

theorem a8341 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0208.g8341 ⟨trivial, a8340, trivial⟩

theorem a8342 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0208.g8342 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8343 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0208.g8343 ⟨a8342, a8341, trivial, a8339, trivial⟩

theorem a8344 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0208.g8344 ⟨trivial, a8343, trivial⟩

theorem a8345 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0208.g8345 ⟨trivial, a8344, trivial⟩

theorem a8346 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0208.g8346 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8347 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0208.g8347 ⟨trivial, a8346, trivial⟩

theorem a8348 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0208.g8348 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8349 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0208.g8349 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8350 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0208.g8350 ⟨trivial, trivial, a8349, trivial⟩

theorem a8351 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0208.g8351 ⟨trivial, trivial, trivial⟩

theorem a8352 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0208.g8352 ⟨trivial, a8351, trivial, trivial, trivial, trivial, a8350, trivial⟩

theorem a8353 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0208.g8353 ⟨a8352, a8348, a8347, trivial⟩

theorem a8354 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0208.g8354 ⟨trivial, a8353, trivial⟩

theorem a8355 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0208.g8355 ⟨trivial, trivial, trivial⟩

theorem a8356 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0208.g8356 ⟨trivial, a8355, trivial, trivial, trivial⟩

theorem a8357 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0208.g8357 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8358 : GoodAt (mkPar 10 4) tab10 [0, 3, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0208.g8358 ⟨trivial, a8357, trivial⟩

theorem a8359 : GoodAt (mkPar 10 4) tab10 [3, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0208.g8359 ⟨trivial, a8358, trivial⟩

theorem a8360 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0209.g8360 ⟨trivial, trivial, trivial⟩

theorem a8361 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0209.g8361 ⟨trivial, a8360, trivial, trivial, trivial⟩

theorem a8362 : GoodAt (mkPar 10 4) tab10 [4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0209.g8362 ⟨trivial, a8361, trivial⟩

theorem a8363 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0209.g8363 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8364 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0209.g8364 ⟨a8363, a8362, a8359, trivial, trivial, a8356, trivial⟩

theorem a8365 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block0209.g8365 ⟨a8364, a8354, a8345, a8338, trivial, a8337, trivial⟩

theorem a8366 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0209.g8366 ⟨a8365, trivial, trivial⟩

theorem a8367 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0209.g8367 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8368 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0209.g8368 ⟨a8367, trivial, trivial, trivial⟩

theorem a8369 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0209.g8369 ⟨trivial, a8368, trivial⟩

theorem a8370 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0209.g8370 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8371 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0209.g8371 ⟨trivial, a8370, trivial⟩

theorem a8372 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0209.g8372 ⟨trivial, a8371, trivial, trivial, trivial, trivial, trivial⟩

theorem a8373 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0209.g8373 ⟨a8372, a8369, trivial, trivial⟩

theorem a8374 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0209.g8374 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8375 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0209.g8375 ⟨a8374, trivial, trivial, trivial⟩

theorem a8376 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0209.g8376 ⟨trivial, a8375, trivial⟩

theorem a8377 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0209.g8377 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8378 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0209.g8378 ⟨trivial, a8377, trivial⟩

theorem a8379 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0209.g8379 ⟨trivial, a8378, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8380 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0209.g8380 ⟨a8379, a8376, trivial, trivial⟩

theorem a8381 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0209.g8381 ⟨trivial, a8380, trivial⟩

theorem a8382 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0209.g8382 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8383 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0209.g8383 ⟨trivial, a8382, trivial⟩

theorem a8384 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0209.g8384 ⟨trivial, a8383, trivial, trivial, trivial⟩

theorem a8385 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0209.g8385 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8386 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0209.g8386 ⟨trivial, a8385, trivial⟩

theorem a8387 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0209.g8387 ⟨trivial, a8386, trivial⟩

theorem a8388 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0209.g8388 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8389 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0209.g8389 ⟨trivial, a8388, trivial⟩

theorem a8390 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0209.g8390 ⟨trivial, a8389, trivial, trivial, trivial⟩

theorem a8391 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0209.g8391 ⟨trivial, a8390, trivial⟩

theorem a8392 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 78 Block0209.g8392 ⟨trivial, a8391, a8387, trivial, trivial, trivial, a8384, trivial⟩

theorem a8393 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0209.g8393 ⟨a8392, a8381, trivial, trivial, a8373, trivial⟩

theorem a8394 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0209.g8394 ⟨a8393, a8366, trivial⟩

theorem a8395 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0209.g8395 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8396 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0209.g8396 ⟨a8395, trivial, trivial⟩

theorem a8397 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0209.g8397 ⟨trivial, a8396, trivial⟩

theorem a8398 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0209.g8398 ⟨trivial, a8397, trivial⟩

theorem a8399 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0209.g8399 ⟨a8398, a8394, trivial⟩

theorem a8400 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0210.g8400 ⟨trivial, trivial, trivial, trivial⟩

theorem a8401 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0210.g8401 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8402 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0210.g8402 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8403 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0210.g8403 ⟨trivial, trivial, trivial, trivial⟩

theorem a8404 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0210.g8404 ⟨trivial, trivial, a8403, trivial⟩

theorem a8405 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0210.g8405 ⟨trivial, a8404, trivial⟩

theorem a8406 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0210.g8406 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8407 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0210.g8407 ⟨a8406, a8405, a8402, a8401, trivial, trivial, a8400, trivial⟩

theorem a8408 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0210.g8408 ⟨a8407, trivial, trivial⟩

theorem a8409 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0210.g8409 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8410 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0210.g8410 ⟨a8409, trivial, trivial⟩

theorem a8411 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0210.g8411 ⟨trivial, a8410, trivial⟩

theorem a8412 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0210.g8412 ⟨trivial, trivial, trivial, trivial⟩

theorem a8413 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0210.g8413 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a8412, trivial⟩

theorem a8414 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0210.g8414 ⟨a8413, a8411, a8408, trivial⟩

theorem a8415 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0210.g8415 ⟨trivial, trivial, trivial, trivial⟩

theorem a8416 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0210.g8416 ⟨trivial, a8415, trivial⟩

theorem a8417 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0210.g8417 ⟨trivial, a8416, trivial, trivial⟩

theorem a8418 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0210.g8418 ⟨trivial, a8417, trivial⟩

theorem a8419 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0210.g8419 ⟨trivial, trivial, a8418, trivial⟩

theorem a8420 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0210.g8420 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8421 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0210.g8421 ⟨a8420, trivial, trivial, trivial, trivial⟩

theorem a8422 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0210.g8422 ⟨trivial, trivial, a8421, trivial⟩

theorem a8423 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0210.g8423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8424 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0210.g8424 ⟨a8423, trivial, trivial, trivial⟩

theorem a8425 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0210.g8425 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8426 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0210.g8426 ⟨trivial, trivial, trivial, a8425, trivial⟩

theorem a8427 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0210.g8427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a8426, trivial⟩

theorem a8428 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0210.g8428 ⟨a8427, a8424, a8422, trivial⟩

theorem a8429 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0210.g8429 ⟨trivial, a8428, trivial⟩

theorem a8430 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0210.g8430 ⟨trivial, trivial, trivial, trivial⟩

theorem a8431 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0210.g8431 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8432 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0210.g8432 ⟨trivial, a8431, trivial⟩

theorem a8433 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0210.g8433 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8434 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0210.g8434 ⟨a8433, a8432, trivial, trivial, trivial, trivial, a8430, trivial⟩

theorem a8435 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0210.g8435 ⟨a8434, a8429, trivial, trivial⟩

theorem a8436 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0210.g8436 ⟨trivial, trivial, trivial, trivial⟩

theorem a8437 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0210.g8437 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8438 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0210.g8438 ⟨a8437, trivial, a8436, trivial⟩

theorem a8439 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0210.g8439 ⟨trivial, a8438, trivial⟩

theorem a8440 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0211.g8440 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8441 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0211.g8441 ⟨trivial, a8440, trivial⟩

theorem a8442 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0211.g8442 ⟨trivial, a8441, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8443 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0211.g8443 ⟨a8442, a8439, trivial, trivial⟩

theorem a8444 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0211.g8444 ⟨trivial, a8443, trivial⟩

theorem a8445 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0211.g8445 ⟨trivial, trivial, trivial, trivial⟩

theorem a8446 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0211.g8446 ⟨trivial, a8445, trivial⟩

theorem a8447 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0211.g8447 ⟨trivial, a8446, trivial, trivial, trivial⟩

theorem a8448 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0211.g8448 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8449 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0211.g8449 ⟨trivial, a8448, trivial⟩

theorem a8450 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0211.g8450 ⟨trivial, a8449, trivial, trivial, trivial⟩

theorem a8451 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0211.g8451 ⟨trivial, a8450, trivial⟩

theorem a8452 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0211.g8452 ⟨trivial, a8451, trivial, trivial, trivial, a8447, trivial⟩

theorem a8453 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0211.g8453 ⟨a8452, a8444, a8435, trivial⟩

theorem a8454 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0211.g8454 ⟨trivial, trivial, trivial, trivial⟩

theorem a8455 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0211.g8455 ⟨trivial, a8454, trivial⟩

theorem a8456 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0211.g8456 ⟨a8455, a8453, trivial⟩

theorem a8457 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0211.g8457 ⟨trivial, trivial, trivial, trivial⟩

theorem a8458 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0211.g8458 ⟨trivial, a8457, trivial⟩

theorem a8459 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0211.g8459 ⟨trivial, a8458, trivial, trivial⟩

theorem a8460 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0211.g8460 ⟨trivial, trivial, trivial, trivial⟩

theorem a8461 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0211.g8461 ⟨trivial, a8460, trivial⟩

theorem a8462 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0211.g8462 ⟨trivial, a8461, trivial, a8459, trivial⟩

theorem a8463 : GoodAt (mkPar 10 4) tab10 [3, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0211.g8463 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8464 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0211.g8464 ⟨trivial, trivial, trivial, trivial⟩

theorem a8465 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0211.g8465 ⟨trivial, trivial, a8464, trivial⟩

theorem a8466 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0211.g8466 ⟨trivial, trivial, trivial, trivial⟩

theorem a8467 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0211.g8467 ⟨trivial, a8466, trivial⟩

theorem a8468 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0211.g8468 ⟨trivial, a8467, trivial, trivial, trivial⟩

theorem a8469 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0211.g8469 ⟨trivial, trivial, trivial, trivial⟩

theorem a8470 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0211.g8470 ⟨trivial, a8469, trivial⟩

theorem a8471 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0211.g8471 ⟨trivial, a8470, trivial, trivial, trivial⟩

theorem a8472 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0211.g8472 ⟨trivial, a8471, trivial⟩

theorem a8473 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0211.g8473 ⟨trivial, a8472, trivial, a8468, trivial⟩

theorem a8474 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0211.g8474 ⟨trivial, a8473, trivial⟩

theorem a8475 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0211.g8475 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8476 : GoodAt (mkPar 10 4) tab10 [6, 7, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0211.g8476 ⟨a8475, trivial⟩

theorem a8477 : GoodAt (mkPar 10 4) tab10 [7, 5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block0211.g8477 ⟨a8476, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8478 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 22 Block0211.g8478 ⟨a8477, a8474, a8465, trivial, a8463, trivial, trivial, a8462, trivial⟩

theorem a8479 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0211.g8479 ⟨a8478, a8456, a8419, trivial, trivial, a8414, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
