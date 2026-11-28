module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0708
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0709
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0710
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0711
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0176

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a28320 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0708.g28320 ⟨trivial, a28319, trivial, trivial, trivial, trivial, trivial⟩

theorem a28321 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0708.g28321 ⟨a28320, a28317, trivial, a28311, trivial⟩

theorem a28322 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0708.g28322 ⟨trivial, a28321, trivial⟩

theorem a28323 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0708.g28323 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28324 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0708.g28324 ⟨trivial, a28323, trivial⟩

theorem a28325 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0708.g28325 ⟨trivial, a28324, trivial, trivial, trivial, trivial⟩

theorem a28326 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0708.g28326 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28327 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0708.g28327 ⟨trivial, a28326, trivial⟩

theorem a28328 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0708.g28328 ⟨trivial, a28327, trivial, trivial, trivial, trivial⟩

theorem a28329 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0708.g28329 ⟨trivial, a28328, trivial⟩

theorem a28330 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0708.g28330 ⟨trivial, a28329, trivial, trivial, trivial, trivial, a28325, trivial⟩

theorem a28331 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0708.g28331 ⟨a28330, a28322, trivial, trivial, a28308, trivial⟩

theorem a28332 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0708.g28332 ⟨a28331, a28292, trivial⟩

theorem a28333 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0708.g28333 ⟨a28332, trivial⟩

theorem a28334 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0708.g28334 ⟨a28333, a28191, trivial⟩

theorem a28335 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0708.g28335 ⟨trivial, trivial, trivial, trivial⟩

theorem a28336 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0708.g28336 ⟨trivial, trivial, trivial, trivial⟩

theorem a28337 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0708.g28337 ⟨trivial, a28336, trivial⟩

theorem a28338 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0708.g28338 ⟨trivial, a28337, trivial⟩

theorem a28339 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0708.g28339 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28340 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0708.g28340 ⟨a28339, a28338, trivial, trivial, trivial, a28335, trivial⟩

theorem a28341 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0708.g28341 ⟨a28340, trivial, trivial⟩

theorem a28342 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0708.g28342 ⟨trivial, trivial, trivial, trivial⟩

theorem a28343 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0708.g28343 ⟨trivial, a28342, trivial⟩

theorem a28344 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0708.g28344 ⟨trivial, a28343, trivial⟩

theorem a28345 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0708.g28345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28346 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0708.g28346 ⟨a28345, a28344, trivial, trivial⟩

theorem a28347 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0708.g28347 ⟨a28346, trivial⟩

theorem a28348 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0708.g28348 ⟨a28347, trivial⟩

theorem a28349 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0708.g28349 ⟨trivial, trivial, trivial, trivial⟩

theorem a28350 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0708.g28350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28351 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0708.g28351 ⟨a28350, a28349, trivial⟩

theorem a28352 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0708.g28352 ⟨trivial, a28351, trivial⟩

theorem a28353 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0708.g28353 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28354 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0708.g28354 ⟨a28353, a28352, trivial, trivial⟩

theorem a28355 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0708.g28355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28356 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0708.g28356 ⟨a28355, trivial, trivial⟩

theorem a28357 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0708.g28357 ⟨trivial, a28356, trivial⟩

theorem a28358 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0708.g28358 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28359 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0708.g28359 ⟨a28358, a28357, trivial, trivial⟩

theorem a28360 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0709.g28360 ⟨a28359, trivial⟩

theorem a28361 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0709.g28361 ⟨trivial, a28360, a28354, trivial⟩

theorem a28362 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0709.g28362 ⟨a28361, a28348, a28341, trivial⟩

theorem a28363 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0709.g28363 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28364 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0709.g28364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28365 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0709.g28365 ⟨a28364, a28363, trivial⟩

theorem a28366 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0709.g28366 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28367 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0709.g28367 ⟨trivial, trivial, trivial, trivial, a28366, trivial⟩

theorem a28368 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0709.g28368 ⟨trivial, trivial, a28367, trivial⟩

theorem a28369 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0709.g28369 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28370 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0709.g28370 ⟨trivial, trivial, trivial, trivial, a28369, trivial⟩

theorem a28371 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0709.g28371 ⟨trivial, trivial, a28370, trivial⟩

theorem a28372 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0709.g28372 ⟨trivial, a28371, trivial⟩

theorem a28373 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0709.g28373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28374 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0709.g28374 ⟨a28373, a28372, trivial, trivial, trivial, trivial, a28368, trivial⟩

theorem a28375 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0709.g28375 ⟨a28374, a28365, trivial, trivial⟩

theorem a28376 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0709.g28376 ⟨trivial, trivial, trivial, trivial⟩

theorem a28377 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0709.g28377 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28378 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0709.g28378 ⟨trivial, trivial, trivial, trivial, a28377, trivial⟩

theorem a28379 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0709.g28379 ⟨trivial, trivial, a28378, trivial⟩

theorem a28380 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0709.g28380 ⟨trivial, a28379, trivial⟩

theorem a28381 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0709.g28381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28382 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0709.g28382 ⟨a28381, a28380, a28376, trivial, trivial⟩

theorem a28383 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0709.g28383 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28384 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0709.g28384 ⟨trivial, trivial, a28383, trivial⟩

theorem a28385 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0709.g28385 ⟨trivial, a28384, trivial⟩

theorem a28386 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0709.g28386 ⟨trivial, a28385, trivial, trivial, trivial⟩

theorem a28387 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0709.g28387 ⟨trivial, a28386, trivial⟩

theorem a28388 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0709.g28388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28389 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0709.g28389 ⟨a28388, a28387, trivial, trivial, trivial, trivial, a28382, trivial⟩

theorem a28390 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0709.g28390 ⟨a28389, trivial, a28375, trivial⟩

theorem a28391 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0709.g28391 ⟨trivial, trivial, trivial, trivial⟩

theorem a28392 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0709.g28392 ⟨trivial, a28391, trivial⟩

theorem a28393 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0709.g28393 ⟨trivial, a28392, trivial, trivial⟩

theorem a28394 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0709.g28394 ⟨trivial, trivial, a28393, trivial⟩

theorem a28395 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 4, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0709.g28395 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28396 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0709.g28396 ⟨a28395, trivial, trivial, trivial, trivial⟩

theorem a28397 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0709.g28397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28398 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0709.g28398 ⟨a28397, a28396, trivial⟩

theorem a28399 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0709.g28399 ⟨trivial, a28398, trivial⟩

theorem a28400 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0710.g28400 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28401 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0710.g28401 ⟨a28400, a28399, trivial, trivial⟩

theorem a28402 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0710.g28402 ⟨trivial, trivial, trivial, trivial⟩

theorem a28403 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0710.g28403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28404 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0710.g28404 ⟨a28403, trivial, trivial, trivial, trivial⟩

theorem a28405 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0710.g28405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28406 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0710.g28406 ⟨a28405, trivial, trivial, trivial, a28404, trivial⟩

theorem a28407 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0710.g28407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28408 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0710.g28408 ⟨a28407, trivial, a28406, trivial⟩

theorem a28409 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0710.g28409 ⟨trivial, a28408, trivial⟩

theorem a28410 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0710.g28410 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28411 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0710.g28411 ⟨trivial, trivial, trivial, trivial, trivial, a28410, trivial⟩

theorem a28412 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0710.g28412 ⟨trivial, trivial, a28411, trivial⟩

theorem a28413 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0710.g28413 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28414 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0710.g28414 ⟨trivial, trivial, trivial, a28413, trivial⟩

theorem a28415 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0710.g28415 ⟨trivial, a28414, trivial⟩

theorem a28416 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0710.g28416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28417 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0710.g28417 ⟨a28416, a28415, trivial, trivial, trivial, trivial, a28412, trivial⟩

theorem a28418 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0710.g28418 ⟨a28417, a28409, a28402, trivial, trivial⟩

theorem a28419 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0710.g28419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28420 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0710.g28420 ⟨trivial, trivial, a28419, trivial⟩

theorem a28421 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0710.g28421 ⟨trivial, a28420, trivial⟩

theorem a28422 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0710.g28422 ⟨trivial, a28421, trivial, trivial, trivial, trivial⟩

theorem a28423 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0710.g28423 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28424 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0710.g28424 ⟨trivial, a28423, trivial⟩

theorem a28425 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0710.g28425 ⟨trivial, a28424, trivial, trivial, trivial, trivial⟩

theorem a28426 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0710.g28426 ⟨trivial, a28425, trivial⟩

theorem a28427 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0710.g28427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28428 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0710.g28428 ⟨a28427, a28426, trivial, trivial, trivial, a28422, trivial⟩

theorem a28429 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0710.g28429 ⟨a28428, a28418, trivial⟩

theorem a28430 : GoodAt (mkPar 12 5) tab12 [1, 5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0710.g28430 ⟨trivial, trivial, trivial⟩

theorem a28431 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0710.g28431 ⟨a28430, a28429, trivial⟩

theorem a28432 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0710.g28432 ⟨trivial, trivial, trivial, trivial⟩

theorem a28433 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0710.g28433 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28434 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0710.g28434 ⟨trivial, trivial, trivial, trivial, a28433, trivial⟩

theorem a28435 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0710.g28435 ⟨trivial, trivial, a28434, trivial⟩

theorem a28436 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0710.g28436 ⟨trivial, a28435, trivial⟩

theorem a28437 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0710.g28437 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28438 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0710.g28438 ⟨a28437, a28436, a28432, trivial, trivial⟩

theorem a28439 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0710.g28439 ⟨trivial, trivial, trivial, trivial⟩

theorem a28440 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0711.g28440 ⟨trivial, a28439, trivial⟩

theorem a28441 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0711.g28441 ⟨trivial, a28440, trivial, trivial, trivial⟩

theorem a28442 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0711.g28442 ⟨trivial, a28441, trivial⟩

theorem a28443 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0711.g28443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28444 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0711.g28444 ⟨a28443, a28442, trivial, a28438, trivial⟩

theorem a28445 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0711.g28445 ⟨trivial, trivial, trivial, trivial⟩

theorem a28446 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0711.g28446 ⟨trivial, trivial, trivial, trivial⟩

theorem a28447 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0711.g28447 ⟨trivial, a28446, trivial⟩

theorem a28448 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0711.g28448 ⟨trivial, a28447, trivial, trivial⟩

theorem a28449 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0711.g28449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28450 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0711.g28450 ⟨trivial, trivial, a28449, trivial⟩

theorem a28451 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0711.g28451 ⟨trivial, a28450, trivial⟩

theorem a28452 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0711.g28452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28453 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0711.g28453 ⟨a28452, a28451, trivial, trivial, trivial, trivial⟩

theorem a28454 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0711.g28454 ⟨trivial, trivial, trivial, trivial⟩

theorem a28455 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0711.g28455 ⟨trivial, a28454, trivial⟩

theorem a28456 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0711.g28456 ⟨trivial, a28455, trivial, trivial, trivial, trivial⟩

theorem a28457 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0711.g28457 ⟨trivial, a28456, trivial⟩

theorem a28458 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0711.g28458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28459 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0711.g28459 ⟨a28458, a28457, a28453, trivial⟩

theorem a28460 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0711.g28460 ⟨trivial, a28459, trivial⟩

theorem a28461 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0711.g28461 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28462 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0711.g28462 ⟨trivial, trivial, trivial, trivial⟩

theorem a28463 : GoodAt (mkPar 12 5) tab12 [7, 8, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0711.g28463 ⟨a28462, trivial⟩

theorem a28464 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 126 Block0711.g28464 ⟨a28463, trivial, trivial, trivial, trivial, trivial, trivial, a28461, trivial⟩

theorem a28465 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 78 Block0711.g28465 ⟨a28464, a28460, trivial, a28448, a28445, trivial, trivial, trivial, a28444, trivial⟩

theorem a28466 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0711.g28466 ⟨a28465, a28431, a28401, a28394, trivial, trivial, a28390, trivial⟩

theorem a28467 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0711.g28467 ⟨a28466, trivial, trivial⟩

theorem a28468 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0711.g28468 ⟨trivial, trivial, trivial⟩

theorem a28469 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0711.g28469 ⟨trivial, a28468, trivial⟩

theorem a28470 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0711.g28470 ⟨trivial, a28469, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28471 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0711.g28471 ⟨a28470, trivial, trivial⟩

theorem a28472 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0711.g28472 ⟨trivial, a28471, trivial⟩

theorem a28473 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0711.g28473 ⟨a28472, a28467, trivial⟩

theorem a28474 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0711.g28474 ⟨trivial, trivial, trivial, trivial⟩

theorem a28475 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0711.g28475 ⟨trivial, trivial, a28474, trivial⟩

theorem a28476 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0711.g28476 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28477 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 1, 0, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0711.g28477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28478 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0711.g28478 ⟨trivial, trivial, a28477, trivial⟩

theorem a28479 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0711.g28479 ⟨trivial, a28478, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
