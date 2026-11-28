module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0708
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0709
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0710
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0711
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0162
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0167
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0170
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0173
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0174
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0176

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a28320 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0708.g28320 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28321 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0708.g28321 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28322 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0708.g28322 ⟨trivial, trivial, a28321, trivial⟩

theorem a28323 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0708.g28323 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28324 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0708.g28324 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28325 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0708.g28325 ⟨trivial, trivial, trivial, a28324, trivial⟩

theorem a28326 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0708.g28326 ⟨trivial, a28325, trivial⟩

theorem a28327 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0708.g28327 ⟨trivial, a28326, trivial, trivial⟩

theorem a28328 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0708.g28328 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28329 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0708.g28329 ⟨a28328, a28327, a28323, trivial, trivial, trivial⟩

theorem a28330 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0708.g28330 ⟨trivial, a28329, trivial⟩

theorem a28331 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0708.g28331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28332 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0708.g28332 ⟨a28331, a28330, a28322, a28320, trivial, a28319, trivial⟩

theorem a28333 : GoodAt (mkPar 11 4) tab11 [5, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0708.g28333 ⟨trivial, a28332, trivial⟩

theorem a28334 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0708.g28334 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28335 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 5, 6, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0708.g28335 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28336 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 6, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0708.g28336 ⟨a28335, trivial⟩

theorem a28337 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0708.g28337 ⟨a28336, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28338 : GoodAt (mkPar 11 4) tab11 [5, 6, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0708.g28338 ⟨a28337, trivial⟩

theorem a28339 : GoodAt (mkPar 11 4) tab11 [6, 6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 30 Block0708.g28339 ⟨a28338, trivial, trivial, trivial, trivial, a28334, trivial⟩

theorem a28340 : GoodAt (mkPar 11 4) tab11 [6, 6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0708.g28340 ⟨a28339, a28333, trivial, trivial, trivial, trivial, a28316, trivial⟩

theorem a28341 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0708.g28341 ⟨a28340, a28305, a28232, trivial, trivial, trivial, a28225, trivial⟩

theorem a28342 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0708.g28342 ⟨a28341, a28179, a27952, trivial, trivial, trivial, a27939, trivial⟩

theorem a28343 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0708.g28343 ⟨a28342, a27782, a27327, trivial, a27310, trivial⟩

theorem a28344 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0708.g28344 ⟨a28343, a26827, a26004, trivial⟩

theorem a28345 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0708.g28345 ⟨trivial, trivial, trivial⟩

theorem a28346 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0708.g28346 ⟨trivial, trivial, trivial, trivial⟩

theorem a28347 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0708.g28347 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28348 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0708.g28348 ⟨trivial, trivial, a28347, trivial⟩

theorem a28349 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0708.g28349 ⟨trivial, a28348, trivial⟩

theorem a28350 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0708.g28350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28351 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0708.g28351 ⟨a28350, a28349, trivial, trivial, trivial, trivial⟩

theorem a28352 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0708.g28352 ⟨a28351, a28346, trivial, trivial⟩

theorem a28353 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0708.g28353 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28354 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0708.g28354 ⟨a28353, trivial, trivial, trivial⟩

theorem a28355 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0708.g28355 ⟨trivial, trivial, trivial⟩

theorem a28356 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0708.g28356 ⟨trivial, a28355, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28357 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0708.g28357 ⟨a28356, trivial, trivial, a28354, trivial⟩

theorem a28358 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0708.g28358 ⟨a28357, a28352, trivial⟩

theorem a28359 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0708.g28359 ⟨trivial, a28358, trivial⟩

theorem a28360 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0709.g28360 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28361 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0709.g28361 ⟨a28360, trivial, trivial, trivial⟩

theorem a28362 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0709.g28362 ⟨trivial, a28361, trivial⟩

theorem a28363 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0709.g28363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28364 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0709.g28364 ⟨a28363, trivial, trivial, trivial, trivial⟩

theorem a28365 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0709.g28365 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28366 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0709.g28366 ⟨a28365, trivial, trivial, trivial⟩

theorem a28367 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0709.g28367 ⟨trivial, a28366, trivial⟩

theorem a28368 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0709.g28368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28369 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0709.g28369 ⟨a28368, a28367, a28364, trivial⟩

theorem a28370 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0709.g28370 ⟨trivial, a28369, trivial⟩

theorem a28371 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0709.g28371 ⟨trivial, trivial, trivial, trivial⟩

theorem a28372 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0709.g28372 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28373 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0709.g28373 ⟨a28372, trivial⟩

theorem a28374 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0709.g28374 ⟨trivial, a28373, trivial, a28371, trivial⟩

theorem a28375 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0709.g28375 ⟨a28374, a28370, trivial, a28362, trivial⟩

theorem a28376 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0709.g28376 ⟨a28375, a28359, a28345, trivial⟩

theorem a28377 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0709.g28377 ⟨a28376, trivial⟩

theorem a28378 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0709.g28378 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28379 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0709.g28379 ⟨a28378, trivial, trivial⟩

theorem a28380 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0709.g28380 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28381 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0709.g28381 ⟨a28380, trivial, trivial, trivial⟩

theorem a28382 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0709.g28382 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28383 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0709.g28383 ⟨a28382, trivial, trivial, trivial, trivial⟩

theorem a28384 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0709.g28384 ⟨a28383, a28381, trivial⟩

theorem a28385 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0709.g28385 ⟨trivial, a28384, trivial⟩

theorem a28386 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0709.g28386 ⟨trivial, trivial, trivial, trivial⟩

theorem a28387 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0709.g28387 ⟨trivial, a28386, trivial⟩

theorem a28388 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0709.g28388 ⟨trivial, a28387, trivial, trivial, trivial, trivial⟩

theorem a28389 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0709.g28389 ⟨a28388, a28385, a28379, trivial⟩

theorem a28390 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0709.g28390 ⟨trivial, a28389, trivial⟩

theorem a28391 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0709.g28391 ⟨trivial, trivial, trivial⟩

theorem a28392 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0709.g28392 ⟨trivial, trivial, trivial, trivial⟩

theorem a28393 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0709.g28393 ⟨trivial, a28392, trivial⟩

theorem a28394 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0709.g28394 ⟨trivial, a28393, trivial⟩

theorem a28395 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0709.g28395 ⟨trivial, a28394, a28391, trivial⟩

theorem a28396 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0709.g28396 ⟨trivial, trivial, trivial⟩

theorem a28397 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0709.g28397 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28398 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0709.g28398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28399 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0709.g28399 ⟨a28398, a28397, trivial⟩

theorem a28400 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0710.g28400 ⟨trivial, a28399, trivial⟩

theorem a28401 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0710.g28401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28402 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0710.g28402 ⟨a28401, a28400, trivial, a28396, trivial⟩

theorem a28403 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0710.g28403 ⟨trivial, a28402, trivial⟩

theorem a28404 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0710.g28404 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28405 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 4, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0710.g28405 ⟨trivial, trivial, trivial, trivial⟩

theorem a28406 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0710.g28406 ⟨trivial, a28405, trivial⟩

theorem a28407 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0710.g28407 ⟨trivial, a28406, trivial, trivial, trivial, trivial⟩

theorem a28408 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0710.g28408 ⟨trivial, a28407, trivial⟩

theorem a28409 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0710.g28409 ⟨trivial, a28408, trivial, trivial, a28404, trivial⟩

theorem a28410 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0710.g28410 ⟨a28409, a28403, trivial, trivial, a28395, trivial⟩

theorem a28411 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0710.g28411 ⟨a28410, a28390, trivial, trivial⟩

theorem a28412 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0710.g28412 ⟨a28411, a28377, trivial⟩

theorem a28413 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0710.g28413 ⟨trivial, trivial, trivial⟩

theorem a28414 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0710.g28414 ⟨trivial, a28413, trivial⟩

theorem a28415 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0710.g28415 ⟨trivial, a28414, trivial⟩

theorem a28416 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0710.g28416 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28417 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0710.g28417 ⟨a28416, a28415, trivial⟩

theorem a28418 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0710.g28418 ⟨a28417, trivial⟩

theorem a28419 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0710.g28419 ⟨trivial, trivial, trivial⟩

theorem a28420 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0710.g28420 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28421 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0710.g28421 ⟨a28420, a28419, trivial, trivial⟩

theorem a28422 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0710.g28422 ⟨trivial, a28421, trivial⟩

theorem a28423 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0710.g28423 ⟨trivial, a28422, trivial⟩

theorem a28424 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0710.g28424 ⟨trivial, trivial, trivial⟩

theorem a28425 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0710.g28425 ⟨trivial, trivial, trivial, trivial⟩

theorem a28426 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0710.g28426 ⟨a28425, a28424, trivial⟩

theorem a28427 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0710.g28427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28428 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0710.g28428 ⟨a28427, trivial, trivial, trivial, trivial⟩

theorem a28429 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0710.g28429 ⟨a28428, a28426, trivial⟩

theorem a28430 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0710.g28430 ⟨trivial, a28429, trivial⟩

theorem a28431 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0710.g28431 ⟨trivial, trivial, trivial, trivial⟩

theorem a28432 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0710.g28432 ⟨trivial, a28431, trivial⟩

theorem a28433 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0710.g28433 ⟨trivial, a28432, trivial⟩

theorem a28434 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0710.g28434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28435 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0710.g28435 ⟨a28434, trivial, a28433, trivial⟩

theorem a28436 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0710.g28436 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28437 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0710.g28437 ⟨trivial, a28436, trivial⟩

theorem a28438 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0710.g28438 ⟨trivial, a28437, trivial⟩

theorem a28439 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0710.g28439 ⟨trivial, trivial, trivial⟩

theorem a28440 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0711.g28440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28441 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0711.g28441 ⟨a28440, trivial, a28439, trivial⟩

theorem a28442 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0711.g28442 ⟨trivial, a28441, trivial⟩

theorem a28443 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0711.g28443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28444 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0711.g28444 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28445 : GoodAt (mkPar 11 4) tab11 [3, 4, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0711.g28445 ⟨trivial, a28444, trivial⟩

theorem a28446 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0711.g28446 ⟨trivial, a28445, trivial, trivial, a28443, trivial⟩

theorem a28447 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0711.g28447 ⟨a28446, a28442, a28438, trivial, a28435, trivial⟩

theorem a28448 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0711.g28448 ⟨a28447, a28430, a28423, trivial, trivial⟩

theorem a28449 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0711.g28449 ⟨a28448, a28418, trivial⟩

theorem a28450 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0711.g28450 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28451 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0711.g28451 ⟨a28450, trivial, trivial⟩

theorem a28452 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0711.g28452 ⟨trivial, trivial, trivial, trivial⟩

theorem a28453 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0711.g28453 ⟨trivial, trivial, trivial, trivial⟩

theorem a28454 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0711.g28454 ⟨trivial, a28453, trivial⟩

theorem a28455 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0711.g28455 ⟨trivial, a28454, trivial⟩

theorem a28456 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0711.g28456 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28457 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0711.g28457 ⟨trivial, a28456, trivial⟩

theorem a28458 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0711.g28458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28459 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0711.g28459 ⟨a28458, a28457, a28455, trivial, trivial, a28452, trivial⟩

theorem a28460 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0711.g28460 ⟨a28459, trivial, a28451, trivial⟩

theorem a28461 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0711.g28461 ⟨a28460, a28449, trivial⟩

theorem a28462 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0711.g28462 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28463 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0711.g28463 ⟨a28462, trivial, trivial⟩

theorem a28464 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0711.g28464 ⟨trivial, a28463, trivial⟩

theorem a28465 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0711.g28465 ⟨trivial, a28464, trivial⟩

theorem a28466 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0711.g28466 ⟨a28465, a28461, trivial⟩

theorem a28467 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0711.g28467 ⟨trivial, trivial, trivial⟩

theorem a28468 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0711.g28468 ⟨a28467, trivial⟩

theorem a28469 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0711.g28469 ⟨trivial, trivial, trivial, trivial⟩

theorem a28470 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0711.g28470 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28471 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0711.g28471 ⟨trivial, trivial, trivial⟩

theorem a28472 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0711.g28472 ⟨trivial, trivial, a28471, trivial⟩

theorem a28473 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0711.g28473 ⟨trivial, a28472, trivial⟩

theorem a28474 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0711.g28474 ⟨trivial, a28473, trivial⟩

theorem a28475 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0711.g28475 ⟨trivial, trivial, trivial, trivial⟩

theorem a28476 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0711.g28476 ⟨trivial, trivial, a28475, trivial⟩

theorem a28477 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 1, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0711.g28477 ⟨trivial, trivial, trivial, trivial⟩

theorem a28478 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0711.g28478 ⟨trivial, trivial, a28477, trivial⟩

theorem a28479 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0711.g28479 ⟨trivial, a28478, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
