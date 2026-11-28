module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1008
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1009
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1010
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1011
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0219
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0227
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0235
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0238
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0244
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0245
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0246
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0249
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0251

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a40320 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1008.g40320 ⟨trivial, a40319, trivial⟩

theorem a40321 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1008.g40321 ⟨trivial, a40320, trivial, trivial⟩

theorem a40322 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1008.g40322 ⟨trivial, a40321, a40315, trivial⟩

theorem a40323 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1008.g40323 ⟨trivial, a40322, trivial⟩

theorem a40324 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1008.g40324 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40325 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1008.g40325 ⟨a40324, a40323, trivial, trivial, trivial, trivial⟩

theorem a40326 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1008.g40326 ⟨trivial, trivial, trivial, trivial⟩

theorem a40327 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1008.g40327 ⟨trivial, trivial, trivial⟩

theorem a40328 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1008.g40328 ⟨trivial, a40327, trivial, trivial⟩

theorem a40329 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1008.g40329 ⟨trivial, trivial, trivial, trivial⟩

theorem a40330 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1008.g40330 ⟨trivial, a40329, trivial⟩

theorem a40331 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1008.g40331 ⟨trivial, a40330, trivial⟩

theorem a40332 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1008.g40332 ⟨trivial, a40331, trivial, trivial⟩

theorem a40333 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1008.g40333 ⟨trivial, a40332, trivial⟩

theorem a40334 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1008.g40334 ⟨trivial, a40333, trivial, trivial⟩

theorem a40335 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1008.g40335 ⟨trivial, a40334, a40328, trivial⟩

theorem a40336 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1008.g40336 ⟨trivial, trivial, trivial, trivial⟩

theorem a40337 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1008.g40337 ⟨trivial, trivial, a40336, trivial⟩

theorem a40338 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1008.g40338 ⟨trivial, trivial, trivial, trivial⟩

theorem a40339 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1008.g40339 ⟨trivial, a40338, trivial⟩

theorem a40340 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1008.g40340 ⟨trivial, a40339, trivial, trivial⟩

theorem a40341 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1008.g40341 ⟨trivial, a40340, trivial, trivial⟩

theorem a40342 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1008.g40342 ⟨trivial, trivial, trivial, trivial⟩

theorem a40343 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1008.g40343 ⟨trivial, a40342, trivial⟩

theorem a40344 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1008.g40344 ⟨trivial, a40343, a40341, trivial⟩

theorem a40345 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1008.g40345 ⟨trivial, a40344, trivial⟩

theorem a40346 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1008.g40346 ⟨trivial, a40345, a40337, trivial⟩

theorem a40347 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1008.g40347 ⟨trivial, trivial, trivial, trivial⟩

theorem a40348 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1008.g40348 ⟨trivial, a40347, trivial, trivial⟩

theorem a40349 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1008.g40349 ⟨trivial, trivial, trivial, trivial⟩

theorem a40350 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1008.g40350 ⟨trivial, a40349, trivial⟩

theorem a40351 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1008.g40351 ⟨trivial, a40350, trivial, trivial⟩

theorem a40352 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1008.g40352 ⟨trivial, a40351, a40348, trivial⟩

theorem a40353 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1008.g40353 ⟨trivial, a40352, trivial⟩

theorem a40354 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1008.g40354 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40355 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1008.g40355 ⟨a40354, a40353, a40346, trivial, a40335, trivial⟩

theorem a40356 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1008.g40356 ⟨trivial, a40355, trivial⟩

theorem a40357 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1008.g40357 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40358 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1008.g40358 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40359 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1008.g40359 ⟨a40358, trivial⟩

theorem a40360 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 126 Block1009.g40360 ⟨a40359, trivial, trivial, trivial, trivial, trivial, trivial, a40357, trivial⟩

theorem a40361 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1009.g40361 ⟨a40360, a40356, a40326, trivial, trivial, a40325, trivial⟩

theorem a40362 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1009.g40362 ⟨a40361, trivial⟩

theorem a40363 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1009.g40363 ⟨a40362, a40312, trivial, trivial, trivial, trivial, a39943, trivial⟩

theorem a40364 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1009.g40364 ⟨a40363, a39884, a39457, a39454, trivial, trivial, a39323, trivial⟩

theorem a40365 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1009.g40365 ⟨a40364, a39103, a38230, trivial, trivial, a38220, trivial⟩

theorem a40366 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1009.g40366 ⟨a40365, a37666, trivial, trivial, a36475, trivial⟩

theorem a40367 : GoodAt (mkPar 12 5) tab12 [0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1009.g40367 ⟨a40366, a35061, trivial⟩

theorem a40368 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1009.g40368 ⟨trivial, trivial, trivial⟩

theorem a40369 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1009.g40369 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40370 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1009.g40370 ⟨a40369, trivial, trivial, trivial, a40368, trivial⟩

theorem a40371 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1009.g40371 ⟨a40370, trivial, trivial, trivial⟩

theorem a40372 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1009.g40372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40373 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1009.g40373 ⟨a40372, trivial, trivial, trivial, trivial⟩

theorem a40374 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1009.g40374 ⟨trivial, trivial, trivial⟩

theorem a40375 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1009.g40375 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40376 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1009.g40376 ⟨a40375, a40374, trivial, trivial, trivial, a40373, trivial⟩

theorem a40377 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1009.g40377 ⟨a40376, trivial, a40371, trivial⟩

theorem a40378 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1009.g40378 ⟨trivial, trivial, trivial⟩

theorem a40379 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1009.g40379 ⟨a40378, a40377, trivial⟩

theorem a40380 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1009.g40380 ⟨trivial, trivial, trivial, trivial⟩

theorem a40381 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1009.g40381 ⟨a40380, a40379, trivial⟩

theorem a40382 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1009.g40382 ⟨trivial, trivial, trivial⟩

theorem a40383 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1009.g40383 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40384 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1009.g40384 ⟨trivial, a40383, trivial⟩

theorem a40385 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1009.g40385 ⟨trivial, trivial, trivial, trivial, trivial, a40384, trivial⟩

theorem a40386 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1009.g40386 ⟨a40385, a40382, trivial, trivial⟩

theorem a40387 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1009.g40387 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40388 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1009.g40388 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40389 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1009.g40389 ⟨trivial, a40388, trivial⟩

theorem a40390 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1009.g40390 ⟨trivial, a40389, trivial, trivial, trivial, trivial, trivial, a40387, trivial⟩

theorem a40391 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1009.g40391 ⟨a40390, trivial, trivial, a40386, trivial⟩

theorem a40392 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1009.g40392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40393 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1009.g40393 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40394 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1009.g40394 ⟨trivial, a40393, trivial⟩

theorem a40395 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1009.g40395 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40396 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1009.g40396 ⟨a40395, a40394, trivial, a40392, trivial⟩

theorem a40397 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1009.g40397 ⟨trivial, a40396, trivial⟩

theorem a40398 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1009.g40398 ⟨trivial, a40397, trivial⟩

theorem a40399 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1009.g40399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40400 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1010.g40400 ⟨a40399, trivial, trivial, trivial⟩

theorem a40401 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1010.g40401 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40402 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1010.g40402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a40401, trivial⟩

theorem a40403 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1010.g40403 ⟨a40402, trivial, a40400, trivial⟩

theorem a40404 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1010.g40404 ⟨trivial, a40403, trivial⟩

theorem a40405 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1010.g40405 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40406 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1010.g40406 ⟨trivial, trivial, trivial, trivial, a40405, trivial⟩

theorem a40407 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1010.g40407 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40408 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1010.g40408 ⟨trivial, a40407, trivial⟩

theorem a40409 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1010.g40409 ⟨trivial, a40408, trivial⟩

theorem a40410 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1010.g40410 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40411 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1010.g40411 ⟨trivial, a40410, trivial⟩

theorem a40412 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1010.g40412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40413 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block1010.g40413 ⟨a40412, a40411, a40409, trivial, trivial, trivial, trivial, a40406, trivial⟩

theorem a40414 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1010.g40414 ⟨a40413, a40404, a40398, trivial, trivial, trivial, a40391, trivial⟩

theorem a40415 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1010.g40415 ⟨a40414, a40381, trivial, trivial⟩

theorem a40416 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1010.g40416 ⟨trivial, trivial, trivial⟩

theorem a40417 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1010.g40417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40418 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1010.g40418 ⟨a40417, a40416, trivial, trivial⟩

theorem a40419 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1010.g40419 ⟨trivial, a40418, trivial⟩

theorem a40420 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1010.g40420 ⟨a40419, a40415, trivial⟩

theorem a40421 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1010.g40421 ⟨trivial, trivial, trivial⟩

theorem a40422 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1010.g40422 ⟨trivial, a40421, trivial, trivial, trivial⟩

theorem a40423 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1010.g40423 ⟨trivial, trivial, a40422, trivial⟩

theorem a40424 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1010.g40424 ⟨trivial, trivial, trivial, trivial⟩

theorem a40425 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1010.g40425 ⟨trivial, trivial, trivial, a40424, trivial⟩

theorem a40426 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1010.g40426 ⟨trivial, trivial, trivial, trivial⟩

theorem a40427 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1010.g40427 ⟨trivial, trivial, trivial, trivial⟩

theorem a40428 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1010.g40428 ⟨trivial, a40427, trivial⟩

theorem a40429 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1010.g40429 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40430 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1010.g40430 ⟨a40429, a40428, trivial, a40426, trivial, trivial, trivial, a40425, trivial⟩

theorem a40431 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1010.g40431 ⟨a40430, a40423, trivial, trivial⟩

theorem a40432 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1010.g40432 ⟨trivial, trivial, trivial⟩

theorem a40433 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1010.g40433 ⟨trivial, trivial, trivial, trivial⟩

theorem a40434 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1010.g40434 ⟨trivial, trivial, a40433, trivial⟩

theorem a40435 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1010.g40435 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40436 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1010.g40436 ⟨a40435, trivial, trivial, trivial⟩

theorem a40437 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1010.g40437 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40438 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1010.g40438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a40437, trivial⟩

theorem a40439 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1010.g40439 ⟨a40438, trivial, a40436, trivial⟩

theorem a40440 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1011.g40440 ⟨trivial, a40439, trivial⟩

theorem a40441 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1011.g40441 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40442 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1011.g40442 ⟨trivial, trivial, trivial, trivial⟩

theorem a40443 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1011.g40443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40444 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1011.g40444 ⟨trivial, a40443, trivial⟩

theorem a40445 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1011.g40445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40446 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1011.g40446 ⟨a40445, a40444, trivial, a40442, trivial, trivial, trivial, a40441, trivial⟩

theorem a40447 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1011.g40447 ⟨a40446, a40440, a40434, trivial, trivial⟩

theorem a40448 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1011.g40448 ⟨trivial, a40447, trivial⟩

theorem a40449 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1011.g40449 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40450 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1011.g40450 ⟨trivial, trivial, trivial⟩

theorem a40451 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1011.g40451 ⟨trivial, a40450, trivial, trivial, trivial, trivial⟩

theorem a40452 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1011.g40452 ⟨trivial, a40451, trivial⟩

theorem a40453 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1011.g40453 ⟨trivial, a40452, trivial, trivial, trivial, trivial, trivial, a40449, trivial⟩

theorem a40454 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1011.g40454 ⟨a40453, a40448, a40432, trivial, trivial, a40431, trivial⟩

theorem a40455 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1011.g40455 ⟨a40454, a40420, trivial, trivial⟩

theorem a40456 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1011.g40456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40457 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1011.g40457 ⟨a40456, trivial, trivial, trivial⟩

theorem a40458 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1011.g40458 ⟨trivial, a40457, trivial⟩

theorem a40459 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1011.g40459 ⟨trivial, a40458, trivial, trivial⟩

theorem a40460 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1011.g40460 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40461 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1011.g40461 ⟨trivial, a40460, trivial⟩

theorem a40462 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1011.g40462 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40463 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block1011.g40463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a40462, trivial⟩

theorem a40464 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1011.g40464 ⟨a40463, a40461, trivial, trivial⟩

theorem a40465 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1011.g40465 ⟨trivial, a40464, trivial⟩

theorem a40466 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1011.g40466 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40467 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1011.g40467 ⟨trivial, a40466, trivial⟩

theorem a40468 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1011.g40468 ⟨trivial, a40467, trivial, trivial, trivial, trivial, trivial⟩

theorem a40469 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1011.g40469 ⟨a40468, a40465, a40459, trivial, trivial⟩

theorem a40470 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1011.g40470 ⟨trivial, trivial, trivial, trivial⟩

theorem a40471 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1011.g40471 ⟨trivial, a40470, trivial⟩

theorem a40472 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1011.g40472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40473 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 5 Block1011.g40473 ⟨a40472, trivial, a40471, trivial, trivial⟩

theorem a40474 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1011.g40474 ⟨trivial, a40473, trivial⟩

theorem a40475 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1011.g40475 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40476 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1011.g40476 ⟨trivial, a40475, trivial⟩

theorem a40477 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1011.g40477 ⟨trivial, a40476, trivial, trivial, trivial, trivial, trivial⟩

theorem a40478 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1011.g40478 ⟨a40477, a40474, trivial, trivial, trivial⟩

theorem a40479 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1011.g40479 ⟨trivial, a40478, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
