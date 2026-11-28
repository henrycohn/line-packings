module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1308
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1309
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1310
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1311
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0321
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0324
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0325
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0326

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a52320 : GoodAt (mkPar 12 5) tab12 [4, 0, 9, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1308.g52320 ⟨trivial, a52319, trivial⟩

theorem a52321 : GoodAt (mkPar 12 5) tab12 [0, 9, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1308.g52321 ⟨trivial, a52320, trivial, trivial, trivial, a52317, trivial⟩

theorem a52322 : GoodAt (mkPar 12 5) tab12 [9, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1308.g52322 ⟨trivial, a52321, trivial⟩

theorem a52323 : GoodAt (mkPar 12 5) tab12 [10, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1308.g52323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52324 : GoodAt (mkPar 12 5) tab12 [9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 11 174 Block1308.g52324 ⟨a52323, a52322, a52314, trivial, a52312, trivial, a52311, trivial, trivial, trivial, a52310, trivial⟩

theorem a52325 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 78 Block1308.g52325 ⟨a52324, a52306, a52261, trivial, a52255, a52247, trivial, trivial, trivial, a52246, trivial⟩

theorem a52326 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 6 Block1308.g52326 ⟨a52325, a52218, a52018, a52005, a52002, trivial, trivial, a51989, trivial⟩

theorem a52327 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1308.g52327 ⟨a52326, a51878, a51479, a51432, trivial⟩

theorem a52328 : GoodAt (mkPar 12 5) tab12 [1, 1, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1308.g52328 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52329 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1308.g52329 ⟨a52328, trivial, trivial⟩

theorem a52330 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1308.g52330 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52331 : GoodAt (mkPar 12 5) tab12 [1, 2, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1308.g52331 ⟨a52330, trivial, trivial⟩

theorem a52332 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1308.g52332 ⟨a52331, trivial, trivial⟩

theorem a52333 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1308.g52333 ⟨trivial, trivial, trivial⟩

theorem a52334 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1308.g52334 ⟨trivial, trivial, trivial⟩

theorem a52335 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1308.g52335 ⟨trivial, a52334, trivial⟩

theorem a52336 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1308.g52336 ⟨trivial, a52335, trivial, trivial, trivial, trivial⟩

theorem a52337 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1308.g52337 ⟨a52336, a52333, trivial⟩

theorem a52338 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1308.g52338 ⟨a52337, trivial⟩

theorem a52339 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1308.g52339 ⟨a52338, trivial⟩

theorem a52340 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1308.g52340 ⟨trivial, trivial, trivial⟩

theorem a52341 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1308.g52341 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52342 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1308.g52342 ⟨a52341, a52340, trivial⟩

theorem a52343 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1308.g52343 ⟨trivial, trivial, trivial⟩

theorem a52344 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1308.g52344 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52345 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1308.g52345 ⟨a52344, a52343, trivial⟩

theorem a52346 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1308.g52346 ⟨a52345, trivial⟩

theorem a52347 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1308.g52347 ⟨trivial, a52346, a52342, trivial⟩

theorem a52348 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1308.g52348 ⟨a52347, a52339, trivial⟩

theorem a52349 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1308.g52349 ⟨trivial, trivial, trivial, trivial⟩

theorem a52350 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1308.g52350 ⟨trivial, a52349, trivial⟩

theorem a52351 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1308.g52351 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52352 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1308.g52352 ⟨a52351, a52350, trivial, trivial⟩

theorem a52353 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1308.g52353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52354 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1308.g52354 ⟨a52353, a52352, trivial⟩

theorem a52355 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1308.g52355 ⟨a52354, trivial⟩

theorem a52356 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1308.g52356 ⟨trivial, a52355, trivial, trivial⟩

theorem a52357 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1308.g52357 ⟨a52356, trivial, trivial⟩

theorem a52358 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1308.g52358 ⟨a52357, trivial⟩

theorem a52359 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1308.g52359 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52360 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1309.g52360 ⟨a52359, trivial, trivial⟩

theorem a52361 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1309.g52361 ⟨trivial, a52360, trivial⟩

theorem a52362 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1309.g52362 ⟨trivial, trivial, trivial, trivial⟩

theorem a52363 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1309.g52363 ⟨trivial, trivial, trivial, trivial⟩

theorem a52364 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1309.g52364 ⟨trivial, a52363, trivial⟩

theorem a52365 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1309.g52365 ⟨trivial, a52364, trivial⟩

theorem a52366 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1309.g52366 ⟨trivial, trivial, trivial⟩

theorem a52367 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1309.g52367 ⟨trivial, a52366, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52368 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1309.g52368 ⟨a52367, a52365, trivial, trivial, trivial, a52362, trivial⟩

theorem a52369 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1309.g52369 ⟨a52368, a52361, trivial⟩

theorem a52370 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1309.g52370 ⟨trivial, a52369, trivial⟩

theorem a52371 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1309.g52371 ⟨trivial, trivial, trivial⟩

theorem a52372 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1309.g52372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52373 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1309.g52373 ⟨a52372, trivial, trivial⟩

theorem a52374 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1309.g52374 ⟨trivial, a52373, trivial⟩

theorem a52375 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1309.g52375 ⟨trivial, a52374, trivial⟩

theorem a52376 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1309.g52376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52377 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1309.g52377 ⟨a52376, a52375, trivial, trivial⟩

theorem a52378 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1309.g52378 ⟨trivial, a52377, trivial⟩

theorem a52379 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1309.g52379 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52380 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1309.g52380 ⟨a52379, trivial⟩

theorem a52381 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1309.g52381 ⟨trivial, a52380, trivial, trivial, trivial, trivial⟩

theorem a52382 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1309.g52382 ⟨a52381, a52378, trivial, trivial, a52371, trivial⟩

theorem a52383 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1309.g52383 ⟨a52382, a52370, trivial, trivial⟩

theorem a52384 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1309.g52384 ⟨a52383, a52358, trivial⟩

theorem a52385 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1309.g52385 ⟨trivial, trivial, trivial⟩

theorem a52386 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1309.g52386 ⟨trivial, trivial, trivial, trivial⟩

theorem a52387 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1309.g52387 ⟨trivial, a52386, trivial⟩

theorem a52388 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1309.g52388 ⟨trivial, a52387, trivial, trivial, trivial⟩

theorem a52389 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1309.g52389 ⟨trivial, a52388, trivial⟩

theorem a52390 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1309.g52390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52391 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1309.g52391 ⟨a52390, a52389, trivial, trivial, trivial, trivial⟩

theorem a52392 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1309.g52392 ⟨a52391, trivial, trivial, a52385, trivial⟩

theorem a52393 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1309.g52393 ⟨a52392, a52384, trivial⟩

theorem a52394 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1309.g52394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52395 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1309.g52395 ⟨a52394, trivial, trivial, trivial⟩

theorem a52396 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1309.g52396 ⟨a52395, trivial, trivial⟩

theorem a52397 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1309.g52397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52398 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1309.g52398 ⟨a52397, trivial, trivial⟩

theorem a52399 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1309.g52399 ⟨trivial, trivial, trivial⟩

theorem a52400 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1310.g52400 ⟨trivial, a52399, trivial⟩

theorem a52401 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1310.g52401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52402 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1310.g52402 ⟨a52401, a52400, trivial, trivial, trivial, a52398, trivial⟩

theorem a52403 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1310.g52403 ⟨a52402, a52396, trivial⟩

theorem a52404 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1310.g52404 ⟨trivial, trivial, trivial, trivial⟩

theorem a52405 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1310.g52405 ⟨trivial, trivial, trivial, trivial, trivial, a52404, trivial⟩

theorem a52406 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1310.g52406 ⟨a52405, trivial, a52403, trivial⟩

theorem a52407 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1310.g52407 ⟨trivial, trivial, trivial⟩

theorem a52408 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1310.g52408 ⟨trivial, a52407, trivial⟩

theorem a52409 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1310.g52409 ⟨trivial, a52408, trivial, trivial, trivial⟩

theorem a52410 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1310.g52410 ⟨a52409, trivial, trivial⟩

theorem a52411 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1310.g52411 ⟨trivial, trivial, trivial⟩

theorem a52412 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1310.g52412 ⟨trivial, trivial, trivial, trivial⟩

theorem a52413 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1310.g52413 ⟨trivial, trivial, trivial⟩

theorem a52414 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1310.g52414 ⟨trivial, trivial, trivial⟩

theorem a52415 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1310.g52415 ⟨trivial, a52414, trivial⟩

theorem a52416 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1310.g52416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52417 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1310.g52417 ⟨a52416, a52415, a52413, trivial, trivial, a52412, trivial⟩

theorem a52418 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1310.g52418 ⟨a52417, a52411, trivial⟩

theorem a52419 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1310.g52419 ⟨trivial, a52418, trivial⟩

theorem a52420 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1310.g52420 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52421 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1310.g52421 ⟨a52420, trivial, trivial⟩

theorem a52422 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1310.g52422 ⟨trivial, trivial, trivial, trivial⟩

theorem a52423 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1310.g52423 ⟨trivial, a52422, trivial⟩

theorem a52424 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1310.g52424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52425 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1310.g52425 ⟨a52424, a52423, trivial, trivial, trivial, a52421, trivial⟩

theorem a52426 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1310.g52426 ⟨a52425, a52419, a52410, trivial⟩

theorem a52427 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1310.g52427 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52428 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1310.g52428 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52429 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1310.g52429 ⟨trivial, a52428, trivial⟩

theorem a52430 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1310.g52430 ⟨trivial, a52429, trivial, trivial, a52427, trivial⟩

theorem a52431 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1310.g52431 ⟨a52430, a52426, trivial⟩

theorem a52432 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1310.g52432 ⟨trivial, trivial, trivial⟩

theorem a52433 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1310.g52433 ⟨trivial, a52432, trivial⟩

theorem a52434 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1310.g52434 ⟨a52433, a52431, trivial⟩

theorem a52435 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1310.g52435 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52436 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1310.g52436 ⟨a52435, trivial, trivial⟩

theorem a52437 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1310.g52437 ⟨trivial, a52436, trivial⟩

theorem a52438 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1310.g52438 ⟨trivial, a52437, trivial, trivial⟩

theorem a52439 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1310.g52439 ⟨trivial, trivial, trivial, a52438, trivial⟩

theorem a52440 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1311.g52440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52441 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1311.g52441 ⟨a52440, trivial, trivial⟩

theorem a52442 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1311.g52442 ⟨trivial, a52441, trivial⟩

theorem a52443 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1311.g52443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52444 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1311.g52444 ⟨a52443, a52442, trivial, trivial, trivial⟩

theorem a52445 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1311.g52445 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52446 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1311.g52446 ⟨trivial, a52445, trivial⟩

theorem a52447 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1311.g52447 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52448 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1311.g52448 ⟨a52447, a52446, a52444, trivial⟩

theorem a52449 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1311.g52449 ⟨trivial, a52448, trivial⟩

theorem a52450 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1311.g52450 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52451 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1311.g52451 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52452 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1311.g52452 ⟨trivial, trivial, trivial, a52451, trivial⟩

theorem a52453 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1311.g52453 ⟨trivial, a52452, trivial⟩

theorem a52454 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1311.g52454 ⟨trivial, a52453, trivial, trivial, trivial, trivial, trivial, a52450, trivial⟩

theorem a52455 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1311.g52455 ⟨a52454, a52449, trivial, trivial, trivial, trivial, a52439, trivial⟩

theorem a52456 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1311.g52456 ⟨a52455, a52434, trivial, trivial, a52406, trivial⟩

theorem a52457 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1311.g52457 ⟨a52456, a52393, trivial⟩

theorem a52458 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1311.g52458 ⟨trivial, trivial, trivial⟩

theorem a52459 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1311.g52459 ⟨trivial, trivial, trivial⟩

theorem a52460 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1311.g52460 ⟨trivial, a52459, trivial, trivial, trivial, trivial⟩

theorem a52461 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1311.g52461 ⟨a52460, a52458, trivial⟩

theorem a52462 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1311.g52462 ⟨trivial, a52461, trivial⟩

theorem a52463 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1311.g52463 ⟨a52462, a52457, trivial⟩

theorem a52464 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1311.g52464 ⟨trivial, trivial, trivial⟩

theorem a52465 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1311.g52465 ⟨trivial, a52464, trivial⟩

theorem a52466 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1311.g52466 ⟨trivial, trivial, trivial, trivial⟩

theorem a52467 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1311.g52467 ⟨trivial, a52466, trivial⟩

theorem a52468 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1311.g52468 ⟨trivial, a52467, trivial⟩

theorem a52469 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1311.g52469 ⟨trivial, a52468, trivial, trivial, trivial, trivial⟩

theorem a52470 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1311.g52470 ⟨a52469, a52465, trivial⟩

theorem a52471 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1311.g52471 ⟨trivial, trivial, trivial⟩

theorem a52472 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1311.g52472 ⟨trivial, a52471, trivial⟩

theorem a52473 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1311.g52473 ⟨trivial, trivial, trivial⟩

theorem a52474 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1311.g52474 ⟨trivial, a52473, trivial⟩

theorem a52475 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1311.g52475 ⟨trivial, a52474, trivial, trivial, trivial, trivial⟩

theorem a52476 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1311.g52476 ⟨a52475, a52472, trivial⟩

theorem a52477 : GoodAt (mkPar 12 5) tab12 [2, 2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1311.g52477 ⟨trivial, a52476, trivial⟩

theorem a52478 : GoodAt (mkPar 12 5) tab12 [2, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1311.g52478 ⟨trivial, a52477, trivial, a52470, trivial⟩

theorem a52479 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1311.g52479 ⟨a52478, a52463, a52348, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
