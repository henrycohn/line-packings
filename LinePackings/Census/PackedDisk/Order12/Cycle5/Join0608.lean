module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2432
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2433
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2434
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2435
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0607

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a97280 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2432.g97280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97281 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2432.g97281 ⟨a97280, trivial, trivial⟩

theorem a97282 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2432.g97282 ⟨trivial, a97281, trivial⟩

theorem a97283 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2432.g97283 ⟨trivial, trivial, trivial, trivial⟩

theorem a97284 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2432.g97284 ⟨trivial, trivial, trivial, trivial⟩

theorem a97285 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2432.g97285 ⟨trivial, a97284, trivial⟩

theorem a97286 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2432.g97286 ⟨trivial, a97285, trivial, trivial, trivial, trivial, a97283, trivial⟩

theorem a97287 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2432.g97287 ⟨a97286, a97282, a97279, trivial⟩

theorem a97288 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2432.g97288 ⟨trivial, a97287, trivial⟩

theorem a97289 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2432.g97289 ⟨trivial, trivial, trivial, trivial⟩

theorem a97290 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2432.g97290 ⟨trivial, a97289, trivial⟩

theorem a97291 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2432.g97291 ⟨trivial, a97290, trivial⟩

theorem a97292 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2432.g97292 ⟨trivial, a97291, trivial, trivial⟩

theorem a97293 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2432.g97293 ⟨trivial, trivial, trivial, trivial⟩

theorem a97294 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2432.g97294 ⟨trivial, a97293, trivial⟩

theorem a97295 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2432.g97295 ⟨trivial, a97294, trivial, a97292, trivial⟩

theorem a97296 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 5, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2432.g97296 ⟨trivial, trivial, trivial, trivial⟩

theorem a97297 : GoodAt (mkPar 12 5) tab12 [2, 1, 5, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2432.g97297 ⟨trivial, a97296, trivial⟩

theorem a97298 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2432.g97298 ⟨trivial, a97297, trivial, trivial, trivial⟩

theorem a97299 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2432.g97299 ⟨trivial, trivial, trivial, a97298, trivial, trivial⟩

theorem a97300 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2432.g97300 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97301 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2432.g97301 ⟨trivial, a97300, trivial⟩

theorem a97302 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2432.g97302 ⟨trivial, a97301, trivial, trivial, trivial⟩

theorem a97303 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 8, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2432.g97303 ⟨trivial, trivial, trivial, trivial⟩

theorem a97304 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 8, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2432.g97304 ⟨trivial, a97303, trivial⟩

theorem a97305 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2432.g97305 ⟨trivial, a97304, trivial⟩

theorem a97306 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2432.g97306 ⟨trivial, a97305, trivial, trivial⟩

theorem a97307 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 8, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2432.g97307 ⟨trivial, trivial, trivial⟩

theorem a97308 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 8, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2432.g97308 ⟨trivial, a97307, trivial⟩

theorem a97309 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2432.g97309 ⟨trivial, a97308, trivial, trivial⟩

theorem a97310 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2432.g97310 ⟨trivial, a97309, trivial⟩

theorem a97311 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2432.g97311 ⟨trivial, a97310, trivial, a97306, trivial⟩

theorem a97312 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2432.g97312 ⟨trivial, a97311, trivial⟩

theorem a97313 : GoodAt (mkPar 12 5) tab12 [9, 7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2432.g97313 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97314 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 10 158 Block2432.g97314 ⟨a97313, a97312, trivial, a97302, a97299, trivial, trivial, trivial, trivial, a97295, trivial⟩

theorem a97315 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2432.g97315 ⟨a97314, a97288, trivial, a97270, a97260, trivial, trivial, a97247, trivial⟩

theorem a97316 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2432.g97316 ⟨a97315, a97232, a97155, a97126, trivial⟩

theorem a97317 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2432.g97317 ⟨trivial, trivial, trivial⟩

theorem a97318 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2432.g97318 ⟨trivial, a97317, trivial⟩

theorem a97319 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2432.g97319 ⟨trivial, a97318, trivial, trivial, trivial, trivial⟩

theorem a97320 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2433.g97320 ⟨a97319, trivial, trivial⟩

theorem a97321 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2433.g97321 ⟨trivial, trivial, trivial⟩

theorem a97322 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2433.g97322 ⟨trivial, a97321, trivial⟩

theorem a97323 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2433.g97323 ⟨trivial, a97322, trivial, trivial, trivial, trivial⟩

theorem a97324 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2433.g97324 ⟨a97323, trivial, trivial⟩

theorem a97325 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2433.g97325 ⟨trivial, trivial, a97324, trivial⟩

theorem a97326 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2433.g97326 ⟨trivial, trivial, trivial⟩

theorem a97327 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2433.g97327 ⟨trivial, a97326, trivial⟩

theorem a97328 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2433.g97328 ⟨trivial, a97327, trivial, trivial, trivial, trivial⟩

theorem a97329 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2433.g97329 ⟨a97328, trivial, trivial⟩

theorem a97330 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2433.g97330 ⟨trivial, a97329, trivial⟩

theorem a97331 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2433.g97331 ⟨trivial, a97330, a97325, a97320, trivial⟩

theorem a97332 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2433.g97332 ⟨trivial, trivial, trivial⟩

theorem a97333 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2433.g97333 ⟨trivial, a97332, trivial⟩

theorem a97334 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2433.g97334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97335 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2433.g97335 ⟨a97334, a97333, trivial, trivial⟩

theorem a97336 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2433.g97336 ⟨a97335, trivial, trivial⟩

theorem a97337 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2433.g97337 ⟨trivial, trivial, trivial, trivial⟩

theorem a97338 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2433.g97338 ⟨trivial, a97337, trivial⟩

theorem a97339 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2433.g97339 ⟨trivial, a97338, trivial, trivial, trivial, trivial⟩

theorem a97340 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2433.g97340 ⟨a97339, a97336, trivial⟩

theorem a97341 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2433.g97341 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97342 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2433.g97342 ⟨a97341, trivial, trivial, trivial, trivial, trivial⟩

theorem a97343 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2433.g97343 ⟨a97342, trivial, trivial⟩

theorem a97344 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2433.g97344 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97345 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2433.g97345 ⟨a97344, a97343, trivial⟩

theorem a97346 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2433.g97346 ⟨trivial, a97345, trivial⟩

theorem a97347 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2433.g97347 ⟨trivial, trivial, trivial, trivial⟩

theorem a97348 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2433.g97348 ⟨trivial, trivial, trivial⟩

theorem a97349 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2433.g97349 ⟨trivial, a97348, trivial⟩

theorem a97350 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2433.g97350 ⟨trivial, a97349, trivial, trivial⟩

theorem a97351 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2433.g97351 ⟨trivial, trivial, trivial, trivial⟩

theorem a97352 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2433.g97352 ⟨trivial, a97351, trivial⟩

theorem a97353 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2433.g97353 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97354 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2433.g97354 ⟨a97353, a97352, a97350, trivial⟩

theorem a97355 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2433.g97355 ⟨trivial, a97354, trivial⟩

theorem a97356 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2433.g97356 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97357 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2433.g97357 ⟨trivial, a97356, trivial⟩

theorem a97358 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2433.g97358 ⟨trivial, a97357, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97359 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2433.g97359 ⟨a97358, a97355, trivial, trivial, trivial, a97347, trivial⟩

theorem a97360 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2434.g97360 ⟨a97359, a97346, a97340, trivial⟩

theorem a97361 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2434.g97361 ⟨trivial, trivial, trivial, trivial⟩

theorem a97362 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2434.g97362 ⟨trivial, a97361, trivial⟩

theorem a97363 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2434.g97363 ⟨a97362, trivial⟩

theorem a97364 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2434.g97364 ⟨trivial, trivial, trivial, trivial⟩

theorem a97365 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2434.g97365 ⟨trivial, trivial, trivial, trivial⟩

theorem a97366 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2434.g97366 ⟨trivial, a97365, trivial⟩

theorem a97367 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2434.g97367 ⟨trivial, a97366, a97364, trivial⟩

theorem a97368 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2434.g97368 ⟨a97367, a97363, a97360, trivial⟩

theorem a97369 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2434.g97369 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97370 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2434.g97370 ⟨a97369, trivial, trivial⟩

theorem a97371 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2434.g97371 ⟨trivial, trivial, a97370, trivial⟩

theorem a97372 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2434.g97372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97373 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2434.g97373 ⟨a97372, trivial, trivial⟩

theorem a97374 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2434.g97374 ⟨trivial, a97373, trivial⟩

theorem a97375 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2434.g97375 ⟨trivial, a97374, a97371, trivial, trivial⟩

theorem a97376 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2434.g97376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97377 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2434.g97377 ⟨trivial, a97376, trivial⟩

theorem a97378 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2434.g97378 ⟨trivial, a97377, trivial, trivial, trivial, trivial, trivial⟩

theorem a97379 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2434.g97379 ⟨a97378, trivial, trivial, trivial, trivial⟩

theorem a97380 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2434.g97380 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97381 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2434.g97381 ⟨a97380, trivial, a97379, trivial⟩

theorem a97382 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2434.g97382 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97383 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2434.g97383 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97384 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2434.g97384 ⟨trivial, trivial, a97383, trivial⟩

theorem a97385 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2434.g97385 ⟨trivial, a97384, trivial⟩

theorem a97386 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2434.g97386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97387 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2434.g97387 ⟨a97386, a97385, trivial, trivial, trivial, a97382, trivial⟩

theorem a97388 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2434.g97388 ⟨a97387, a97381, trivial⟩

theorem a97389 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2434.g97389 ⟨trivial, a97388, trivial⟩

theorem a97390 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2434.g97390 ⟨trivial, trivial, trivial⟩

theorem a97391 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2434.g97391 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97392 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2434.g97392 ⟨trivial, trivial, trivial, trivial⟩

theorem a97393 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2434.g97393 ⟨a97392, trivial⟩

theorem a97394 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2434.g97394 ⟨trivial, trivial, trivial, trivial⟩

theorem a97395 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2434.g97395 ⟨a97394, trivial⟩

theorem a97396 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2434.g97396 ⟨trivial, a97395, a97393, trivial, trivial⟩

theorem a97397 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2434.g97397 ⟨trivial, trivial, trivial, trivial⟩

theorem a97398 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2434.g97398 ⟨trivial, trivial, trivial, trivial⟩

theorem a97399 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2434.g97399 ⟨trivial, a97398, trivial⟩

theorem a97400 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2435.g97400 ⟨trivial, a97399, a97397, trivial⟩

theorem a97401 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2435.g97401 ⟨trivial, a97400, trivial⟩

theorem a97402 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2435.g97402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97403 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 18 Block2435.g97403 ⟨a97402, a97401, trivial, a97396, a97391, trivial, a97390, trivial⟩

theorem a97404 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2435.g97404 ⟨a97403, a97389, a97375, trivial, trivial⟩

theorem a97405 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2435.g97405 ⟨a97404, trivial, trivial⟩

theorem a97406 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2435.g97406 ⟨trivial, trivial, trivial, trivial⟩

theorem a97407 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2435.g97407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97408 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2435.g97408 ⟨a97407, trivial, a97406, trivial⟩

theorem a97409 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2435.g97409 ⟨trivial, trivial, trivial⟩

theorem a97410 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2435.g97410 ⟨trivial, a97409, trivial, trivial, trivial⟩

theorem a97411 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2435.g97411 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97412 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2435.g97412 ⟨a97411, a97410, trivial⟩

theorem a97413 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2435.g97413 ⟨trivial, a97412, trivial⟩

theorem a97414 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2435.g97414 ⟨trivial, a97413, trivial⟩

theorem a97415 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2435.g97415 ⟨trivial, a97414, trivial⟩

theorem a97416 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2435.g97416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97417 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2435.g97417 ⟨a97416, trivial, trivial, trivial, trivial⟩

theorem a97418 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2435.g97418 ⟨trivial, trivial, a97417, trivial⟩

theorem a97419 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2435.g97419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97420 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2435.g97420 ⟨a97419, a97418, trivial⟩

theorem a97421 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2435.g97421 ⟨trivial, a97420, trivial⟩

theorem a97422 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2435.g97422 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97423 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2435.g97423 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97424 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2435.g97424 ⟨trivial, a97423, trivial⟩

theorem a97425 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2435.g97425 ⟨trivial, a97424, trivial, trivial⟩

theorem a97426 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2435.g97426 ⟨trivial, a97425, trivial⟩

theorem a97427 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2435.g97427 ⟨trivial, a97426, trivial⟩

theorem a97428 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2435.g97428 ⟨trivial, a97427, trivial⟩

theorem a97429 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2435.g97429 ⟨trivial, trivial, trivial⟩

theorem a97430 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2435.g97430 ⟨trivial, a97429, trivial⟩

theorem a97431 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2435.g97431 ⟨trivial, a97430, trivial⟩

theorem a97432 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2435.g97432 ⟨trivial, trivial, trivial, trivial⟩

theorem a97433 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2435.g97433 ⟨trivial, a97432, trivial⟩

theorem a97434 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2435.g97434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97435 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2435.g97435 ⟨a97434, a97433, a97431, a97428, trivial, trivial, trivial, trivial, a97422, trivial⟩

theorem a97436 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2435.g97436 ⟨a97435, a97421, a97415, trivial, trivial, a97408, trivial⟩

theorem a97437 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2435.g97437 ⟨a97436, trivial, trivial⟩

theorem a97438 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2435.g97438 ⟨trivial, a97437, trivial⟩

theorem a97439 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2435.g97439 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
