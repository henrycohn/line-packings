module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0232
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0233
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0234
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0235
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0057

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a9280 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0232.g9280 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9281 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0232.g9281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9282 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 78 Block0232.g9282 ⟨a9281, trivial, a9280, a9279, trivial, trivial, trivial, a9278, trivial⟩

theorem a9283 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0232.g9283 ⟨a9282, a9276, trivial, trivial⟩

theorem a9284 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9284 ⟨trivial, a9283, trivial⟩

theorem a9285 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0232.g9285 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9286 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9286 ⟨trivial, a9285, trivial⟩

theorem a9287 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0232.g9287 ⟨trivial, a9286, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9288 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0232.g9288 ⟨a9287, a9284, a9274, trivial, trivial⟩

theorem a9289 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0232.g9289 ⟨trivial, trivial, trivial, trivial⟩

theorem a9290 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9290 ⟨trivial, a9289, trivial⟩

theorem a9291 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0232.g9291 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9292 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0232.g9292 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a9291, trivial⟩

theorem a9293 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0232.g9293 ⟨a9292, trivial, a9290, trivial, trivial⟩

theorem a9294 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9294 ⟨trivial, a9293, trivial⟩

theorem a9295 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0232.g9295 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9296 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9296 ⟨trivial, a9295, trivial⟩

theorem a9297 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0232.g9297 ⟨trivial, a9296, trivial, trivial, trivial, trivial, trivial⟩

theorem a9298 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0232.g9298 ⟨a9297, a9294, trivial, trivial, trivial⟩

theorem a9299 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9299 ⟨trivial, a9298, trivial⟩

theorem a9300 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0232.g9300 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9301 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9301 ⟨trivial, a9300, trivial⟩

theorem a9302 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0232.g9302 ⟨trivial, a9301, trivial, trivial, trivial, trivial⟩

theorem a9303 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0232.g9303 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9304 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9304 ⟨trivial, a9303, trivial⟩

theorem a9305 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0232.g9305 ⟨trivial, a9304, trivial, trivial, trivial, trivial⟩

theorem a9306 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9306 ⟨trivial, a9305, trivial⟩

theorem a9307 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0232.g9307 ⟨trivial, a9306, trivial, trivial, trivial, trivial, a9302, trivial⟩

theorem a9308 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0232.g9308 ⟨a9307, a9299, trivial, trivial, a9288, trivial⟩

theorem a9309 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0232.g9309 ⟨a9308, a9269, trivial⟩

theorem a9310 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0232.g9310 ⟨a9309, trivial⟩

theorem a9311 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0232.g9311 ⟨a9310, a9146, trivial⟩

theorem a9312 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0232.g9312 ⟨a9311, trivial⟩

theorem a9313 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0232.g9313 ⟨a9312, trivial⟩

theorem a9314 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0232.g9314 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9315 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0232.g9315 ⟨a9314, trivial, trivial⟩

theorem a9316 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0232.g9316 ⟨trivial, trivial, trivial, trivial, a9315, trivial⟩

theorem a9317 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0232.g9317 ⟨a9316, trivial, trivial⟩

theorem a9318 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0232.g9318 ⟨trivial, trivial, a9317, trivial⟩

theorem a9319 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0232.g9319 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9320 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0233.g9320 ⟨a9319, trivial, trivial⟩

theorem a9321 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0233.g9321 ⟨trivial, trivial, a9320, trivial⟩

theorem a9322 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0233.g9322 ⟨trivial, trivial, trivial, trivial⟩

theorem a9323 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9323 ⟨trivial, a9322, trivial⟩

theorem a9324 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9324 ⟨trivial, a9323, trivial⟩

theorem a9325 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0233.g9325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9326 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0233.g9326 ⟨a9325, a9324, trivial, trivial, trivial, a9321, trivial⟩

theorem a9327 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0233.g9327 ⟨a9326, trivial, trivial⟩

theorem a9328 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9328 ⟨trivial, a9327, trivial⟩

theorem a9329 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0233.g9329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9330 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0233.g9330 ⟨a9329, trivial, trivial⟩

theorem a9331 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0233.g9331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9332 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0233.g9332 ⟨a9331, trivial, trivial, trivial⟩

theorem a9333 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9333 ⟨trivial, a9332, trivial⟩

theorem a9334 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0233.g9334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9335 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0233.g9335 ⟨a9334, a9333, trivial, trivial, trivial, a9330, trivial⟩

theorem a9336 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0233.g9336 ⟨a9335, a9328, trivial, trivial⟩

theorem a9337 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0233.g9337 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9338 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0233.g9338 ⟨trivial, trivial, trivial, trivial, a9337, trivial⟩

theorem a9339 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0233.g9339 ⟨a9338, a9336, trivial⟩

theorem a9340 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9340 ⟨trivial, a9339, trivial⟩

theorem a9341 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0233.g9341 ⟨trivial, trivial, trivial, trivial⟩

theorem a9342 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0233.g9342 ⟨trivial, trivial, trivial, a9341, trivial⟩

theorem a9343 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0233.g9343 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9344 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0233.g9344 ⟨a9343, trivial, trivial⟩

theorem a9345 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9345 ⟨trivial, a9344, trivial⟩

theorem a9346 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0233.g9346 ⟨trivial, a9345, trivial, trivial, trivial⟩

theorem a9347 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0233.g9347 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9348 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9348 ⟨trivial, a9347, trivial⟩

theorem a9349 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0233.g9349 ⟨trivial, a9348, a9346, trivial⟩

theorem a9350 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9350 ⟨trivial, a9349, trivial⟩

theorem a9351 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0233.g9351 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9352 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9352 ⟨trivial, a9351, trivial⟩

theorem a9353 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0233.g9353 ⟨trivial, a9352, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9354 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0233.g9354 ⟨a9353, a9350, trivial, trivial, trivial, trivial, trivial, a9342, trivial⟩

theorem a9355 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0233.g9355 ⟨a9354, a9340, trivial, trivial, a9318, trivial⟩

theorem a9356 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0233.g9356 ⟨a9355, trivial, trivial⟩

theorem a9357 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0233.g9357 ⟨trivial, trivial, trivial, trivial⟩

theorem a9358 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0233.g9358 ⟨trivial, trivial, a9357, trivial⟩

theorem a9359 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0233.g9359 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9360 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9360 ⟨trivial, a9359, trivial⟩

theorem a9361 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9361 ⟨trivial, a9360, trivial⟩

theorem a9362 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0234.g9362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9363 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0234.g9363 ⟨a9362, a9361, trivial, trivial, trivial, trivial, a9358, trivial⟩

theorem a9364 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0234.g9364 ⟨a9363, trivial, trivial⟩

theorem a9365 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0234.g9365 ⟨trivial, trivial, trivial, trivial⟩

theorem a9366 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9366 ⟨trivial, a9365, trivial⟩

theorem a9367 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9367 ⟨trivial, a9366, trivial⟩

theorem a9368 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0234.g9368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9369 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0234.g9369 ⟨a9368, a9367, trivial, trivial⟩

theorem a9370 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9370 ⟨trivial, a9369, trivial⟩

theorem a9371 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9371 ⟨trivial, a9370, trivial⟩

theorem a9372 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0234.g9372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9373 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0234.g9373 ⟨a9372, trivial, trivial⟩

theorem a9374 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9374 ⟨trivial, a9373, trivial⟩

theorem a9375 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0234.g9375 ⟨trivial, trivial, trivial, trivial⟩

theorem a9376 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0234.g9376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9377 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9377 ⟨trivial, a9376, trivial⟩

theorem a9378 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9378 ⟨trivial, a9377, trivial⟩

theorem a9379 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 222 Block0234.g9379 ⟨trivial, trivial, a9378, trivial, trivial, trivial, trivial, a9375, trivial⟩

theorem a9380 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0234.g9380 ⟨a9379, a9374, a9371, trivial, trivial, a9364, trivial⟩

theorem a9381 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0234.g9381 ⟨a9380, trivial, trivial⟩

theorem a9382 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0234.g9382 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9383 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0234.g9383 ⟨a9382, trivial, trivial⟩

theorem a9384 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9384 ⟨trivial, a9383, trivial⟩

theorem a9385 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0234.g9385 ⟨trivial, a9384, trivial, trivial⟩

theorem a9386 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0234.g9386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9387 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0234.g9387 ⟨a9386, trivial, trivial, trivial, a9385, trivial⟩

theorem a9388 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0234.g9388 ⟨a9387, a9381, trivial⟩

theorem a9389 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9389 ⟨trivial, a9388, trivial⟩

theorem a9390 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0234.g9390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9391 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0234.g9391 ⟨a9390, trivial, trivial⟩

theorem a9392 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0234.g9392 ⟨trivial, trivial, a9391, trivial⟩

theorem a9393 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0234.g9393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9394 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0234.g9394 ⟨a9393, trivial, trivial⟩

theorem a9395 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9395 ⟨trivial, a9394, trivial⟩

theorem a9396 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0234.g9396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9397 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0234.g9397 ⟨a9396, a9395, trivial, trivial⟩

theorem a9398 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0234.g9398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9399 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0234.g9399 ⟨a9398, trivial, a9397, trivial⟩

theorem a9400 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9400 ⟨trivial, a9399, trivial⟩

theorem a9401 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0235.g9401 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9402 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9402 ⟨trivial, a9401, trivial⟩

theorem a9403 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0235.g9403 ⟨trivial, a9402, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9404 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0235.g9404 ⟨a9403, a9400, trivial, trivial, trivial, a9392, trivial⟩

theorem a9405 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0235.g9405 ⟨a9404, a9389, trivial, trivial⟩

theorem a9406 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0235.g9406 ⟨trivial, trivial, trivial⟩

theorem a9407 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9407 ⟨trivial, a9406, trivial⟩

theorem a9408 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0235.g9408 ⟨a9407, trivial⟩

theorem a9409 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0235.g9409 ⟨trivial, trivial, trivial⟩

theorem a9410 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0235.g9410 ⟨trivial, trivial, trivial⟩

theorem a9411 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9411 ⟨trivial, a9410, trivial⟩

theorem a9412 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0235.g9412 ⟨trivial, a9411, a9409, trivial⟩

theorem a9413 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0235.g9413 ⟨a9412, a9408, trivial⟩

theorem a9414 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0235.g9414 ⟨trivial, trivial, trivial⟩

theorem a9415 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0235.g9415 ⟨trivial, trivial, trivial⟩

theorem a9416 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0235.g9416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9417 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0235.g9417 ⟨a9416, trivial, a9415, trivial⟩

theorem a9418 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0235.g9418 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9419 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0235.g9419 ⟨trivial, trivial, trivial, trivial, trivial, a9418, trivial⟩

theorem a9420 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0235.g9420 ⟨a9419, trivial, trivial, trivial, trivial, a9417, trivial⟩

theorem a9421 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0235.g9421 ⟨a9420, a9414, trivial, trivial⟩

theorem a9422 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0235.g9422 ⟨trivial, trivial, trivial⟩

theorem a9423 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0235.g9423 ⟨trivial, trivial, trivial⟩

theorem a9424 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0235.g9424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9425 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0235.g9425 ⟨a9424, trivial, a9423, trivial⟩

theorem a9426 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0235.g9426 ⟨trivial, trivial, trivial⟩

theorem a9427 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9427 ⟨trivial, a9426, trivial⟩

theorem a9428 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0235.g9428 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9429 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0235.g9429 ⟨trivial, trivial, trivial, trivial, trivial, a9428, trivial⟩

theorem a9430 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0235.g9430 ⟨a9429, a9427, trivial, trivial, trivial, a9425, trivial⟩

theorem a9431 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0235.g9431 ⟨a9430, a9422, trivial, trivial⟩

theorem a9432 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9432 ⟨trivial, a9431, trivial⟩

theorem a9433 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0235.g9433 ⟨trivial, trivial, trivial, trivial⟩

theorem a9434 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0235.g9434 ⟨a9433, a9432, a9421, trivial⟩

theorem a9435 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0235.g9435 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9436 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0235.g9436 ⟨trivial, trivial, a9435, trivial⟩

theorem a9437 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0235.g9437 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9438 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0235.g9438 ⟨trivial, trivial, trivial, trivial, a9437, trivial⟩

theorem a9439 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9439 ⟨trivial, a9438, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
