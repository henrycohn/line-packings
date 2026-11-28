module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0232
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0233
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0234
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0235
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0057

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a9280 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0232.g9280 ⟨a9279, a9260, trivial, trivial⟩

theorem a9281 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0232.g9281 ⟨trivial, trivial, trivial, trivial⟩

theorem a9282 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0232.g9282 ⟨trivial, a9281, trivial⟩

theorem a9283 : GoodAt (mkPar 10 4) tab10 [2, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0232.g9283 ⟨a9282, a9280, trivial⟩

theorem a9284 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0232.g9284 ⟨trivial, trivial, trivial, trivial⟩

theorem a9285 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0232.g9285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9286 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0232.g9286 ⟨a9285, a9284, trivial, trivial⟩

theorem a9287 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0232.g9287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9288 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0232.g9288 ⟨a9287, trivial, a9286, trivial⟩

theorem a9289 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0232.g9289 ⟨trivial, a9288, trivial⟩

theorem a9290 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0232.g9290 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9291 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0232.g9291 ⟨trivial, trivial, trivial, a9290, trivial⟩

theorem a9292 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0232.g9292 ⟨trivial, a9291, trivial⟩

theorem a9293 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0232.g9293 ⟨trivial, a9292, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9294 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0232.g9294 ⟨a9293, a9289, trivial, trivial, trivial⟩

theorem a9295 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0232.g9295 ⟨trivial, trivial, trivial, trivial⟩

theorem a9296 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0232.g9296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9297 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0232.g9297 ⟨a9296, trivial, trivial, trivial, trivial⟩

theorem a9298 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0232.g9298 ⟨trivial, trivial, trivial, trivial⟩

theorem a9299 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0232.g9299 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9300 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0232.g9300 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a9299, trivial⟩

theorem a9301 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 4 Block0232.g9301 ⟨a9300, trivial, a9298, a9297, trivial⟩

theorem a9302 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0232.g9302 ⟨trivial, a9301, trivial⟩

theorem a9303 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0232.g9303 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9304 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0232.g9304 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9305 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0232.g9305 ⟨trivial, trivial, trivial, trivial, a9304, trivial⟩

theorem a9306 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0232.g9306 ⟨trivial, a9305, trivial⟩

theorem a9307 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0232.g9307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9308 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0232.g9308 ⟨a9307, a9306, trivial, trivial, trivial, trivial, a9303, trivial⟩

theorem a9309 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0232.g9309 ⟨a9308, a9302, a9295, trivial, trivial⟩

theorem a9310 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0232.g9310 ⟨trivial, a9309, trivial⟩

theorem a9311 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0232.g9311 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9312 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0232.g9312 ⟨trivial, trivial, trivial, a9311, trivial⟩

theorem a9313 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0232.g9313 ⟨trivial, a9312, trivial⟩

theorem a9314 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0232.g9314 ⟨trivial, a9313, trivial, trivial, trivial, trivial⟩

theorem a9315 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 3, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0232.g9315 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9316 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 3, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0232.g9316 ⟨trivial, trivial, trivial, trivial, a9315, trivial⟩

theorem a9317 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 3, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0232.g9317 ⟨trivial, a9316, trivial⟩

theorem a9318 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0232.g9318 ⟨trivial, a9317, trivial, trivial, trivial, trivial⟩

theorem a9319 : GoodAt (mkPar 10 4) tab10 [2, 3, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0232.g9319 ⟨a9318, trivial⟩

theorem a9320 : GoodAt (mkPar 10 4) tab10 [3, 3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0233.g9320 ⟨trivial, a9319, trivial, a9314, trivial⟩

theorem a9321 : GoodAt (mkPar 10 4) tab10 [3, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0233.g9321 ⟨a9320, a9310, trivial, a9294, trivial⟩

theorem a9322 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0233.g9322 ⟨a9321, a9283, trivial, a9244, trivial⟩

theorem a9323 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0233.g9323 ⟨a9322, trivial, a9202, trivial⟩

theorem a9324 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0233.g9324 ⟨a9323, a9139, trivial⟩

theorem a9325 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0233.g9325 ⟨trivial, trivial, trivial, trivial⟩

theorem a9326 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0233.g9326 ⟨trivial, a9325, trivial⟩

theorem a9327 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0233.g9327 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9328 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0233.g9328 ⟨a9327, a9326, trivial, trivial⟩

theorem a9329 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0233.g9329 ⟨a9328, trivial, trivial⟩

theorem a9330 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0233.g9330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9331 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0233.g9331 ⟨a9330, trivial, trivial, trivial, trivial⟩

theorem a9332 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0233.g9332 ⟨trivial, a9331, trivial⟩

theorem a9333 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0233.g9333 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9334 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0233.g9334 ⟨a9333, a9332, trivial, trivial, trivial⟩

theorem a9335 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0233.g9335 ⟨a9334, a9329, trivial⟩

theorem a9336 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0233.g9336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9337 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0233.g9337 ⟨a9336, trivial, trivial, trivial, trivial⟩

theorem a9338 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0233.g9338 ⟨a9337, a9335, trivial⟩

theorem a9339 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0233.g9339 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9340 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0233.g9340 ⟨a9339, trivial, trivial⟩

theorem a9341 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0233.g9341 ⟨trivial, trivial, a9340, trivial⟩

theorem a9342 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0233.g9342 ⟨trivial, trivial, trivial, trivial⟩

theorem a9343 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0233.g9343 ⟨trivial, a9342, trivial⟩

theorem a9344 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0233.g9344 ⟨trivial, a9343, trivial, trivial⟩

theorem a9345 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0233.g9345 ⟨trivial, a9344, trivial⟩

theorem a9346 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0233.g9346 ⟨trivial, a9345, trivial⟩

theorem a9347 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0233.g9347 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9348 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0233.g9348 ⟨trivial, trivial, trivial, trivial⟩

theorem a9349 : GoodAt (mkPar 10 4) tab10 [6, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0233.g9349 ⟨trivial, a9348, trivial⟩

theorem a9350 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0233.g9350 ⟨trivial, a9349, trivial, trivial, trivial, trivial, trivial, a9347, trivial⟩

theorem a9351 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0233.g9351 ⟨a9350, a9346, trivial, trivial, a9341, trivial⟩

theorem a9352 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0233.g9352 ⟨a9351, a9338, trivial⟩

theorem a9353 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0233.g9353 ⟨trivial, trivial, trivial, trivial⟩

theorem a9354 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0233.g9354 ⟨a9353, trivial, trivial⟩

theorem a9355 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0233.g9355 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9356 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0233.g9356 ⟨trivial, a9355, trivial⟩

theorem a9357 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0233.g9357 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9358 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0233.g9358 ⟨a9357, a9356, trivial, trivial, trivial⟩

theorem a9359 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0233.g9359 ⟨a9358, a9354, trivial⟩

theorem a9360 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0234.g9360 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9361 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0234.g9361 ⟨a9360, trivial, trivial⟩

theorem a9362 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0234.g9362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9363 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0234.g9363 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9364 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0234.g9364 ⟨trivial, a9363, trivial⟩

theorem a9365 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0234.g9365 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9366 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0234.g9366 ⟨a9365, a9364, a9362, trivial⟩

theorem a9367 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0234.g9367 ⟨trivial, a9366, trivial⟩

theorem a9368 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0234.g9368 ⟨trivial, trivial, trivial, trivial⟩

theorem a9369 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0234.g9369 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9370 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0234.g9370 ⟨trivial, a9369, trivial⟩

theorem a9371 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0234.g9371 ⟨trivial, a9370, trivial, trivial, trivial, a9368, trivial⟩

theorem a9372 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0234.g9372 ⟨a9371, a9367, trivial, trivial, a9361, trivial⟩

theorem a9373 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0234.g9373 ⟨a9372, a9359, trivial⟩

theorem a9374 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0234.g9374 ⟨trivial, trivial, trivial⟩

theorem a9375 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0234.g9375 ⟨trivial, trivial, trivial⟩

theorem a9376 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0234.g9376 ⟨trivial, a9375, trivial⟩

theorem a9377 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0234.g9377 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9378 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0234.g9378 ⟨a9377, a9376, a9374, trivial⟩

theorem a9379 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0234.g9379 ⟨trivial, trivial, trivial, trivial⟩

theorem a9380 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0234.g9380 ⟨trivial, trivial, trivial, trivial⟩

theorem a9381 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0234.g9381 ⟨trivial, a9380, trivial⟩

theorem a9382 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0234.g9382 ⟨trivial, a9381, a9379, trivial⟩

theorem a9383 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0234.g9383 ⟨trivial, a9382, trivial⟩

theorem a9384 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0234.g9384 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9385 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0234.g9385 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9386 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0234.g9386 ⟨trivial, a9385, trivial⟩

theorem a9387 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0234.g9387 ⟨trivial, a9386, trivial, trivial, trivial, trivial, a9384, trivial⟩

theorem a9388 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0234.g9388 ⟨a9387, a9383, trivial, trivial, a9378, trivial⟩

theorem a9389 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0234.g9389 ⟨a9388, a9373, trivial⟩

theorem a9390 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0234.g9390 ⟨trivial, trivial, trivial⟩

theorem a9391 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0234.g9391 ⟨a9390, a9389, trivial⟩

theorem a9392 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0234.g9392 ⟨trivial, trivial, trivial, trivial⟩

theorem a9393 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0234.g9393 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9394 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0234.g9394 ⟨a9393, a9392, trivial⟩

theorem a9395 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0234.g9395 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9396 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0234.g9396 ⟨a9395, a9394, trivial⟩

theorem a9397 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0234.g9397 ⟨trivial, trivial, trivial⟩

theorem a9398 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0234.g9398 ⟨trivial, a9397, trivial⟩

theorem a9399 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0234.g9399 ⟨trivial, a9398, trivial⟩

theorem a9400 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0235.g9400 ⟨trivial, trivial, trivial, trivial⟩

theorem a9401 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0235.g9401 ⟨trivial, a9400, trivial⟩

theorem a9402 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0235.g9402 ⟨trivial, a9401, trivial, trivial, trivial, trivial, trivial⟩

theorem a9403 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0235.g9403 ⟨a9402, a9399, a9396, trivial⟩

theorem a9404 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0235.g9404 ⟨trivial, trivial, trivial, trivial⟩

theorem a9405 : GoodAt (mkPar 10 4) tab10 [1, 2, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0235.g9405 ⟨trivial, a9404, trivial⟩

theorem a9406 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0235.g9406 ⟨trivial, a9405, trivial, trivial⟩

theorem a9407 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0235.g9407 ⟨trivial, trivial, trivial, trivial⟩

theorem a9408 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0235.g9408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9409 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0235.g9409 ⟨a9408, trivial, trivial, trivial⟩

theorem a9410 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0235.g9410 ⟨trivial, a9409, trivial⟩

theorem a9411 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0235.g9411 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9412 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0235.g9412 ⟨trivial, a9411, trivial⟩

theorem a9413 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0235.g9413 ⟨trivial, a9412, trivial, trivial, trivial, trivial, trivial⟩

theorem a9414 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0235.g9414 ⟨a9413, a9410, a9407, trivial⟩

theorem a9415 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0235.g9415 ⟨trivial, trivial, trivial, trivial⟩

theorem a9416 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0235.g9416 ⟨trivial, a9415, trivial⟩

theorem a9417 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0235.g9417 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9418 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0235.g9418 ⟨a9417, a9416, trivial, trivial⟩

theorem a9419 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0235.g9419 ⟨trivial, a9418, trivial⟩

theorem a9420 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0235.g9420 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9421 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0235.g9421 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9422 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0235.g9422 ⟨trivial, a9421, trivial⟩

theorem a9423 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0235.g9423 ⟨trivial, a9422, trivial, trivial, trivial, a9420, trivial⟩

theorem a9424 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0235.g9424 ⟨a9423, a9419, a9414, trivial⟩

theorem a9425 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0235.g9425 ⟨trivial, a9424, trivial⟩

theorem a9426 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0235.g9426 ⟨trivial, trivial, trivial, trivial⟩

theorem a9427 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0235.g9427 ⟨trivial, trivial, trivial, trivial⟩

theorem a9428 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0235.g9428 ⟨trivial, a9427, trivial⟩

theorem a9429 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0235.g9429 ⟨trivial, a9428, trivial, a9426, trivial⟩

theorem a9430 : GoodAt (mkPar 10 4) tab10 [2, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0235.g9430 ⟨trivial, trivial, trivial, trivial⟩

theorem a9431 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0235.g9431 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9432 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0235.g9432 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9433 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0235.g9433 ⟨trivial, a9432, trivial⟩

theorem a9434 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0235.g9434 ⟨trivial, a9433, trivial, a9431, trivial⟩

theorem a9435 : GoodAt (mkPar 10 4) tab10 [4, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0235.g9435 ⟨trivial, a9434, trivial⟩

theorem a9436 : GoodAt (mkPar 10 4) tab10 [5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0235.g9436 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9437 : GoodAt (mkPar 10 4) tab10 [5, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 10 Block0235.g9437 ⟨a9436, a9435, trivial, a9430, trivial, a9429, trivial⟩

theorem a9438 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 10 Block0235.g9438 ⟨a9437, a9425, trivial, a9406, trivial, a9403, trivial⟩

theorem a9439 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0235.g9439 ⟨a9438, a9391, trivial, a9352, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
