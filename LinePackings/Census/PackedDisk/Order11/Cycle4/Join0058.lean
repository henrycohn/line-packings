module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0232
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0233
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0234
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0235
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0057

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a9280 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0232.g9280 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9281 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0232.g9281 ⟨trivial, trivial, a9280, trivial⟩

theorem a9282 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9282 ⟨trivial, a9281, trivial⟩

theorem a9283 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0232.g9283 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9284 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0232.g9284 ⟨a9283, a9282, a9279, trivial, trivial, trivial⟩

theorem a9285 : GoodAt (mkPar 11 4) tab11 [1, 4, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0232.g9285 ⟨trivial, trivial, trivial, trivial⟩

theorem a9286 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0232.g9286 ⟨trivial, trivial, a9285, trivial, trivial⟩

theorem a9287 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0232.g9287 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9288 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 5, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0232.g9288 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9289 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 5, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9289 ⟨trivial, a9288, trivial⟩

theorem a9290 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0232.g9290 ⟨trivial, a9289, trivial, trivial, trivial, trivial, trivial⟩

theorem a9291 : GoodAt (mkPar 11 4) tab11 [1, 5, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9291 ⟨trivial, a9290, trivial⟩

theorem a9292 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0232.g9292 ⟨trivial, a9291, a9287, trivial⟩

theorem a9293 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 6, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0232.g9293 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9294 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0232.g9294 ⟨trivial, trivial, a9293, trivial⟩

theorem a9295 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9295 ⟨trivial, a9294, trivial⟩

theorem a9296 : GoodAt (mkPar 11 4) tab11 [5, 0, 6, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0232.g9296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9297 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0232.g9297 ⟨a9296, a9295, trivial, trivial, trivial, trivial, trivial⟩

theorem a9298 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9298 ⟨trivial, a9297, trivial⟩

theorem a9299 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0232.g9299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9300 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0232.g9300 ⟨a9299, a9298, a9292, a9286, trivial, trivial, trivial, a9284, trivial⟩

theorem a9301 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0232.g9301 ⟨a9300, a9278, a9248, a9228, trivial, a9219, trivial⟩

theorem a9302 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0232.g9302 ⟨a9301, a9197, a9139, trivial⟩

theorem a9303 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0232.g9303 ⟨trivial, trivial, trivial, trivial⟩

theorem a9304 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0232.g9304 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9305 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9305 ⟨trivial, a9304, trivial⟩

theorem a9306 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9306 ⟨trivial, a9305, trivial⟩

theorem a9307 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9307 ⟨trivial, a9306, trivial⟩

theorem a9308 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0232.g9308 ⟨trivial, trivial, trivial, trivial⟩

theorem a9309 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 55 Block0232.g9309 ⟨trivial, trivial, a9308, trivial, trivial, trivial, trivial⟩

theorem a9310 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0232.g9310 ⟨a9309, a9307, a9303, trivial, trivial⟩

theorem a9311 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0232.g9311 ⟨trivial, trivial, trivial, trivial⟩

theorem a9312 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0232.g9312 ⟨trivial, a9311, trivial⟩

theorem a9313 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0232.g9313 ⟨trivial, a9312, trivial, trivial⟩

theorem a9314 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0232.g9314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9315 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0232.g9315 ⟨trivial, trivial, trivial, trivial⟩

theorem a9316 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0232.g9316 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9317 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0232.g9317 ⟨a9316, trivial⟩

theorem a9318 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 38 Block0232.g9318 ⟨trivial, a9317, a9315, trivial, trivial, a9314, trivial⟩

theorem a9319 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0232.g9319 ⟨a9318, a9313, a9310, trivial⟩

theorem a9320 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9320 ⟨trivial, a9319, trivial⟩

theorem a9321 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0233.g9321 ⟨a9320, a9302, trivial⟩

theorem a9322 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0233.g9322 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9323 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0233.g9323 ⟨trivial, trivial, trivial, a9322, trivial⟩

theorem a9324 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0233.g9324 ⟨trivial, trivial, trivial⟩

theorem a9325 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0233.g9325 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9326 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9326 ⟨trivial, a9325, trivial⟩

theorem a9327 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9327 ⟨trivial, a9326, trivial⟩

theorem a9328 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0233.g9328 ⟨trivial, a9327, trivial, a9324, trivial⟩

theorem a9329 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9329 ⟨trivial, a9328, trivial⟩

theorem a9330 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0233.g9330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9331 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0233.g9331 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9332 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0233.g9332 ⟨trivial, trivial, trivial, a9331, trivial, trivial⟩

theorem a9333 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0233.g9333 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9334 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0233.g9334 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9335 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0233.g9335 ⟨trivial, trivial, a9334, trivial⟩

theorem a9336 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9336 ⟨trivial, a9335, trivial⟩

theorem a9337 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0233.g9337 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9338 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 3 Block0233.g9338 ⟨a9337, a9336, a9333, a9332, a9330, trivial, trivial, trivial⟩

theorem a9339 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0233.g9339 ⟨a9338, a9329, a9323, trivial, trivial⟩

theorem a9340 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0233.g9340 ⟨trivial, trivial, trivial, trivial⟩

theorem a9341 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0233.g9341 ⟨trivial, trivial, trivial, trivial⟩

theorem a9342 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9342 ⟨trivial, a9341, trivial⟩

theorem a9343 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0233.g9343 ⟨trivial, a9342, trivial, a9340, trivial⟩

theorem a9344 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0233.g9344 ⟨trivial, trivial, a9343, trivial, trivial⟩

theorem a9345 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0233.g9345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9346 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0233.g9346 ⟨a9345, trivial, trivial, trivial, trivial⟩

theorem a9347 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0233.g9347 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9348 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0233.g9348 ⟨trivial, trivial, trivial, a9347, trivial, trivial⟩

theorem a9349 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0233.g9349 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9350 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0233.g9350 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9351 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9351 ⟨trivial, a9350, trivial⟩

theorem a9352 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0233.g9352 ⟨trivial, a9351, trivial, a9349, trivial⟩

theorem a9353 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0233.g9353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9354 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0233.g9354 ⟨trivial, trivial, a9353, trivial⟩

theorem a9355 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9355 ⟨trivial, a9354, trivial⟩

theorem a9356 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0233.g9356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9357 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0233.g9357 ⟨a9356, a9355, trivial, trivial, trivial, trivial⟩

theorem a9358 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0233.g9358 ⟨trivial, a9357, trivial⟩

theorem a9359 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0233.g9359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9360 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0234.g9360 ⟨a9359, a9358, a9352, a9348, trivial, trivial, a9346, trivial⟩

theorem a9361 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0234.g9361 ⟨a9360, a9344, a9339, trivial⟩

theorem a9362 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0234.g9362 ⟨trivial, trivial, trivial, trivial⟩

theorem a9363 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0234.g9363 ⟨trivial, trivial, a9362, trivial⟩

theorem a9364 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0234.g9364 ⟨trivial, trivial, trivial, trivial⟩

theorem a9365 : GoodAt (mkPar 11 4) tab11 [2, 3, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9365 ⟨trivial, a9364, trivial⟩

theorem a9366 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0234.g9366 ⟨trivial, a9365, a9363, trivial, trivial⟩

theorem a9367 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0234.g9367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9368 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0234.g9368 ⟨a9367, trivial, trivial, trivial⟩

theorem a9369 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0234.g9369 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9370 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0234.g9370 ⟨a9369, trivial, trivial, trivial⟩

theorem a9371 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9371 ⟨trivial, a9370, trivial⟩

theorem a9372 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0234.g9372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9373 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0234.g9373 ⟨a9372, a9371, a9368, trivial⟩

theorem a9374 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0234.g9374 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9375 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9375 ⟨trivial, a9374, trivial⟩

theorem a9376 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0234.g9376 ⟨a9375, trivial⟩

theorem a9377 : GoodAt (mkPar 11 4) tab11 [2, 4, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0234.g9377 ⟨trivial, trivial, trivial, trivial⟩

theorem a9378 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0234.g9378 ⟨a9377, a9376, a9373, trivial⟩

theorem a9379 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0234.g9379 ⟨trivial, trivial, trivial⟩

theorem a9380 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0234.g9380 ⟨trivial, a9379, trivial, trivial, trivial⟩

theorem a9381 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0234.g9381 ⟨trivial, trivial, trivial, a9380, trivial⟩

theorem a9382 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0234.g9382 ⟨trivial, trivial, trivial⟩

theorem a9383 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0234.g9383 ⟨trivial, trivial, a9382, trivial⟩

theorem a9384 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0234.g9384 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9385 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0234.g9385 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9386 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0234.g9386 ⟨a9385, a9384, trivial⟩

theorem a9387 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9387 ⟨trivial, a9386, trivial⟩

theorem a9388 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0234.g9388 ⟨trivial, a9387, a9383, trivial⟩

theorem a9389 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0234.g9389 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9390 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0234.g9390 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9391 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9391 ⟨trivial, a9390, trivial⟩

theorem a9392 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0234.g9392 ⟨trivial, a9391, trivial, trivial, trivial⟩

theorem a9393 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0234.g9393 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9394 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0234.g9394 ⟨trivial, trivial, a9393, trivial⟩

theorem a9395 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0234.g9395 ⟨trivial, a9394, trivial⟩

theorem a9396 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0234.g9396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9397 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 19 Block0234.g9397 ⟨a9396, a9395, trivial, a9392, a9389, trivial, trivial, trivial⟩

theorem a9398 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0234.g9398 ⟨a9397, a9388, a9381, trivial, trivial⟩

theorem a9399 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0234.g9399 ⟨trivial, trivial, trivial, trivial⟩

theorem a9400 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0235.g9400 ⟨trivial, trivial, a9399, trivial⟩

theorem a9401 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0235.g9401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9402 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0235.g9402 ⟨a9401, trivial, trivial, trivial⟩

theorem a9403 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9403 ⟨trivial, a9402, trivial⟩

theorem a9404 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0235.g9404 ⟨trivial, a9403, a9400, trivial, trivial⟩

theorem a9405 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0235.g9405 ⟨trivial, trivial, trivial⟩

theorem a9406 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0235.g9406 ⟨trivial, a9405, trivial, trivial⟩

theorem a9407 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0235.g9407 ⟨trivial, trivial, a9406, trivial⟩

theorem a9408 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 2, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0235.g9408 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9409 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0235.g9409 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9410 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0235.g9410 ⟨a9409, a9408, trivial⟩

theorem a9411 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9411 ⟨trivial, a9410, trivial⟩

theorem a9412 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9412 ⟨trivial, a9411, trivial⟩

theorem a9413 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0235.g9413 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9414 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0235.g9414 ⟨a9413, trivial, trivial⟩

theorem a9415 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9415 ⟨trivial, a9414, trivial⟩

theorem a9416 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0235.g9416 ⟨trivial, a9415, a9412, trivial, trivial⟩

theorem a9417 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0235.g9417 ⟨trivial, trivial, trivial, trivial⟩

theorem a9418 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0235.g9418 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9419 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 3, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0235.g9419 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9420 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9420 ⟨trivial, a9419, trivial⟩

theorem a9421 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9421 ⟨trivial, a9420, trivial⟩

theorem a9422 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0235.g9422 ⟨trivial, trivial, a9421, trivial, trivial⟩

theorem a9423 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0235.g9423 ⟨trivial, trivial, trivial, trivial⟩

theorem a9424 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9424 ⟨trivial, a9423, trivial⟩

theorem a9425 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0235.g9425 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9426 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0235.g9426 ⟨a9425, a9424, trivial, a9422, a9418, trivial, trivial, a9417, trivial⟩

theorem a9427 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0235.g9427 ⟨a9426, a9416, a9407, trivial, trivial⟩

theorem a9428 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9428 ⟨trivial, a9427, trivial⟩

theorem a9429 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0235.g9429 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9430 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0235.g9430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9431 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0235.g9431 ⟨a9430, a9429, trivial, trivial, trivial⟩

theorem a9432 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0235.g9432 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9433 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0235.g9433 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9434 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0235.g9434 ⟨trivial, trivial, a9433, trivial⟩

theorem a9435 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0235.g9435 ⟨trivial, trivial, trivial, trivial⟩

theorem a9436 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9436 ⟨trivial, a9435, trivial⟩

theorem a9437 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0235.g9437 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9438 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0235.g9438 ⟨a9437, a9436, trivial, trivial, trivial, trivial⟩

theorem a9439 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0235.g9439 ⟨trivial, a9438, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
