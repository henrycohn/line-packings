module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0132
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0133
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0134
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0135
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0019
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0024
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0027
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0030
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0031
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0032

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a5280 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0132.g5280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5281 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0132.g5281 ⟨a5280, a5279, trivial, trivial, trivial, trivial, a5274, trivial⟩

theorem a5282 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0132.g5282 ⟨a5281, a5272, a5252, a5249, trivial⟩

theorem a5283 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0132.g5283 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5284 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0132.g5284 ⟨a5283, trivial⟩

theorem a5285 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0132.g5285 ⟨a5284, trivial⟩

theorem a5286 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 4, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0132.g5286 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5287 : GoodAt (mkPar 11 4) tab11 [1, 1, 4, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0132.g5287 ⟨a5286, trivial⟩

theorem a5288 : GoodAt (mkPar 11 4) tab11 [1, 4, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0132.g5288 ⟨trivial, a5287, trivial, trivial⟩

theorem a5289 : GoodAt (mkPar 11 4) tab11 [4, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0132.g5289 ⟨a5288, a5285, trivial⟩

theorem a5290 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0132.g5290 ⟨trivial, trivial, trivial, trivial⟩

theorem a5291 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0132.g5291 ⟨trivial, trivial, trivial⟩

theorem a5292 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0132.g5292 ⟨trivial, a5291, a5290, trivial⟩

theorem a5293 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0132.g5293 ⟨trivial, trivial, trivial, trivial⟩

theorem a5294 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0132.g5294 ⟨a5293, trivial, trivial⟩

theorem a5295 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0132.g5295 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5296 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0132.g5296 ⟨trivial, trivial, trivial, trivial⟩

theorem a5297 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0132.g5297 ⟨trivial, trivial, a5296, trivial⟩

theorem a5298 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0132.g5298 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5299 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0132.g5299 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5300 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5300 ⟨trivial, a5299, trivial⟩

theorem a5301 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0132.g5301 ⟨trivial, a5300, trivial, a5298, trivial⟩

theorem a5302 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5302 ⟨trivial, a5301, trivial⟩

theorem a5303 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0132.g5303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5304 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 7 Block0132.g5304 ⟨a5303, a5302, a5297, a5295, trivial, trivial, trivial, trivial⟩

theorem a5305 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0132.g5305 ⟨a5304, a5294, a5292, trivial, trivial⟩

theorem a5306 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0132.g5306 ⟨trivial, trivial, trivial, trivial⟩

theorem a5307 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0132.g5307 ⟨trivial, trivial, a5306, trivial, trivial⟩

theorem a5308 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0132.g5308 ⟨trivial, trivial, trivial, trivial⟩

theorem a5309 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0132.g5309 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5310 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0132.g5310 ⟨a5309, a5308, trivial, trivial⟩

theorem a5311 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0132.g5311 ⟨trivial, trivial, a5310, trivial⟩

theorem a5312 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0132.g5312 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5313 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0132.g5313 ⟨trivial, trivial, trivial, trivial⟩

theorem a5314 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0132.g5314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5315 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0132.g5315 ⟨a5314, a5313, trivial⟩

theorem a5316 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 2, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0132.g5316 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5317 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0132.g5317 ⟨a5316, trivial, trivial, trivial, trivial⟩

theorem a5318 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0132.g5318 ⟨trivial, trivial, trivial, trivial⟩

theorem a5319 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5319 ⟨trivial, a5318, trivial⟩

theorem a5320 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5320 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5321 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0133.g5321 ⟨trivial, trivial, trivial, trivial, trivial, a5320, trivial⟩

theorem a5322 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0133.g5322 ⟨a5321, a5319, a5317, trivial⟩

theorem a5323 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5323 ⟨trivial, a5322, trivial⟩

theorem a5324 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0133.g5324 ⟨trivial, trivial, trivial, trivial⟩

theorem a5325 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0133.g5325 ⟨a5324, a5323, a5315, trivial⟩

theorem a5326 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5326 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5327 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0133.g5327 ⟨trivial, trivial, a5326, trivial⟩

theorem a5328 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5328 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5329 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 5, 3, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5329 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5330 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 3, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0133.g5330 ⟨trivial, trivial, trivial, a5329, trivial⟩

theorem a5331 : GoodAt (mkPar 11 4) tab11 [1, 5, 3, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5331 ⟨trivial, a5330, trivial⟩

theorem a5332 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0133.g5332 ⟨trivial, a5331, trivial, trivial⟩

theorem a5333 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5333 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5334 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0133.g5334 ⟨trivial, trivial, trivial, a5333, trivial⟩

theorem a5335 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5335 ⟨trivial, a5334, trivial⟩

theorem a5336 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0133.g5336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5337 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0133.g5337 ⟨a5336, a5335, a5332, a5328, trivial, trivial, trivial, a5327, trivial⟩

theorem a5338 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0133.g5338 ⟨a5337, a5325, a5312, trivial, trivial⟩

theorem a5339 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5339 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5340 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5340 ⟨trivial, a5339, trivial⟩

theorem a5341 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0133.g5341 ⟨a5340, a5338, trivial⟩

theorem a5342 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5342 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5343 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0133.g5343 ⟨trivial, trivial, a5342, trivial, trivial⟩

theorem a5344 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0133.g5344 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5345 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0133.g5345 ⟨a5344, a5343, trivial, trivial, trivial⟩

theorem a5346 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5346 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5347 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0133.g5347 ⟨trivial, trivial, a5346, trivial⟩

theorem a5348 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5348 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5349 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5349 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5350 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0133.g5350 ⟨trivial, trivial, a5349, trivial⟩

theorem a5351 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5351 ⟨trivial, a5350, trivial⟩

theorem a5352 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0133.g5352 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5353 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0133.g5353 ⟨a5352, a5351, a5348, trivial, trivial, trivial⟩

theorem a5354 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5354 ⟨trivial, a5353, trivial⟩

theorem a5355 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0133.g5355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5356 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0133.g5356 ⟨a5355, a5354, a5347, trivial, trivial, trivial, a5345, trivial⟩

theorem a5357 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 0 Block0133.g5357 ⟨a5356, a5341, a5311, a5307, a5305, trivial⟩

theorem a5358 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5359 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5359 ⟨trivial, a5358, trivial⟩

theorem a5360 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0134.g5360 ⟨trivial, a5359, trivial, trivial, trivial, trivial⟩

theorem a5361 : GoodAt (mkPar 11 4) tab11 [1, 5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5361 ⟨trivial, a5360, trivial⟩

theorem a5362 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0134.g5362 ⟨a5361, a5357, trivial⟩

theorem a5363 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0134.g5363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5364 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0134.g5364 ⟨a5363, trivial, trivial, trivial, trivial⟩

theorem a5365 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 3, 0, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0134.g5365 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5366 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0134.g5366 ⟨trivial, trivial, a5365, trivial⟩

theorem a5367 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5367 ⟨trivial, a5366, trivial⟩

theorem a5368 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0134.g5368 ⟨trivial, a5367, trivial, trivial⟩

theorem a5369 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0134.g5369 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5370 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0134.g5370 ⟨a5369, a5368, trivial, trivial, trivial⟩

theorem a5371 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5371 ⟨trivial, a5370, trivial⟩

theorem a5372 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0134.g5372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5373 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0134.g5373 ⟨a5372, a5371, trivial, trivial, a5364, trivial⟩

theorem a5374 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0134.g5374 ⟨trivial, trivial, trivial, trivial⟩

theorem a5375 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0134.g5375 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5376 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 11 Block0134.g5376 ⟨a5375, trivial, a5374, trivial, trivial, trivial⟩

theorem a5377 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0134.g5377 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5378 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0134.g5378 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5379 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0134.g5379 ⟨trivial, trivial, a5378, trivial⟩

theorem a5380 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0134.g5380 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5381 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0134.g5381 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5382 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0134.g5382 ⟨trivial, trivial, trivial, a5381, trivial⟩

theorem a5383 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5383 ⟨trivial, a5382, trivial⟩

theorem a5384 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0134.g5384 ⟨trivial, a5383, trivial, trivial⟩

theorem a5385 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0134.g5385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5386 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0134.g5386 ⟨a5385, a5384, a5380, trivial, trivial, trivial⟩

theorem a5387 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5387 ⟨trivial, a5386, trivial⟩

theorem a5388 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0134.g5388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5389 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0134.g5389 ⟨a5388, a5387, a5379, a5377, trivial, a5376, trivial⟩

theorem a5390 : GoodAt (mkPar 11 4) tab11 [5, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5390 ⟨trivial, a5389, trivial⟩

theorem a5391 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0134.g5391 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5392 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 5, 6, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0134.g5392 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5393 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 6, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0134.g5393 ⟨a5392, trivial⟩

theorem a5394 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0134.g5394 ⟨a5393, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5395 : GoodAt (mkPar 11 4) tab11 [5, 6, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0134.g5395 ⟨a5394, trivial⟩

theorem a5396 : GoodAt (mkPar 11 4) tab11 [6, 6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0134.g5396 ⟨a5395, trivial, trivial, trivial, trivial, a5391, trivial⟩

theorem a5397 : GoodAt (mkPar 11 4) tab11 [6, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0134.g5397 ⟨a5396, a5390, trivial, trivial, trivial, trivial, a5373, trivial⟩

theorem a5398 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0134.g5398 ⟨a5397, a5362, a5289, trivial, trivial, trivial, a5282, trivial⟩

theorem a5399 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0134.g5399 ⟨a5398, a5236, a5009, trivial, trivial, trivial, a4996, trivial⟩

theorem a5400 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0135.g5400 ⟨a5399, a4839, a4384, trivial, a4367, trivial⟩

theorem a5401 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0135.g5401 ⟨a5400, a3884, a3061, trivial⟩

theorem a5402 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0135.g5402 ⟨trivial, trivial, trivial⟩

theorem a5403 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5403 ⟨trivial, a5402, trivial⟩

theorem a5404 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0135.g5404 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5405 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0135.g5405 ⟨a5404, a5403, trivial, trivial⟩

theorem a5406 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5406 ⟨trivial, a5405, trivial⟩

theorem a5407 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0135.g5407 ⟨a5406, trivial⟩

theorem a5408 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0135.g5408 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5409 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0135.g5409 ⟨a5408, trivial, trivial⟩

theorem a5410 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5410 ⟨trivial, a5409, trivial⟩

theorem a5411 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0135.g5411 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5412 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0135.g5412 ⟨a5411, a5410, trivial, trivial⟩

theorem a5413 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5413 ⟨trivial, a5412, trivial⟩

theorem a5414 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0135.g5414 ⟨trivial, trivial, trivial, trivial⟩

theorem a5415 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0135.g5415 ⟨a5414, a5413, trivial⟩

theorem a5416 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0135.g5416 ⟨a5415, a5407, trivial⟩

theorem a5417 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0135.g5417 ⟨trivial, trivial, trivial⟩

theorem a5418 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0135.g5418 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5419 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0135.g5419 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5420 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0135.g5420 ⟨trivial, trivial, trivial, a5419, trivial⟩

theorem a5421 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0135.g5421 ⟨a5420, a5418, trivial⟩

theorem a5422 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0135.g5422 ⟨trivial, trivial, trivial, trivial⟩

theorem a5423 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5423 ⟨trivial, a5422, trivial⟩

theorem a5424 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0135.g5424 ⟨trivial, trivial, trivial, trivial⟩

theorem a5425 : GoodAt (mkPar 11 4) tab11 [3, 3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0135.g5425 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5426 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0135.g5426 ⟨a5425, trivial, trivial, a5424, trivial⟩

theorem a5427 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0135.g5427 ⟨a5426, a5423, trivial, a5421, trivial⟩

theorem a5428 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0135.g5428 ⟨a5427, a5417, trivial, trivial⟩

theorem a5429 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0135.g5429 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5430 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0135.g5430 ⟨a5429, trivial, trivial, trivial⟩

theorem a5431 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5431 ⟨trivial, a5430, trivial⟩

theorem a5432 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0135.g5432 ⟨trivial, trivial, trivial⟩

theorem a5433 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5433 ⟨trivial, a5432, trivial⟩

theorem a5434 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0135.g5434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5435 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0135.g5435 ⟨a5434, a5433, trivial, trivial, trivial, trivial⟩

theorem a5436 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0135.g5436 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5437 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5437 ⟨trivial, a5436, trivial⟩

theorem a5438 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0135.g5438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5439 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0135.g5439 ⟨trivial, trivial, trivial, trivial, a5438, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
