module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0132
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0133
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0134
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0135
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0032

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a5280 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0132.g5280 ⟨a5279, trivial, a5278, trivial⟩

theorem a5281 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0132.g5281 ⟨trivial, trivial, trivial, trivial⟩

theorem a5282 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5282 ⟨trivial, a5281, trivial⟩

theorem a5283 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5283 ⟨trivial, a5282, trivial⟩

theorem a5284 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0132.g5284 ⟨trivial, trivial, trivial⟩

theorem a5285 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0132.g5285 ⟨a5284, trivial⟩

theorem a5286 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0132.g5286 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5287 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0132.g5287 ⟨trivial, trivial, trivial, trivial, trivial, a5286, trivial⟩

theorem a5288 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0132.g5288 ⟨a5287, a5285, a5283, trivial, trivial, a5280, trivial⟩

theorem a5289 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0132.g5289 ⟨a5288, a5277, trivial, trivial⟩

theorem a5290 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0132.g5290 ⟨trivial, trivial, trivial⟩

theorem a5291 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5291 ⟨trivial, a5290, trivial⟩

theorem a5292 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5292 ⟨trivial, a5291, trivial⟩

theorem a5293 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0132.g5293 ⟨trivial, trivial, trivial⟩

theorem a5294 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0132.g5294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5295 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0132.g5295 ⟨a5294, trivial, a5293, trivial⟩

theorem a5296 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0132.g5296 ⟨trivial, trivial, trivial⟩

theorem a5297 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0132.g5297 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5298 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0132.g5298 ⟨trivial, trivial, trivial, trivial, trivial, a5297, trivial⟩

theorem a5299 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 22 Block0132.g5299 ⟨a5298, trivial, a5296, trivial, trivial, a5295, trivial⟩

theorem a5300 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0132.g5300 ⟨a5299, a5292, trivial, trivial⟩

theorem a5301 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5301 ⟨trivial, a5300, trivial⟩

theorem a5302 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0132.g5302 ⟨trivial, trivial, trivial, trivial⟩

theorem a5303 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0132.g5303 ⟨trivial, trivial, a5302, trivial⟩

theorem a5304 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0132.g5304 ⟨a5303, a5301, a5289, trivial⟩

theorem a5305 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0132.g5305 ⟨a5304, a5274, trivial⟩

theorem a5306 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0132.g5306 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5307 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0132.g5307 ⟨a5306, trivial, trivial, trivial⟩

theorem a5308 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5308 ⟨trivial, a5307, trivial⟩

theorem a5309 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5309 ⟨trivial, a5308, trivial⟩

theorem a5310 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5310 ⟨trivial, a5309, trivial⟩

theorem a5311 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0132.g5311 ⟨trivial, trivial, trivial⟩

theorem a5312 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5312 ⟨trivial, a5311, trivial⟩

theorem a5313 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5313 ⟨trivial, a5312, trivial⟩

theorem a5314 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0132.g5314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5315 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5315 ⟨trivial, a5314, trivial⟩

theorem a5316 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5316 ⟨trivial, a5315, trivial⟩

theorem a5317 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0132.g5317 ⟨trivial, a5316, trivial⟩

theorem a5318 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0132.g5318 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5319 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0132.g5319 ⟨a5318, trivial, trivial, trivial, a5317, trivial⟩

theorem a5320 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0133.g5320 ⟨a5319, a5313, trivial, a5310, trivial⟩

theorem a5321 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5321 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5322 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5322 ⟨trivial, a5321, trivial⟩

theorem a5323 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0133.g5323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5324 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0133.g5324 ⟨a5323, a5322, trivial, trivial, trivial, trivial⟩

theorem a5325 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5325 ⟨trivial, a5324, trivial⟩

theorem a5326 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5326 ⟨trivial, a5325, trivial⟩

theorem a5327 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5327 ⟨trivial, a5326, trivial⟩

theorem a5328 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5328 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5329 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5329 ⟨trivial, a5328, trivial⟩

theorem a5330 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5330 ⟨trivial, a5329, trivial⟩

theorem a5331 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5331 ⟨trivial, a5330, trivial⟩

theorem a5332 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5332 ⟨trivial, a5331, trivial⟩

theorem a5333 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0133.g5333 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5334 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5334 ⟨trivial, a5333, trivial⟩

theorem a5335 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5335 ⟨trivial, a5334, trivial⟩

theorem a5336 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5336 ⟨trivial, a5335, trivial⟩

theorem a5337 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0133.g5337 ⟨trivial, trivial, trivial, trivial, trivial, a5336, trivial⟩

theorem a5338 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0133.g5338 ⟨a5337, a5332, trivial, trivial, a5327, trivial⟩

theorem a5339 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0133.g5339 ⟨a5338, a5320, trivial⟩

theorem a5340 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0133.g5340 ⟨trivial, trivial, trivial⟩

theorem a5341 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5341 ⟨trivial, a5340, trivial⟩

theorem a5342 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5342 ⟨trivial, a5341, trivial⟩

theorem a5343 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0133.g5343 ⟨a5342, trivial⟩

theorem a5344 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5344 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5345 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0133.g5345 ⟨trivial, trivial, trivial, trivial⟩

theorem a5346 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0133.g5346 ⟨trivial, trivial, trivial, trivial⟩

theorem a5347 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5347 ⟨trivial, a5346, trivial⟩

theorem a5348 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0133.g5348 ⟨trivial, a5347, a5345, trivial⟩

theorem a5349 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0133.g5349 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5350 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0133.g5350 ⟨trivial, trivial, trivial, trivial⟩

theorem a5351 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0133.g5351 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5352 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 94 Block0133.g5352 ⟨a5351, trivial, a5350, trivial, trivial, trivial, trivial, a5349, trivial⟩

theorem a5353 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0133.g5353 ⟨a5352, a5348, trivial, a5344, trivial, trivial⟩

theorem a5354 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0133.g5354 ⟨trivial, trivial, trivial, trivial⟩

theorem a5355 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5355 ⟨trivial, a5354, trivial⟩

theorem a5356 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0133.g5356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5357 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0133.g5357 ⟨a5356, a5355, trivial, trivial, trivial, trivial⟩

theorem a5358 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0133.g5358 ⟨trivial, a5357, trivial⟩

theorem a5359 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0133.g5359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5360 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0134.g5360 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5361 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5361 ⟨trivial, a5360, trivial⟩

theorem a5362 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0134.g5362 ⟨trivial, a5361, trivial, trivial, trivial, trivial, a5359, trivial⟩

theorem a5363 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0134.g5363 ⟨a5362, a5358, trivial, a5353, trivial⟩

theorem a5364 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0134.g5364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5365 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5365 ⟨trivial, a5364, trivial⟩

theorem a5366 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0134.g5366 ⟨trivial, a5365, trivial, trivial, trivial, trivial⟩

theorem a5367 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0134.g5367 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5368 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5368 ⟨trivial, a5367, trivial⟩

theorem a5369 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0134.g5369 ⟨trivial, a5368, trivial, trivial, a5366, trivial⟩

theorem a5370 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0134.g5370 ⟨a5369, a5363, trivial⟩

theorem a5371 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0134.g5371 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5372 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5372 ⟨trivial, a5371, trivial⟩

theorem a5373 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0134.g5373 ⟨trivial, a5372, trivial, trivial, trivial, trivial⟩

theorem a5374 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0134.g5374 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5375 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5375 ⟨trivial, a5374, trivial⟩

theorem a5376 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0134.g5376 ⟨trivial, a5375, trivial, trivial, trivial, trivial⟩

theorem a5377 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5377 ⟨trivial, a5376, trivial⟩

theorem a5378 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0134.g5378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5379 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0134.g5379 ⟨a5378, a5377, a5373, trivial⟩

theorem a5380 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0134.g5380 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5381 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0134.g5381 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5382 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5382 ⟨trivial, a5381, trivial⟩

theorem a5383 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0134.g5383 ⟨trivial, a5382, a5380, trivial⟩

theorem a5384 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5384 ⟨trivial, a5383, trivial⟩

theorem a5385 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0134.g5385 ⟨trivial, trivial, trivial, trivial⟩

theorem a5386 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0134.g5386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a5385, trivial⟩

theorem a5387 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0134.g5387 ⟨a5386, a5384, trivial, trivial, trivial, trivial, a5379, trivial⟩

theorem a5388 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0134.g5388 ⟨a5387, trivial, a5370, trivial⟩

theorem a5389 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0134.g5389 ⟨trivial, trivial, trivial, trivial⟩

theorem a5390 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0134.g5390 ⟨trivial, trivial, trivial, trivial⟩

theorem a5391 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5391 ⟨trivial, a5390, trivial⟩

theorem a5392 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0134.g5392 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5393 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0134.g5393 ⟨a5392, a5391, trivial, a5389, trivial⟩

theorem a5394 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0134.g5394 ⟨trivial, trivial, trivial, trivial⟩

theorem a5395 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0134.g5395 ⟨trivial, trivial, trivial, trivial, a5394, trivial⟩

theorem a5396 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0134.g5396 ⟨a5395, a5393, trivial⟩

theorem a5397 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0134.g5397 ⟨trivial, trivial, trivial⟩

theorem a5398 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0134.g5398 ⟨trivial, trivial, trivial⟩

theorem a5399 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0134.g5399 ⟨trivial, a5398, trivial⟩

theorem a5400 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0135.g5400 ⟨trivial, a5399, trivial, trivial⟩

theorem a5401 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0135.g5401 ⟨trivial, trivial, trivial⟩

theorem a5402 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5402 ⟨trivial, a5401, trivial⟩

theorem a5403 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 8 Block0135.g5403 ⟨trivial, a5402, a5400, a5397, trivial⟩

theorem a5404 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0135.g5404 ⟨trivial, trivial, trivial, trivial⟩

theorem a5405 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0135.g5405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5406 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0135.g5406 ⟨a5405, a5404, trivial, trivial, trivial⟩

theorem a5407 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0135.g5407 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5408 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5408 ⟨trivial, a5407, trivial⟩

theorem a5409 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0135.g5409 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5410 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0135.g5410 ⟨trivial, trivial, trivial, trivial, trivial, a5409, trivial⟩

theorem a5411 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0135.g5411 ⟨a5410, a5408, trivial, a5406, trivial⟩

theorem a5412 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0135.g5412 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5413 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0135.g5413 ⟨trivial, trivial, trivial, trivial, a5412, trivial⟩

theorem a5414 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0135.g5414 ⟨a5413, a5411, trivial⟩

theorem a5415 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0135.g5415 ⟨trivial, trivial, trivial, trivial⟩

theorem a5416 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5416 ⟨trivial, a5415, trivial⟩

theorem a5417 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5417 ⟨trivial, a5416, trivial⟩

theorem a5418 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0135.g5418 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5419 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0135.g5419 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5420 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5420 ⟨trivial, a5419, trivial⟩

theorem a5421 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0135.g5421 ⟨trivial, a5420, a5418, trivial⟩

theorem a5422 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0135.g5422 ⟨trivial, trivial, trivial, trivial⟩

theorem a5423 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5423 ⟨trivial, a5422, trivial⟩

theorem a5424 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0135.g5424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5425 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0135.g5425 ⟨a5424, a5423, trivial, trivial, trivial, a5421, trivial⟩

theorem a5426 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0135.g5426 ⟨a5425, a5417, a5414, trivial⟩

theorem a5427 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5427 ⟨trivial, a5426, trivial⟩

theorem a5428 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0135.g5428 ⟨trivial, trivial, trivial, trivial⟩

theorem a5429 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 47 Block0135.g5429 ⟨trivial, a5428, trivial, trivial, trivial, trivial, trivial⟩

theorem a5430 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0135.g5430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5431 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5431 ⟨trivial, a5430, trivial⟩

theorem a5432 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0135.g5432 ⟨trivial, a5431, trivial, trivial, a5429, trivial⟩

theorem a5433 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0135.g5433 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5434 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5434 ⟨trivial, a5433, trivial⟩

theorem a5435 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0135.g5435 ⟨trivial, a5434, a5432, trivial⟩

theorem a5436 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0135.g5436 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5437 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0135.g5437 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5438 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0135.g5438 ⟨trivial, a5437, trivial⟩

theorem a5439 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0135.g5439 ⟨trivial, a5438, a5436, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
