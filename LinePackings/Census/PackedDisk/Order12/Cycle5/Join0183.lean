module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0732
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0733
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0734
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0735
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0182

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a29280 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 6, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0732.g29280 ⟨trivial, a29279, trivial⟩

theorem a29281 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 6, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0732.g29281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29282 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0732.g29282 ⟨a29281, a29280, trivial, trivial⟩

theorem a29283 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0732.g29283 ⟨trivial, a29282, trivial⟩

theorem a29284 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 734 Block0732.g29284 ⟨trivial, a29283, trivial, trivial, a29278, trivial, trivial, trivial, trivial, a29274, trivial⟩

theorem a29285 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0732.g29285 ⟨a29284, a29273, a29263, a29259, trivial, trivial, a29251, trivial⟩

theorem a29286 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0732.g29286 ⟨a29285, trivial, trivial⟩

theorem a29287 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0732.g29287 ⟨trivial, a29286, trivial⟩

theorem a29288 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0732.g29288 ⟨trivial, trivial, trivial, trivial⟩

theorem a29289 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0732.g29289 ⟨trivial, trivial, trivial, trivial⟩

theorem a29290 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0732.g29290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29291 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 46 Block0732.g29291 ⟨a29290, trivial, a29289, trivial, trivial, trivial, a29288, trivial⟩

theorem a29292 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0732.g29292 ⟨a29291, trivial, trivial⟩

theorem a29293 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0732.g29293 ⟨trivial, a29292, trivial⟩

theorem a29294 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0732.g29294 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29295 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0732.g29295 ⟨trivial, trivial, trivial, trivial⟩

theorem a29296 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0732.g29296 ⟨trivial, a29295, trivial⟩

theorem a29297 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 375 Block0732.g29297 ⟨trivial, a29296, trivial, trivial, trivial, a29294, trivial, trivial, trivial, trivial⟩

theorem a29298 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0732.g29298 ⟨a29297, a29293, trivial, trivial⟩

theorem a29299 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 3, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0732.g29299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29300 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0732.g29300 ⟨a29299, trivial, trivial⟩

theorem a29301 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0732.g29301 ⟨trivial, a29300, trivial⟩

theorem a29302 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0732.g29302 ⟨trivial, a29301, trivial, trivial⟩

theorem a29303 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0732.g29303 ⟨trivial, a29302, trivial⟩

theorem a29304 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0732.g29304 ⟨trivial, a29303, trivial, trivial, trivial⟩

theorem a29305 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0732.g29305 ⟨trivial, trivial, trivial, trivial⟩

theorem a29306 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0732.g29306 ⟨trivial, trivial, trivial, trivial⟩

theorem a29307 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0732.g29307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29308 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 46 Block0732.g29308 ⟨a29307, trivial, a29306, trivial, trivial, trivial, a29305, trivial⟩

theorem a29309 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0732.g29309 ⟨a29308, trivial, trivial⟩

theorem a29310 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0732.g29310 ⟨trivial, a29309, trivial⟩

theorem a29311 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0732.g29311 ⟨trivial, trivial, trivial, trivial⟩

theorem a29312 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0732.g29312 ⟨trivial, a29311, trivial⟩

theorem a29313 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0732.g29313 ⟨trivial, a29312, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29314 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0732.g29314 ⟨a29313, a29310, trivial, trivial⟩

theorem a29315 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0732.g29315 ⟨trivial, a29314, trivial⟩

theorem a29316 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0732.g29316 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29317 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0732.g29317 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29318 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0732.g29318 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29319 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0732.g29319 ⟨trivial, a29318, trivial⟩

theorem a29320 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 366 Block0733.g29320 ⟨trivial, a29319, trivial, trivial, a29317, trivial, trivial, trivial, a29316, trivial⟩

theorem a29321 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0733.g29321 ⟨a29320, a29315, trivial, a29304, trivial, trivial, a29298, trivial⟩

theorem a29322 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0733.g29322 ⟨a29321, a29287, a29246, trivial⟩

theorem a29323 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0733.g29323 ⟨trivial, trivial, trivial, trivial⟩

theorem a29324 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0733.g29324 ⟨trivial, trivial, trivial⟩

theorem a29325 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0733.g29325 ⟨trivial, trivial, trivial⟩

theorem a29326 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0733.g29326 ⟨trivial, a29325, trivial⟩

theorem a29327 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0733.g29327 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29328 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0733.g29328 ⟨a29327, a29326, a29324, trivial, trivial, a29323, trivial⟩

theorem a29329 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0733.g29329 ⟨a29328, trivial, trivial⟩

theorem a29330 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0733.g29330 ⟨trivial, a29329, trivial⟩

theorem a29331 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0733.g29331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29332 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0733.g29332 ⟨a29331, trivial, trivial⟩

theorem a29333 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0733.g29333 ⟨trivial, trivial, trivial, trivial⟩

theorem a29334 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0733.g29334 ⟨trivial, a29333, trivial⟩

theorem a29335 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0733.g29335 ⟨trivial, a29334, trivial, trivial, trivial, a29332, trivial⟩

theorem a29336 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0733.g29336 ⟨a29335, a29330, trivial, trivial⟩

theorem a29337 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0733.g29337 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29338 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0733.g29338 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29339 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0733.g29339 ⟨trivial, a29338, trivial⟩

theorem a29340 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0733.g29340 ⟨trivial, a29339, trivial, trivial, a29337, trivial⟩

theorem a29341 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0733.g29341 ⟨a29340, a29336, trivial⟩

theorem a29342 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0733.g29342 ⟨trivial, trivial, trivial, trivial⟩

theorem a29343 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0733.g29343 ⟨trivial, a29342, trivial⟩

theorem a29344 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0733.g29344 ⟨trivial, a29343, trivial⟩

theorem a29345 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0733.g29345 ⟨a29344, trivial⟩

theorem a29346 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0733.g29346 ⟨trivial, trivial, trivial, trivial⟩

theorem a29347 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0733.g29347 ⟨trivial, a29346, trivial⟩

theorem a29348 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0733.g29348 ⟨trivial, trivial, trivial⟩

theorem a29349 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0733.g29349 ⟨trivial, a29348, trivial⟩

theorem a29350 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0733.g29350 ⟨trivial, a29349, a29347, trivial⟩

theorem a29351 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0733.g29351 ⟨a29350, a29345, a29341, trivial⟩

theorem a29352 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0733.g29352 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29353 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0733.g29353 ⟨a29352, trivial, trivial, trivial⟩

theorem a29354 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0733.g29354 ⟨trivial, trivial, a29353, trivial⟩

theorem a29355 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0733.g29355 ⟨trivial, trivial, trivial, trivial⟩

theorem a29356 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0733.g29356 ⟨trivial, a29355, trivial⟩

theorem a29357 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0733.g29357 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29358 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0733.g29358 ⟨trivial, trivial, a29357, trivial⟩

theorem a29359 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0733.g29359 ⟨trivial, trivial, trivial, trivial, trivial, a29358, trivial⟩

theorem a29360 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0734.g29360 ⟨a29359, a29356, a29354, trivial⟩

theorem a29361 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0734.g29361 ⟨trivial, trivial, trivial, trivial⟩

theorem a29362 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0734.g29362 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29363 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0734.g29363 ⟨trivial, trivial, a29362, trivial⟩

theorem a29364 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0734.g29364 ⟨trivial, a29363, trivial⟩

theorem a29365 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0734.g29365 ⟨trivial, a29364, trivial, a29361, trivial⟩

theorem a29366 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0734.g29366 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29367 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0734.g29367 ⟨trivial, a29366, trivial⟩

theorem a29368 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0734.g29368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29369 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0734.g29369 ⟨a29368, a29367, trivial, trivial, trivial, trivial, a29365, trivial⟩

theorem a29370 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0734.g29370 ⟨a29369, trivial, a29360, trivial⟩

theorem a29371 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0734.g29371 ⟨trivial, trivial, trivial, trivial⟩

theorem a29372 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0734.g29372 ⟨trivial, a29371, trivial⟩

theorem a29373 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0734.g29373 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29374 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0734.g29374 ⟨a29373, a29372, trivial, trivial⟩

theorem a29375 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0734.g29375 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29376 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0734.g29376 ⟨a29375, trivial, a29374, trivial⟩

theorem a29377 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0734.g29377 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29378 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0734.g29378 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29379 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0734.g29379 ⟨trivial, trivial, trivial, trivial, trivial, a29378, trivial⟩

theorem a29380 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0734.g29380 ⟨a29379, a29377, trivial⟩

theorem a29381 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0734.g29381 ⟨trivial, a29380, trivial⟩

theorem a29382 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0734.g29382 ⟨trivial, a29381, trivial⟩

theorem a29383 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0734.g29383 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29384 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0734.g29384 ⟨a29383, trivial, trivial⟩

theorem a29385 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0734.g29385 ⟨trivial, a29384, trivial⟩

theorem a29386 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0734.g29386 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29387 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0734.g29387 ⟨a29386, a29385, a29382, trivial⟩

theorem a29388 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0734.g29388 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29389 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0734.g29389 ⟨trivial, trivial, a29388, trivial⟩

theorem a29390 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0734.g29390 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29391 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0734.g29391 ⟨a29390, trivial, a29389, trivial⟩

theorem a29392 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0734.g29392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29393 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0734.g29393 ⟨trivial, trivial, trivial, trivial⟩

theorem a29394 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0734.g29394 ⟨trivial, a29393, trivial⟩

theorem a29395 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0734.g29395 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29396 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0734.g29396 ⟨a29395, a29394, trivial, trivial, trivial, a29392, trivial⟩

theorem a29397 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0734.g29397 ⟨a29396, a29391, trivial⟩

theorem a29398 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0734.g29398 ⟨trivial, a29397, trivial⟩

theorem a29399 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0734.g29399 ⟨trivial, trivial, trivial, trivial⟩

theorem a29400 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0735.g29400 ⟨trivial, trivial, trivial, trivial⟩

theorem a29401 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0735.g29401 ⟨trivial, trivial, trivial, trivial⟩

theorem a29402 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0735.g29402 ⟨trivial, a29401, trivial⟩

theorem a29403 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0735.g29403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29404 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0735.g29404 ⟨a29403, a29402, a29400, a29399, trivial⟩

theorem a29405 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0735.g29405 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29406 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0735.g29406 ⟨trivial, a29405, trivial⟩

theorem a29407 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0735.g29407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29408 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0735.g29408 ⟨a29407, a29406, trivial, a29404, trivial⟩

theorem a29409 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0735.g29409 ⟨trivial, trivial, trivial, trivial⟩

theorem a29410 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0735.g29410 ⟨trivial, trivial, trivial, trivial⟩

theorem a29411 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0735.g29411 ⟨trivial, a29410, trivial⟩

theorem a29412 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0735.g29412 ⟨trivial, a29411, trivial⟩

theorem a29413 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0735.g29413 ⟨trivial, trivial, a29412, trivial⟩

theorem a29414 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0735.g29414 ⟨trivial, trivial, trivial⟩

theorem a29415 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0735.g29415 ⟨trivial, a29414, trivial⟩

theorem a29416 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0735.g29416 ⟨trivial, a29415, trivial⟩

theorem a29417 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0735.g29417 ⟨trivial, trivial, trivial, trivial⟩

theorem a29418 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0735.g29418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29419 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0735.g29419 ⟨a29418, trivial, a29417, trivial⟩

theorem a29420 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0735.g29420 ⟨trivial, a29419, trivial⟩

theorem a29421 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0735.g29421 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29422 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0735.g29422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a29421, trivial⟩

theorem a29423 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 14 Block0735.g29423 ⟨a29422, a29420, a29416, a29413, a29409, trivial, trivial, trivial, a29408, trivial⟩

theorem a29424 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0735.g29424 ⟨a29423, a29398, a29387, a29376, trivial, trivial, a29370, trivial⟩

theorem a29425 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0735.g29425 ⟨a29424, trivial, trivial⟩

theorem a29426 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0735.g29426 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29427 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0735.g29427 ⟨a29426, trivial, trivial⟩

theorem a29428 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0735.g29428 ⟨trivial, a29427, trivial⟩

theorem a29429 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0735.g29429 ⟨a29428, a29425, trivial⟩

theorem a29430 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0735.g29430 ⟨trivial, trivial, trivial, trivial⟩

theorem a29431 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0735.g29431 ⟨trivial, trivial, a29430, trivial⟩

theorem a29432 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0735.g29432 ⟨trivial, trivial, trivial, trivial⟩

theorem a29433 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0735.g29433 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29434 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0735.g29434 ⟨trivial, trivial, trivial, trivial⟩

theorem a29435 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0735.g29435 ⟨trivial, a29434, trivial⟩

theorem a29436 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0735.g29436 ⟨trivial, a29435, trivial⟩

theorem a29437 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0735.g29437 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29438 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0735.g29438 ⟨a29437, a29436, trivial, a29433, a29432, trivial, trivial, a29431, trivial⟩

theorem a29439 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0735.g29439 ⟨a29438, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
