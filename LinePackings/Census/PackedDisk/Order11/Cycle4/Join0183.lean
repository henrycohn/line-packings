module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0732
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0733
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0734
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0735
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0182

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a29280 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0732.g29280 ⟨a29279, trivial⟩

theorem a29281 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0732.g29281 ⟨trivial, a29280, a29277, trivial⟩

theorem a29282 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0732.g29282 ⟨a29281, a29276, trivial⟩

theorem a29283 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0732.g29283 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29284 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0732.g29284 ⟨trivial, a29283, trivial⟩

theorem a29285 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0732.g29285 ⟨trivial, a29284, trivial⟩

theorem a29286 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0732.g29286 ⟨trivial, a29285, trivial⟩

theorem a29287 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0732.g29287 ⟨trivial, a29286, trivial, trivial, trivial, trivial⟩

theorem a29288 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0732.g29288 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29289 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0732.g29289 ⟨trivial, trivial, trivial, a29288, trivial⟩

theorem a29290 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0732.g29290 ⟨trivial, a29289, trivial⟩

theorem a29291 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0732.g29291 ⟨trivial, a29290, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29292 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0732.g29292 ⟨a29291, trivial, a29287, trivial, trivial⟩

theorem a29293 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0732.g29293 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29294 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0732.g29294 ⟨a29293, a29292, trivial⟩

theorem a29295 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0732.g29295 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29296 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0732.g29296 ⟨a29295, trivial, trivial, trivial, trivial⟩

theorem a29297 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0732.g29297 ⟨a29296, trivial⟩

theorem a29298 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 1, 1, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0732.g29298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29299 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0732.g29299 ⟨a29298, trivial, trivial, trivial, trivial⟩

theorem a29300 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0732.g29300 ⟨trivial, a29299, trivial⟩

theorem a29301 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0732.g29301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29302 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0732.g29302 ⟨a29301, a29300, trivial, trivial, trivial⟩

theorem a29303 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0732.g29303 ⟨a29302, trivial⟩

theorem a29304 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0732.g29304 ⟨trivial, a29303, a29297, trivial⟩

theorem a29305 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0732.g29305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29306 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0732.g29306 ⟨a29305, trivial, trivial, trivial, trivial⟩

theorem a29307 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0732.g29307 ⟨trivial, trivial, trivial, trivial⟩

theorem a29308 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0732.g29308 ⟨trivial, a29307, trivial⟩

theorem a29309 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0732.g29309 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29310 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0732.g29310 ⟨a29309, a29308, a29306, trivial⟩

theorem a29311 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0732.g29311 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29312 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0732.g29312 ⟨a29311, trivial, trivial, trivial, trivial, trivial⟩

theorem a29313 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0732.g29313 ⟨trivial, trivial, trivial, trivial⟩

theorem a29314 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 2, 0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0732.g29314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29315 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0732.g29315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a29314, trivial⟩

theorem a29316 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0732.g29316 ⟨a29315, a29313, trivial, trivial, trivial, trivial⟩

theorem a29317 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0732.g29317 ⟨trivial, a29316, trivial⟩

theorem a29318 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0732.g29318 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29319 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0732.g29319 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29320 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0733.g29320 ⟨trivial, a29319, trivial⟩

theorem a29321 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0733.g29321 ⟨trivial, a29320, trivial, trivial, trivial, trivial, a29318, trivial⟩

theorem a29322 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0733.g29322 ⟨a29321, a29317, trivial, a29312, trivial⟩

theorem a29323 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0733.g29323 ⟨a29322, trivial⟩

theorem a29324 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0733.g29324 ⟨trivial, a29323, a29310, trivial⟩

theorem a29325 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0733.g29325 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29326 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0733.g29326 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29327 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0733.g29327 ⟨trivial, a29326, trivial⟩

theorem a29328 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0733.g29328 ⟨trivial, a29327, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29329 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 13 Block0733.g29329 ⟨a29328, trivial, trivial, a29325, trivial, trivial⟩

theorem a29330 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0733.g29330 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29331 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 1, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0733.g29331 ⟨trivial, trivial, trivial, trivial⟩

theorem a29332 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 1, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0733.g29332 ⟨trivial, a29331, trivial⟩

theorem a29333 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0733.g29333 ⟨trivial, a29332, trivial, trivial, trivial, trivial, trivial⟩

theorem a29334 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0733.g29334 ⟨trivial, a29333, trivial⟩

theorem a29335 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0733.g29335 ⟨trivial, a29334, trivial, trivial, trivial, trivial, a29330, trivial⟩

theorem a29336 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0733.g29336 ⟨a29335, a29329, trivial⟩

theorem a29337 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0733.g29337 ⟨trivial, a29336, trivial⟩

theorem a29338 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0733.g29338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29339 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0733.g29339 ⟨trivial, trivial, trivial, a29338, trivial, trivial⟩

theorem a29340 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0733.g29340 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29341 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0733.g29341 ⟨trivial, a29340, trivial⟩

theorem a29342 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0733.g29342 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29343 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0733.g29343 ⟨a29342, a29341, a29339, trivial⟩

theorem a29344 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0733.g29344 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29345 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0733.g29345 ⟨a29344, trivial⟩

theorem a29346 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0733.g29346 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29347 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0733.g29347 ⟨trivial, trivial, trivial, trivial⟩

theorem a29348 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0733.g29348 ⟨trivial, a29347, trivial, trivial, trivial, trivial, trivial⟩

theorem a29349 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0733.g29349 ⟨trivial, a29348, trivial⟩

theorem a29350 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0733.g29350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29351 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0733.g29351 ⟨a29350, a29349, trivial, a29346, trivial⟩

theorem a29352 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0733.g29352 ⟨a29351, trivial⟩

theorem a29353 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 18 Block0733.g29353 ⟨trivial, a29352, a29345, trivial, a29343, trivial⟩

theorem a29354 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 0 Block0733.g29354 ⟨a29353, a29337, a29324, a29304, a29294, trivial⟩

theorem a29355 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0733.g29355 ⟨a29354, a29282, a29241, trivial⟩

theorem a29356 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0733.g29356 ⟨a29355, trivial⟩

theorem a29357 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0733.g29357 ⟨trivial, trivial, trivial⟩

theorem a29358 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0733.g29358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29359 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0733.g29359 ⟨a29358, a29357, trivial⟩

theorem a29360 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0734.g29360 ⟨trivial, trivial, trivial⟩

theorem a29361 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0734.g29361 ⟨trivial, trivial, trivial, trivial⟩

theorem a29362 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0734.g29362 ⟨trivial, a29361, trivial⟩

theorem a29363 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0734.g29363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29364 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0734.g29364 ⟨a29363, a29362, trivial, trivial, a29360, trivial⟩

theorem a29365 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0734.g29365 ⟨a29364, a29359, trivial⟩

theorem a29366 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0734.g29366 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29367 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0734.g29367 ⟨a29366, trivial, trivial⟩

theorem a29368 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0734.g29368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29369 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0734.g29369 ⟨a29368, trivial, trivial, trivial, trivial⟩

theorem a29370 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0734.g29370 ⟨trivial, a29369, trivial⟩

theorem a29371 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0734.g29371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29372 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0734.g29372 ⟨a29371, a29370, trivial, trivial, trivial, trivial⟩

theorem a29373 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0734.g29373 ⟨a29372, a29367, trivial⟩

theorem a29374 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0734.g29374 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29375 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0734.g29375 ⟨a29374, trivial, trivial, trivial, trivial, trivial⟩

theorem a29376 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0734.g29376 ⟨a29375, trivial, trivial, trivial⟩

theorem a29377 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0734.g29377 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29378 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0734.g29378 ⟨a29377, trivial, trivial, trivial⟩

theorem a29379 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0734.g29379 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29380 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0734.g29380 ⟨trivial, a29379, trivial⟩

theorem a29381 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0734.g29381 ⟨trivial, a29380, trivial⟩

theorem a29382 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0734.g29382 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29383 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0734.g29383 ⟨a29382, trivial, trivial, trivial, trivial⟩

theorem a29384 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0734.g29384 ⟨trivial, a29383, trivial⟩

theorem a29385 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0734.g29385 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29386 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0734.g29386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a29385, trivial⟩

theorem a29387 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0734.g29387 ⟨a29386, a29384, a29381, trivial, trivial, a29378, trivial⟩

theorem a29388 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0734.g29388 ⟨a29387, a29376, trivial⟩

theorem a29389 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0734.g29389 ⟨trivial, a29388, trivial⟩

theorem a29390 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0734.g29390 ⟨trivial, trivial, trivial, trivial⟩

theorem a29391 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0734.g29391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29392 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0734.g29392 ⟨a29391, a29390, trivial⟩

theorem a29393 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0734.g29393 ⟨trivial, trivial, trivial, trivial⟩

theorem a29394 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 2, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0734.g29394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29395 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0734.g29395 ⟨a29394, trivial, trivial, trivial⟩

theorem a29396 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0734.g29396 ⟨trivial, a29395, trivial⟩

theorem a29397 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0734.g29397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29398 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0734.g29398 ⟨a29397, a29396, a29393, trivial⟩

theorem a29399 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0734.g29399 ⟨trivial, a29398, trivial⟩

theorem a29400 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0735.g29400 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29401 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0735.g29401 ⟨trivial, a29400, trivial⟩

theorem a29402 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0735.g29402 ⟨trivial, a29401, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29403 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0735.g29403 ⟨a29402, a29399, trivial, trivial, trivial, a29392, trivial⟩

theorem a29404 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0735.g29404 ⟨a29403, a29389, a29373, trivial⟩

theorem a29405 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0735.g29405 ⟨trivial, trivial, trivial, trivial⟩

theorem a29406 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0735.g29406 ⟨trivial, a29405, trivial⟩

theorem a29407 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0735.g29407 ⟨a29406, a29404, trivial⟩

theorem a29408 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0735.g29408 ⟨trivial, trivial, trivial, trivial⟩

theorem a29409 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0735.g29409 ⟨trivial, trivial, trivial⟩

theorem a29410 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0735.g29410 ⟨trivial, a29409, trivial, trivial⟩

theorem a29411 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0735.g29411 ⟨trivial, a29410, trivial⟩

theorem a29412 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0735.g29412 ⟨trivial, a29411, a29408, trivial⟩

theorem a29413 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0735.g29413 ⟨a29412, a29407, a29365, trivial⟩

theorem a29414 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0735.g29414 ⟨trivial, trivial, trivial⟩

theorem a29415 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0735.g29415 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29416 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0735.g29416 ⟨trivial, trivial, a29415, trivial⟩

theorem a29417 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0735.g29417 ⟨trivial, a29416, trivial⟩

theorem a29418 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0735.g29418 ⟨trivial, a29417, trivial⟩

theorem a29419 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 0, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0735.g29419 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29420 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0735.g29420 ⟨trivial, trivial, a29419, trivial⟩

theorem a29421 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0735.g29421 ⟨trivial, a29420, trivial⟩

theorem a29422 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0735.g29422 ⟨trivial, a29421, trivial, trivial, trivial, trivial, trivial⟩

theorem a29423 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0735.g29423 ⟨a29422, a29418, trivial, trivial, trivial, trivial⟩

theorem a29424 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0735.g29424 ⟨a29423, trivial, a29414, trivial⟩

theorem a29425 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0735.g29425 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29426 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0735.g29426 ⟨trivial, a29425, trivial⟩

theorem a29427 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0735.g29427 ⟨trivial, a29426, trivial, trivial⟩

theorem a29428 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0735.g29428 ⟨trivial, trivial, trivial, trivial⟩

theorem a29429 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0735.g29429 ⟨trivial, a29428, trivial⟩

theorem a29430 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0735.g29430 ⟨trivial, a29429, trivial⟩

theorem a29431 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0735.g29431 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29432 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0735.g29432 ⟨a29431, a29430, trivial, trivial, trivial, trivial⟩

theorem a29433 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0735.g29433 ⟨trivial, a29432, trivial⟩

theorem a29434 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0735.g29434 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29435 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 4, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0735.g29435 ⟨trivial, trivial, trivial⟩

theorem a29436 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 4, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0735.g29436 ⟨trivial, a29435, trivial⟩

theorem a29437 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0735.g29437 ⟨trivial, a29436, trivial, trivial, trivial, trivial, trivial⟩

theorem a29438 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0735.g29438 ⟨trivial, a29437, trivial⟩

theorem a29439 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0735.g29439 ⟨trivial, a29438, trivial, trivial, trivial, trivial, a29434, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
