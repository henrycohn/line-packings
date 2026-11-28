module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0932
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0933
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0934
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0935
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0232

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a37280 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0932.g37280 ⟨a37279, a37272, trivial, trivial⟩

theorem a37281 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0932.g37281 ⟨trivial, a37280, trivial⟩

theorem a37282 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0932.g37282 ⟨trivial, trivial, trivial⟩

theorem a37283 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0932.g37283 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37284 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0932.g37284 ⟨a37283, a37282, trivial, trivial, trivial⟩

theorem a37285 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0932.g37285 ⟨trivial, trivial, trivial, trivial⟩

theorem a37286 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0932.g37286 ⟨trivial, a37285, trivial⟩

theorem a37287 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0932.g37287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37288 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0932.g37288 ⟨a37287, a37286, trivial, trivial, trivial⟩

theorem a37289 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0932.g37289 ⟨trivial, a37288, trivial⟩

theorem a37290 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0932.g37290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37291 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0932.g37291 ⟨a37290, a37289, trivial, trivial, trivial, a37284, trivial⟩

theorem a37292 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0932.g37292 ⟨a37291, a37281, a37264, trivial⟩

theorem a37293 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0932.g37293 ⟨trivial, trivial, trivial, trivial⟩

theorem a37294 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0932.g37294 ⟨trivial, a37293, trivial⟩

theorem a37295 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0932.g37295 ⟨a37294, a37292, trivial⟩

theorem a37296 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0932.g37296 ⟨trivial, trivial, trivial⟩

theorem a37297 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0932.g37297 ⟨trivial, a37296, trivial⟩

theorem a37298 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0932.g37298 ⟨trivial, a37297, trivial⟩

theorem a37299 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0932.g37299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37300 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0932.g37300 ⟨a37299, a37298, trivial, trivial⟩

theorem a37301 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0932.g37301 ⟨trivial, trivial, trivial⟩

theorem a37302 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0932.g37302 ⟨trivial, a37301, trivial⟩

theorem a37303 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0932.g37303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37304 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0932.g37304 ⟨a37303, a37302, trivial, trivial⟩

theorem a37305 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0932.g37305 ⟨trivial, a37304, trivial⟩

theorem a37306 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0932.g37306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37307 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0932.g37307 ⟨a37306, a37305, trivial, a37300, trivial⟩

theorem a37308 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0932.g37308 ⟨trivial, trivial, trivial⟩

theorem a37309 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0932.g37309 ⟨trivial, a37308, trivial⟩

theorem a37310 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0932.g37310 ⟨trivial, a37309, trivial⟩

theorem a37311 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0932.g37311 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37312 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0932.g37312 ⟨a37311, a37310, trivial, trivial, trivial⟩

theorem a37313 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0932.g37313 ⟨trivial, trivial, trivial, trivial⟩

theorem a37314 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0932.g37314 ⟨trivial, trivial, trivial⟩

theorem a37315 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0932.g37315 ⟨trivial, a37314, trivial⟩

theorem a37316 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0932.g37316 ⟨trivial, a37315, trivial⟩

theorem a37317 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0932.g37317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37318 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0932.g37318 ⟨a37317, a37316, a37313, trivial, trivial⟩

theorem a37319 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0932.g37319 ⟨trivial, a37318, trivial⟩

theorem a37320 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0933.g37320 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37321 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0933.g37321 ⟨a37320, a37319, trivial, a37312, trivial⟩

theorem a37322 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0933.g37322 ⟨trivial, a37321, trivial⟩

theorem a37323 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0933.g37323 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37324 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0933.g37324 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37325 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0933.g37325 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37326 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0933.g37326 ⟨trivial, a37325, trivial⟩

theorem a37327 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0933.g37327 ⟨trivial, a37326, trivial, trivial, a37324, trivial⟩

theorem a37328 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0933.g37328 ⟨trivial, a37327, trivial⟩

theorem a37329 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0933.g37329 ⟨trivial, a37328, trivial, trivial, trivial, trivial, trivial, a37323, trivial⟩

theorem a37330 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0933.g37330 ⟨a37329, a37322, trivial, trivial, trivial, trivial, a37307, trivial⟩

theorem a37331 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0933.g37331 ⟨a37330, a37295, trivial, trivial, a37248, trivial⟩

theorem a37332 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0933.g37332 ⟨a37331, a37215, trivial⟩

theorem a37333 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0933.g37333 ⟨trivial, trivial, trivial, trivial⟩

theorem a37334 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0933.g37334 ⟨a37333, trivial, trivial⟩

theorem a37335 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0933.g37335 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37336 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0933.g37336 ⟨a37335, a37334, trivial⟩

theorem a37337 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0933.g37337 ⟨trivial, trivial, trivial, trivial⟩

theorem a37338 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0933.g37338 ⟨trivial, trivial, trivial, trivial⟩

theorem a37339 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0933.g37339 ⟨trivial, a37338, trivial⟩

theorem a37340 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0933.g37340 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37341 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0933.g37341 ⟨a37340, a37339, trivial, trivial, a37337, trivial⟩

theorem a37342 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0933.g37342 ⟨a37341, a37336, trivial⟩

theorem a37343 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0933.g37343 ⟨trivial, a37342, trivial⟩

theorem a37344 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0933.g37344 ⟨a37343, a37332, trivial⟩

theorem a37345 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0933.g37345 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37346 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0933.g37346 ⟨a37345, trivial, trivial⟩

theorem a37347 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0933.g37347 ⟨trivial, a37346, trivial⟩

theorem a37348 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0933.g37348 ⟨trivial, a37347, trivial⟩

theorem a37349 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0933.g37349 ⟨trivial, a37348, trivial⟩

theorem a37350 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0933.g37350 ⟨trivial, trivial, trivial, trivial⟩

theorem a37351 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0933.g37351 ⟨trivial, a37350, trivial⟩

theorem a37352 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0933.g37352 ⟨trivial, a37351, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37353 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0933.g37353 ⟨a37352, a37349, trivial, trivial⟩

theorem a37354 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0933.g37354 ⟨a37353, trivial, trivial⟩

theorem a37355 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0933.g37355 ⟨trivial, trivial, trivial⟩

theorem a37356 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0933.g37356 ⟨trivial, trivial, a37355, trivial⟩

theorem a37357 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0933.g37357 ⟨trivial, trivial, trivial⟩

theorem a37358 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0933.g37358 ⟨trivial, a37357, trivial⟩

theorem a37359 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0933.g37359 ⟨trivial, a37358, trivial⟩

theorem a37360 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0934.g37360 ⟨trivial, a37359, trivial⟩

theorem a37361 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0934.g37361 ⟨trivial, trivial, trivial⟩

theorem a37362 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0934.g37362 ⟨trivial, a37361, trivial⟩

theorem a37363 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0934.g37363 ⟨trivial, a37362, trivial⟩

theorem a37364 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 447 Block0934.g37364 ⟨trivial, trivial, a37363, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37365 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0934.g37365 ⟨a37364, a37360, trivial, trivial, a37356, trivial⟩

theorem a37366 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0934.g37366 ⟨a37365, trivial, trivial⟩

theorem a37367 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0934.g37367 ⟨trivial, a37366, trivial⟩

theorem a37368 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0934.g37368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37369 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0934.g37369 ⟨a37368, trivial, trivial⟩

theorem a37370 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0934.g37370 ⟨trivial, trivial, trivial⟩

theorem a37371 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0934.g37371 ⟨trivial, a37370, trivial⟩

theorem a37372 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0934.g37372 ⟨trivial, a37371, trivial⟩

theorem a37373 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0934.g37373 ⟨trivial, a37372, trivial⟩

theorem a37374 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0934.g37374 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37375 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0934.g37375 ⟨a37374, a37373, trivial, trivial⟩

theorem a37376 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0934.g37376 ⟨trivial, a37375, trivial⟩

theorem a37377 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0934.g37377 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37378 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0934.g37378 ⟨a37377, a37376, trivial, trivial, trivial, a37369, trivial⟩

theorem a37379 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0934.g37379 ⟨a37378, a37367, a37354, trivial⟩

theorem a37380 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0934.g37380 ⟨trivial, trivial, trivial⟩

theorem a37381 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0934.g37381 ⟨trivial, trivial, a37380, trivial⟩

theorem a37382 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0934.g37382 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37383 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0934.g37383 ⟨a37382, trivial, trivial, trivial, trivial, trivial⟩

theorem a37384 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0934.g37384 ⟨a37383, trivial, trivial⟩

theorem a37385 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0934.g37385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37386 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0934.g37386 ⟨a37385, trivial, trivial, trivial, trivial, trivial⟩

theorem a37387 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0934.g37387 ⟨a37386, trivial, trivial⟩

theorem a37388 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0934.g37388 ⟨trivial, a37387, trivial⟩

theorem a37389 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0934.g37389 ⟨trivial, trivial, trivial, trivial⟩

theorem a37390 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0934.g37390 ⟨trivial, trivial, trivial, trivial⟩

theorem a37391 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0934.g37391 ⟨trivial, a37390, trivial⟩

theorem a37392 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0934.g37392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37393 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0934.g37393 ⟨a37392, a37391, trivial, trivial, trivial, a37389, trivial⟩

theorem a37394 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0934.g37394 ⟨a37393, a37388, a37384, trivial⟩

theorem a37395 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0934.g37395 ⟨trivial, a37394, trivial⟩

theorem a37396 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0934.g37396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37397 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0934.g37397 ⟨a37396, trivial, trivial⟩

theorem a37398 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0934.g37398 ⟨trivial, a37397, trivial⟩

theorem a37399 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0934.g37399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37400 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0935.g37400 ⟨a37399, a37398, trivial, trivial, trivial⟩

theorem a37401 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0935.g37401 ⟨trivial, trivial, trivial⟩

theorem a37402 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0935.g37402 ⟨trivial, a37401, trivial⟩

theorem a37403 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0935.g37403 ⟨trivial, a37402, trivial⟩

theorem a37404 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0935.g37404 ⟨trivial, a37403, trivial, trivial⟩

theorem a37405 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0935.g37405 ⟨trivial, trivial, trivial⟩

theorem a37406 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0935.g37406 ⟨trivial, a37405, trivial⟩

theorem a37407 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0935.g37407 ⟨trivial, a37406, trivial⟩

theorem a37408 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0935.g37408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37409 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0935.g37409 ⟨a37408, a37407, trivial, trivial⟩

theorem a37410 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0935.g37410 ⟨trivial, a37409, trivial⟩

theorem a37411 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0935.g37411 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37412 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0935.g37412 ⟨a37411, a37410, trivial, a37404, trivial⟩

theorem a37413 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0935.g37413 ⟨trivial, a37412, trivial⟩

theorem a37414 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0935.g37414 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37415 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0935.g37415 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37416 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0935.g37416 ⟨trivial, a37415, trivial⟩

theorem a37417 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 382 Block0935.g37417 ⟨trivial, a37416, trivial, trivial, trivial, trivial, trivial, trivial, a37414, trivial⟩

theorem a37418 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0935.g37418 ⟨a37417, a37413, trivial, trivial, trivial, trivial, a37400, trivial⟩

theorem a37419 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0935.g37419 ⟨a37418, a37395, a37381, a37379, trivial⟩

theorem a37420 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0935.g37420 ⟨trivial, trivial, trivial, trivial⟩

theorem a37421 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0935.g37421 ⟨a37420, trivial, trivial⟩

theorem a37422 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0935.g37422 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37423 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0935.g37423 ⟨a37422, trivial, trivial⟩

theorem a37424 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0935.g37424 ⟨trivial, a37423, trivial⟩

theorem a37425 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0935.g37425 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37426 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0935.g37426 ⟨a37425, a37424, trivial⟩

theorem a37427 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0935.g37427 ⟨trivial, a37426, trivial⟩

theorem a37428 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0935.g37428 ⟨trivial, trivial, trivial, trivial⟩

theorem a37429 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0935.g37429 ⟨trivial, a37428, trivial⟩

theorem a37430 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0935.g37430 ⟨trivial, a37429, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37431 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0935.g37431 ⟨a37430, a37427, trivial, trivial, trivial⟩

theorem a37432 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0935.g37432 ⟨a37431, trivial, trivial⟩

theorem a37433 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0935.g37433 ⟨trivial, trivial, trivial⟩

theorem a37434 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0935.g37434 ⟨trivial, a37433, trivial⟩

theorem a37435 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0935.g37435 ⟨trivial, trivial, a37434, trivial⟩

theorem a37436 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0935.g37436 ⟨trivial, trivial, trivial⟩

theorem a37437 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0935.g37437 ⟨trivial, a37436, trivial⟩

theorem a37438 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0935.g37438 ⟨trivial, a37437, trivial⟩

theorem a37439 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0935.g37439 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
