module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2532
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2533
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2534
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2535
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0632

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a101280 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block2532.g101280 ⟨a101279, trivial, a101277, a101275, trivial⟩

theorem a101281 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2532.g101281 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101282 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2532.g101282 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101283 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2532.g101283 ⟨trivial, trivial, trivial, a101282, trivial⟩

theorem a101284 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2532.g101284 ⟨trivial, trivial, trivial, a101283, trivial⟩

theorem a101285 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2532.g101285 ⟨trivial, trivial, trivial, trivial⟩

theorem a101286 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2532.g101286 ⟨trivial, trivial, trivial, trivial⟩

theorem a101287 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2532.g101287 ⟨trivial, a101286, trivial⟩

theorem a101288 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2532.g101288 ⟨trivial, a101287, trivial⟩

theorem a101289 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block2532.g101289 ⟨trivial, trivial, a101288, a101285, trivial⟩

theorem a101290 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2532.g101290 ⟨trivial, trivial, trivial, trivial⟩

theorem a101291 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2532.g101291 ⟨trivial, a101290, trivial⟩

theorem a101292 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2532.g101292 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101293 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 510 Block2532.g101293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a101292, trivial⟩

theorem a101294 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2532.g101294 ⟨a101293, a101291, a101289, a101284, a101281, trivial, trivial, a101280, trivial⟩

theorem a101295 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2532.g101295 ⟨a101294, a101274, trivial, trivial⟩

theorem a101296 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2532.g101296 ⟨trivial, trivial, trivial⟩

theorem a101297 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2532.g101297 ⟨a101296, a101295, trivial⟩

theorem a101298 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2532.g101298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101299 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2532.g101299 ⟨trivial, trivial, trivial, a101298, trivial⟩

theorem a101300 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2532.g101300 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101301 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2532.g101301 ⟨a101300, a101299, trivial, trivial⟩

theorem a101302 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2532.g101302 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101303 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2532.g101303 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101304 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2532.g101304 ⟨trivial, trivial, a101303, trivial⟩

theorem a101305 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2532.g101305 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101306 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2532.g101306 ⟨trivial, a101305, trivial⟩

theorem a101307 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2532.g101307 ⟨trivial, a101306, a101304, trivial, trivial⟩

theorem a101308 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2532.g101308 ⟨trivial, trivial, trivial, trivial⟩

theorem a101309 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2532.g101309 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101310 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2532.g101310 ⟨trivial, trivial, trivial, a101309, trivial⟩

theorem a101311 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2532.g101311 ⟨trivial, trivial, trivial, trivial⟩

theorem a101312 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2532.g101312 ⟨trivial, a101311, trivial⟩

theorem a101313 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2532.g101313 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101314 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2532.g101314 ⟨a101313, a101312, a101310, trivial, trivial⟩

theorem a101315 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2532.g101315 ⟨trivial, a101314, trivial⟩

theorem a101316 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2532.g101316 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101317 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2532.g101317 ⟨a101316, a101315, a101308, a101307, a101302, trivial, trivial, a101301, trivial⟩

theorem a101318 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2532.g101318 ⟨a101317, a101297, a101265, trivial, trivial⟩

theorem a101319 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2532.g101319 ⟨trivial, trivial, trivial, trivial⟩

theorem a101320 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2533.g101320 ⟨trivial, a101319, trivial⟩

theorem a101321 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2533.g101321 ⟨trivial, a101320, trivial⟩

theorem a101322 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2533.g101322 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101323 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2533.g101323 ⟨a101322, a101321, trivial, trivial⟩

theorem a101324 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2533.g101324 ⟨a101323, trivial⟩

theorem a101325 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2533.g101325 ⟨trivial, a101324, trivial⟩

theorem a101326 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2533.g101326 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101327 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2533.g101327 ⟨a101326, trivial⟩

theorem a101328 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2533.g101328 ⟨trivial, a101327, trivial⟩

theorem a101329 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2533.g101329 ⟨trivial, a101328, trivial, trivial, trivial, trivial, trivial⟩

theorem a101330 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2533.g101330 ⟨a101329, a101325, trivial, trivial⟩

theorem a101331 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2533.g101331 ⟨trivial, trivial, a101330, trivial⟩

theorem a101332 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2533.g101332 ⟨trivial, trivial, trivial⟩

theorem a101333 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2533.g101333 ⟨trivial, a101332, trivial⟩

theorem a101334 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2533.g101334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101335 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2533.g101335 ⟨a101334, a101333, trivial, trivial⟩

theorem a101336 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2533.g101336 ⟨trivial, trivial, trivial, trivial⟩

theorem a101337 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2533.g101337 ⟨trivial, a101336, trivial⟩

theorem a101338 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2533.g101338 ⟨trivial, a101337, trivial⟩

theorem a101339 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2533.g101339 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101340 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2533.g101340 ⟨a101339, a101338, trivial, trivial⟩

theorem a101341 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2533.g101341 ⟨trivial, a101340, trivial⟩

theorem a101342 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2533.g101342 ⟨trivial, a101341, a101335, trivial⟩

theorem a101343 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2533.g101343 ⟨trivial, trivial, trivial, trivial⟩

theorem a101344 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2533.g101344 ⟨trivial, a101343, trivial⟩

theorem a101345 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2533.g101345 ⟨trivial, a101344, trivial⟩

theorem a101346 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2533.g101346 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101347 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2533.g101347 ⟨a101346, a101345, trivial, trivial⟩

theorem a101348 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2533.g101348 ⟨trivial, a101347, trivial⟩

theorem a101349 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2533.g101349 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101350 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2533.g101350 ⟨a101349, a101348, a101342, trivial⟩

theorem a101351 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2533.g101351 ⟨trivial, trivial, trivial, trivial⟩

theorem a101352 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2533.g101352 ⟨trivial, trivial, trivial, trivial⟩

theorem a101353 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2533.g101353 ⟨a101352, trivial⟩

theorem a101354 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2533.g101354 ⟨trivial, a101353, trivial, a101351, trivial⟩

theorem a101355 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2533.g101355 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101356 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2533.g101356 ⟨a101355, a101354, trivial⟩

theorem a101357 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2533.g101357 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101358 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2533.g101358 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101359 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2533.g101359 ⟨a101358, trivial, trivial, a101357, trivial⟩

theorem a101360 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2534.g101360 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101361 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2534.g101361 ⟨trivial, trivial, a101360, trivial⟩

theorem a101362 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2534.g101362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101363 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2534.g101363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101364 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 78 Block2534.g101364 ⟨a101363, trivial, a101362, a101361, trivial, trivial, trivial, a101359, trivial⟩

theorem a101365 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2534.g101365 ⟨a101364, a101356, trivial, trivial⟩

theorem a101366 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2534.g101366 ⟨trivial, a101365, trivial⟩

theorem a101367 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2534.g101367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101368 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2534.g101368 ⟨a101367, trivial, trivial, trivial, trivial⟩

theorem a101369 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2534.g101369 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101370 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2534.g101370 ⟨trivial, a101369, trivial⟩

theorem a101371 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2534.g101371 ⟨trivial, a101370, trivial, trivial⟩

theorem a101372 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2534.g101372 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101373 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2534.g101373 ⟨trivial, a101372, trivial⟩

theorem a101374 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2534.g101374 ⟨trivial, a101373, a101371, trivial⟩

theorem a101375 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2534.g101375 ⟨trivial, trivial, trivial, trivial⟩

theorem a101376 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2534.g101376 ⟨trivial, trivial, trivial, trivial⟩

theorem a101377 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2534.g101377 ⟨trivial, a101376, trivial⟩

theorem a101378 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2534.g101378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101379 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2534.g101379 ⟨a101378, a101377, trivial, trivial, trivial⟩

theorem a101380 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2534.g101380 ⟨trivial, a101379, trivial⟩

theorem a101381 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2534.g101381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101382 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2534.g101382 ⟨a101381, a101380, a101375, a101374, trivial, trivial, trivial, a101368, trivial⟩

theorem a101383 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2534.g101383 ⟨a101382, a101366, a101350, trivial, trivial⟩

theorem a101384 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2534.g101384 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101385 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2534.g101385 ⟨trivial, a101384, trivial⟩

theorem a101386 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2534.g101386 ⟨a101385, a101383, trivial⟩

theorem a101387 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2534.g101387 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101388 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2534.g101388 ⟨trivial, trivial, trivial, trivial, a101387, trivial⟩

theorem a101389 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2534.g101389 ⟨trivial, trivial, trivial⟩

theorem a101390 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2534.g101390 ⟨trivial, a101389, trivial, trivial, trivial⟩

theorem a101391 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2534.g101391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101392 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2534.g101392 ⟨trivial, trivial, a101391, trivial⟩

theorem a101393 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2534.g101393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101394 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2534.g101394 ⟨a101393, a101392, trivial, trivial⟩

theorem a101395 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2534.g101395 ⟨trivial, a101394, trivial⟩

theorem a101396 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2534.g101396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101397 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2534.g101397 ⟨a101396, a101395, a101390, a101388, trivial, trivial⟩

theorem a101398 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2534.g101398 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101399 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2534.g101399 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101400 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2535.g101400 ⟨trivial, trivial, a101399, trivial⟩

theorem a101401 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2535.g101401 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101402 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2535.g101402 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101403 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2535.g101403 ⟨trivial, trivial, a101402, trivial⟩

theorem a101404 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2535.g101404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101405 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2535.g101405 ⟨a101404, trivial, a101403, trivial, trivial⟩

theorem a101406 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2535.g101406 ⟨trivial, a101405, trivial⟩

theorem a101407 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2535.g101407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101408 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2535.g101408 ⟨a101407, a101406, trivial, a101401, trivial, trivial⟩

theorem a101409 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2535.g101409 ⟨trivial, a101408, trivial⟩

theorem a101410 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2535.g101410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101411 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2535.g101411 ⟨a101410, a101409, a101400, a101398, trivial, trivial, a101397, trivial⟩

theorem a101412 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2535.g101412 ⟨a101411, a101386, a101331, a101318, trivial⟩

theorem a101413 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2535.g101413 ⟨trivial, trivial, trivial, trivial⟩

theorem a101414 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2535.g101414 ⟨trivial, a101413, trivial⟩

theorem a101415 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2535.g101415 ⟨trivial, a101414, trivial, trivial, trivial⟩

theorem a101416 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2535.g101416 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101417 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2535.g101417 ⟨trivial, a101416, trivial⟩

theorem a101418 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2535.g101418 ⟨trivial, a101417, trivial, a101415, trivial⟩

theorem a101419 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2535.g101419 ⟨trivial, a101418, trivial⟩

theorem a101420 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2535.g101420 ⟨a101419, a101412, trivial⟩

theorem a101421 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2535.g101421 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101422 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2535.g101422 ⟨trivial, trivial, trivial, a101421, trivial, trivial⟩

theorem a101423 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2535.g101423 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101424 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2535.g101424 ⟨trivial, trivial, a101423, trivial⟩

theorem a101425 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2535.g101425 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101426 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2535.g101426 ⟨a101425, a101424, trivial, trivial⟩

theorem a101427 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2535.g101427 ⟨trivial, a101426, trivial⟩

theorem a101428 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2535.g101428 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101429 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2535.g101429 ⟨a101428, a101427, a101422, trivial, trivial⟩

theorem a101430 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2535.g101430 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101431 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2535.g101431 ⟨trivial, trivial, trivial, trivial⟩

theorem a101432 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2535.g101432 ⟨trivial, trivial, a101431, trivial⟩

theorem a101433 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2535.g101433 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101434 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2535.g101434 ⟨trivial, trivial, trivial, a101433, trivial⟩

theorem a101435 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2535.g101435 ⟨trivial, trivial, trivial, trivial⟩

theorem a101436 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2535.g101436 ⟨trivial, a101435, trivial⟩

theorem a101437 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2535.g101437 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101438 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2535.g101438 ⟨a101437, a101436, a101434, trivial, trivial⟩

theorem a101439 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2535.g101439 ⟨trivial, a101438, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
