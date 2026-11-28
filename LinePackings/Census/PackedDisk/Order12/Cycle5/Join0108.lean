module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0432
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0433
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0434
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0435
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0107

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a17280 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0432.g17280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17281 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0432.g17281 ⟨trivial, a17280, trivial⟩

theorem a17282 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0432.g17282 ⟨trivial, trivial, trivial, trivial, trivial, a17281, trivial⟩

theorem a17283 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0432.g17283 ⟨trivial, trivial, trivial, a17282, trivial⟩

theorem a17284 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0432.g17284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17285 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0432.g17285 ⟨trivial, trivial, trivial, a17284, trivial⟩

theorem a17286 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0432.g17286 ⟨trivial, a17285, trivial⟩

theorem a17287 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0432.g17287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17288 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0432.g17288 ⟨a17287, a17286, trivial, trivial, trivial, trivial, trivial, a17283, trivial⟩

theorem a17289 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0432.g17289 ⟨a17288, a17279, a17271, a17270, trivial, trivial⟩

theorem a17290 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0432.g17290 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17291 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0432.g17291 ⟨trivial, a17290, trivial⟩

theorem a17292 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0432.g17292 ⟨a17291, a17289, trivial⟩

theorem a17293 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0432.g17293 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17294 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0432.g17294 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17295 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0432.g17295 ⟨trivial, trivial, a17294, trivial⟩

theorem a17296 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0432.g17296 ⟨trivial, a17295, trivial⟩

theorem a17297 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0432.g17297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17298 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0432.g17298 ⟨a17297, a17296, trivial, a17293, trivial, trivial⟩

theorem a17299 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0432.g17299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17300 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0432.g17300 ⟨trivial, trivial, trivial, a17299, trivial⟩

theorem a17301 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0432.g17301 ⟨trivial, a17300, trivial⟩

theorem a17302 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0432.g17302 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17303 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0432.g17303 ⟨a17302, a17301, trivial, trivial, trivial, trivial, trivial⟩

theorem a17304 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0432.g17304 ⟨trivial, a17303, trivial⟩

theorem a17305 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0432.g17305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17306 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0432.g17306 ⟨a17305, a17304, trivial, trivial, trivial, trivial, trivial, a17298, trivial⟩

theorem a17307 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0432.g17307 ⟨a17306, a17292, a17268, trivial, trivial, trivial, a17267, trivial⟩

theorem a17308 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0432.g17308 ⟨a17307, a17249, trivial, trivial⟩

theorem a17309 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0432.g17309 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17310 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0432.g17310 ⟨a17309, trivial, trivial, trivial, trivial⟩

theorem a17311 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0432.g17311 ⟨trivial, a17310, trivial⟩

theorem a17312 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0432.g17312 ⟨trivial, a17311, trivial, trivial⟩

theorem a17313 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0432.g17313 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17314 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0432.g17314 ⟨a17313, trivial, trivial, trivial⟩

theorem a17315 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0432.g17315 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17316 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0432.g17316 ⟨trivial, a17315, trivial⟩

theorem a17317 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0432.g17317 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17318 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0432.g17318 ⟨trivial, a17317, trivial⟩

theorem a17319 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0432.g17319 ⟨trivial, trivial, trivial, trivial, a17318, trivial⟩

theorem a17320 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0433.g17320 ⟨trivial, trivial, trivial, a17319, trivial⟩

theorem a17321 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0433.g17321 ⟨trivial, trivial, trivial⟩

theorem a17322 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0433.g17322 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17323 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0433.g17323 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17324 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0433.g17324 ⟨trivial, trivial, a17323, trivial⟩

theorem a17325 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0433.g17325 ⟨trivial, a17324, trivial⟩

theorem a17326 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0433.g17326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17327 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0433.g17327 ⟨a17326, a17325, a17322, a17321, trivial, trivial, trivial, a17320, trivial⟩

theorem a17328 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0433.g17328 ⟨a17327, a17316, a17314, trivial, trivial⟩

theorem a17329 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0433.g17329 ⟨trivial, a17328, trivial⟩

theorem a17330 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0433.g17330 ⟨trivial, trivial, trivial⟩

theorem a17331 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0433.g17331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17332 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 11 Block0433.g17332 ⟨a17331, trivial, a17330, trivial, trivial, trivial⟩

theorem a17333 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0433.g17333 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17334 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0433.g17334 ⟨trivial, a17333, trivial⟩

theorem a17335 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0433.g17335 ⟨trivial, a17334, trivial, trivial⟩

theorem a17336 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0433.g17336 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17337 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0433.g17337 ⟨trivial, trivial, a17336, trivial⟩

theorem a17338 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0433.g17338 ⟨trivial, a17337, trivial⟩

theorem a17339 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0433.g17339 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17340 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0433.g17340 ⟨a17339, a17338, trivial, trivial, trivial, trivial⟩

theorem a17341 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0433.g17341 ⟨trivial, a17340, trivial⟩

theorem a17342 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0433.g17342 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17343 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 94 Block0433.g17343 ⟨a17342, a17341, trivial, a17335, trivial, trivial, trivial, trivial, a17332, trivial⟩

theorem a17344 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0433.g17344 ⟨a17343, a17329, a17312, trivial, trivial⟩

theorem a17345 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0433.g17345 ⟨trivial, trivial, trivial, trivial⟩

theorem a17346 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0433.g17346 ⟨trivial, trivial, trivial, trivial⟩

theorem a17347 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0433.g17347 ⟨trivial, a17346, trivial⟩

theorem a17348 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0433.g17348 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17349 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0433.g17349 ⟨trivial, trivial, trivial, a17348, trivial⟩

theorem a17350 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0433.g17350 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17351 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0433.g17351 ⟨trivial, a17350, trivial⟩

theorem a17352 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0433.g17352 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17353 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0433.g17353 ⟨a17352, a17351, trivial, trivial, trivial, trivial, trivial, a17349, trivial⟩

theorem a17354 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 9 Block0433.g17354 ⟨a17353, trivial, a17347, a17345, trivial, trivial⟩

theorem a17355 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0433.g17355 ⟨trivial, a17354, trivial⟩

theorem a17356 : GoodAt (mkPar 12 5) tab12 [5, 0, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0433.g17356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17357 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0433.g17357 ⟨a17356, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17358 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0433.g17358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17359 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0433.g17359 ⟨trivial, a17358, trivial⟩

theorem a17360 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0434.g17360 ⟨trivial, a17359, trivial, trivial, trivial, trivial, trivial⟩

theorem a17361 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0434.g17361 ⟨trivial, a17360, trivial⟩

theorem a17362 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0434.g17362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17363 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0434.g17363 ⟨a17362, a17361, trivial, trivial, trivial, trivial, trivial, a17357, trivial⟩

theorem a17364 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0434.g17364 ⟨a17363, a17355, trivial, trivial, trivial⟩

theorem a17365 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0434.g17365 ⟨trivial, a17364, trivial⟩

theorem a17366 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0434.g17366 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17367 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0434.g17367 ⟨trivial, trivial, trivial, trivial⟩

theorem a17368 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0434.g17368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17369 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0434.g17369 ⟨a17368, trivial, trivial, trivial, trivial, trivial⟩

theorem a17370 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0434.g17370 ⟨trivial, a17369, trivial⟩

theorem a17371 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0434.g17371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17372 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0434.g17372 ⟨a17371, a17370, a17367, a17366, trivial, trivial⟩

theorem a17373 : GoodAt (mkPar 12 5) tab12 [5, 0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0434.g17373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17374 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0434.g17374 ⟨a17373, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17375 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0434.g17375 ⟨trivial, a17374, trivial⟩

theorem a17376 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0434.g17376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17377 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0434.g17377 ⟨a17376, a17375, trivial, trivial, trivial, trivial⟩

theorem a17378 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0434.g17378 ⟨trivial, a17377, trivial⟩

theorem a17379 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0434.g17379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17380 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0434.g17380 ⟨a17379, a17378, trivial, trivial, trivial, trivial, trivial, a17372, trivial⟩

theorem a17381 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0434.g17381 ⟨a17380, a17365, trivial, trivial, a17344, trivial⟩

theorem a17382 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0434.g17382 ⟨a17381, a17308, trivial⟩

theorem a17383 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0434.g17383 ⟨a17382, trivial⟩

theorem a17384 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0434.g17384 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17385 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0434.g17385 ⟨a17384, trivial, trivial, trivial, trivial⟩

theorem a17386 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0434.g17386 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17387 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0434.g17387 ⟨trivial, trivial, trivial, trivial, trivial, a17386, trivial⟩

theorem a17388 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0434.g17388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17389 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0434.g17389 ⟨a17388, trivial, trivial, a17387, trivial⟩

theorem a17390 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0434.g17390 ⟨trivial, a17389, trivial⟩

theorem a17391 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0434.g17391 ⟨trivial, a17390, trivial⟩

theorem a17392 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0434.g17392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17393 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0434.g17393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a17392, trivial⟩

theorem a17394 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0434.g17394 ⟨trivial, trivial, trivial, trivial, a17393, trivial⟩

theorem a17395 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0434.g17395 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17396 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0434.g17396 ⟨trivial, a17395, trivial⟩

theorem a17397 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0434.g17397 ⟨trivial, a17396, trivial⟩

theorem a17398 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0434.g17398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17399 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0434.g17399 ⟨trivial, trivial, trivial, a17398, trivial⟩

theorem a17400 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0435.g17400 ⟨trivial, a17399, trivial⟩

theorem a17401 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0435.g17401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17402 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0435.g17402 ⟨a17401, a17400, a17397, trivial, trivial, trivial, trivial, a17394, trivial⟩

theorem a17403 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0435.g17403 ⟨a17402, a17391, a17385, trivial, trivial⟩

theorem a17404 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0435.g17404 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17405 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0435.g17405 ⟨trivial, a17404, trivial⟩

theorem a17406 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0435.g17406 ⟨a17405, a17403, trivial⟩

theorem a17407 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0435.g17407 ⟨trivial, trivial, trivial, trivial⟩

theorem a17408 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0435.g17408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17409 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0435.g17409 ⟨a17408, a17407, trivial, trivial, trivial⟩

theorem a17410 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0435.g17410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17411 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0435.g17411 ⟨trivial, trivial, trivial, a17410, trivial⟩

theorem a17412 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0435.g17412 ⟨trivial, a17411, trivial⟩

theorem a17413 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0435.g17413 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17414 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0435.g17414 ⟨a17413, a17412, trivial, trivial, trivial, trivial⟩

theorem a17415 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0435.g17415 ⟨trivial, a17414, trivial⟩

theorem a17416 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0435.g17416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17417 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0435.g17417 ⟨a17416, a17415, trivial, trivial, trivial, trivial, a17409, trivial⟩

theorem a17418 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0435.g17418 ⟨a17417, a17406, trivial, trivial⟩

theorem a17419 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0435.g17419 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17420 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0435.g17420 ⟨trivial, a17419, trivial⟩

theorem a17421 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0435.g17421 ⟨trivial, a17420, trivial, trivial, trivial⟩

theorem a17422 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0435.g17422 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17423 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0435.g17423 ⟨trivial, a17422, trivial⟩

theorem a17424 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0435.g17424 ⟨trivial, a17423, trivial, trivial, trivial⟩

theorem a17425 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0435.g17425 ⟨trivial, a17424, trivial⟩

theorem a17426 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0435.g17426 ⟨trivial, a17425, trivial, trivial, a17421, trivial⟩

theorem a17427 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0435.g17427 ⟨a17426, a17418, trivial⟩

theorem a17428 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0435.g17428 ⟨a17427, trivial⟩

theorem a17429 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0435.g17429 ⟨a17428, a17383, a17183, trivial⟩

theorem a17430 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0435.g17430 ⟨a17429, trivial⟩

theorem a17431 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0435.g17431 ⟨a17430, trivial⟩

theorem a17432 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0435.g17432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17433 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0435.g17433 ⟨a17432, trivial, trivial⟩

theorem a17434 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0435.g17434 ⟨trivial, trivial, a17433, trivial⟩

theorem a17435 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0435.g17435 ⟨trivial, trivial, trivial⟩

theorem a17436 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0435.g17436 ⟨trivial, trivial, trivial, trivial⟩

theorem a17437 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0435.g17437 ⟨trivial, a17436, trivial⟩

theorem a17438 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0435.g17438 ⟨trivial, a17437, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17439 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0435.g17439 ⟨a17438, a17435, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
