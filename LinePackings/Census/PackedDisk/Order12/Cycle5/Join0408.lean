module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1632
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1633
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1634
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1635
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0405
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0406
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0407

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a65280 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1632.g65280 ⟨trivial, a65279, trivial⟩

theorem a65281 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1632.g65281 ⟨trivial, a65280, trivial, trivial, trivial, trivial, a65278, trivial⟩

theorem a65282 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1632.g65282 ⟨a65281, a65277, trivial, a65272, trivial⟩

theorem a65283 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1632.g65283 ⟨trivial, a65282, trivial⟩

theorem a65284 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1632.g65284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65285 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1632.g65285 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65286 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1632.g65286 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65287 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1632.g65287 ⟨trivial, a65286, trivial⟩

theorem a65288 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1632.g65288 ⟨trivial, a65287, trivial, trivial, a65285, trivial⟩

theorem a65289 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1632.g65289 ⟨trivial, a65288, trivial⟩

theorem a65290 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1632.g65290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65291 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1632.g65291 ⟨a65290, a65289, trivial, trivial, trivial, trivial, trivial, a65284, trivial⟩

theorem a65292 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1632.g65292 ⟨a65291, a65283, trivial, trivial, trivial, trivial, trivial, a65268, trivial⟩

theorem a65293 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1632.g65293 ⟨a65292, a65263, trivial, trivial, trivial, trivial, a65233, trivial⟩

theorem a65294 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1632.g65294 ⟨a65293, a65208, trivial, trivial, a65122, trivial⟩

theorem a65295 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1632.g65295 ⟨a65294, a65061, trivial⟩

theorem a65296 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1632.g65296 ⟨trivial, trivial, trivial, trivial⟩

theorem a65297 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1632.g65297 ⟨trivial, a65296, trivial⟩

theorem a65298 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1632.g65298 ⟨a65297, trivial⟩

theorem a65299 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1632.g65299 ⟨trivial, a65298, trivial⟩

theorem a65300 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1632.g65300 ⟨a65299, trivial⟩

theorem a65301 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1632.g65301 ⟨a65300, trivial⟩

theorem a65302 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1632.g65302 ⟨trivial, a65301, trivial⟩

theorem a65303 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1632.g65303 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65304 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1632.g65304 ⟨a65303, trivial, trivial, trivial, trivial⟩

theorem a65305 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1632.g65305 ⟨a65304, a65302, trivial⟩

theorem a65306 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1632.g65306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65307 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1632.g65307 ⟨a65306, trivial, trivial, trivial⟩

theorem a65308 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1632.g65308 ⟨trivial, trivial, trivial⟩

theorem a65309 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1632.g65309 ⟨trivial, trivial, trivial⟩

theorem a65310 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1632.g65310 ⟨trivial, a65309, trivial⟩

theorem a65311 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1632.g65311 ⟨trivial, a65310, trivial, trivial, trivial, trivial⟩

theorem a65312 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1632.g65312 ⟨a65311, a65308, trivial⟩

theorem a65313 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1632.g65313 ⟨trivial, a65312, trivial⟩

theorem a65314 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1632.g65314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65315 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1632.g65315 ⟨trivial, trivial, trivial, trivial⟩

theorem a65316 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1632.g65316 ⟨trivial, a65315, trivial⟩

theorem a65317 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1632.g65317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65318 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1632.g65318 ⟨a65317, a65316, trivial, trivial, trivial, trivial, a65314, trivial⟩

theorem a65319 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1632.g65319 ⟨a65318, a65313, trivial, trivial, a65307, trivial⟩

theorem a65320 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1633.g65320 ⟨a65319, a65305, trivial⟩

theorem a65321 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1633.g65321 ⟨trivial, trivial, trivial⟩

theorem a65322 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1633.g65322 ⟨trivial, a65321, trivial⟩

theorem a65323 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1633.g65323 ⟨a65322, a65320, trivial⟩

theorem a65324 : GoodAt (mkPar 12 5) tab12 [1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1633.g65324 ⟨a65323, a65295, trivial⟩

theorem a65325 : GoodAt (mkPar 12 5) tab12 [3, 1] :=
  good_split _ _ 300 _ 2 0 Block1633.g65325 ⟨a65324, a64913, trivial⟩

theorem a65326 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1633.g65326 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65327 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1633.g65327 ⟨a65326, trivial, trivial, trivial⟩

theorem a65328 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1633.g65328 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65329 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1633.g65329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65330 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1633.g65330 ⟨a65329, trivial, trivial, trivial, a65328, trivial⟩

theorem a65331 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1633.g65331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65332 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1633.g65332 ⟨a65331, trivial, a65330, trivial⟩

theorem a65333 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1633.g65333 ⟨trivial, trivial, trivial⟩

theorem a65334 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1633.g65334 ⟨trivial, a65333, trivial⟩

theorem a65335 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1633.g65335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65336 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1633.g65336 ⟨trivial, trivial, trivial, a65335, trivial⟩

theorem a65337 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1633.g65337 ⟨trivial, trivial, trivial, trivial, trivial, a65336, trivial⟩

theorem a65338 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1633.g65338 ⟨a65337, a65334, trivial, trivial, trivial, a65332, trivial⟩

theorem a65339 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block1633.g65339 ⟨a65338, trivial, a65327, trivial, trivial⟩

theorem a65340 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1633.g65340 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65341 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1633.g65341 ⟨trivial, a65340, trivial⟩

theorem a65342 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1633.g65342 ⟨a65341, a65339, trivial⟩

theorem a65343 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1633.g65343 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65344 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1633.g65344 ⟨trivial, trivial, trivial⟩

theorem a65345 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1633.g65345 ⟨trivial, a65344, a65343, trivial⟩

theorem a65346 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1633.g65346 ⟨a65345, a65342, trivial⟩

theorem a65347 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1633.g65347 ⟨trivial, trivial, trivial⟩

theorem a65348 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1633.g65348 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65349 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block1633.g65349 ⟨a65348, trivial, a65347, trivial, trivial⟩

theorem a65350 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1633.g65350 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65351 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1633.g65351 ⟨trivial, trivial, trivial, trivial, trivial, a65350, trivial⟩

theorem a65352 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1633.g65352 ⟨trivial, trivial, a65351, trivial⟩

theorem a65353 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1633.g65353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65354 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1633.g65354 ⟨trivial, trivial, a65353, trivial⟩

theorem a65355 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1633.g65355 ⟨trivial, a65354, trivial⟩

theorem a65356 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1633.g65356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65357 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1633.g65357 ⟨a65356, a65355, trivial, trivial, trivial, trivial, trivial, a65352, trivial⟩

theorem a65358 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 13 Block1633.g65358 ⟨a65357, trivial, trivial, a65349, trivial, trivial⟩

theorem a65359 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1633.g65359 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65360 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1634.g65360 ⟨trivial, a65359, trivial⟩

theorem a65361 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1634.g65361 ⟨trivial, a65360, trivial⟩

theorem a65362 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1634.g65362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65363 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1634.g65363 ⟨trivial, trivial, a65362, trivial⟩

theorem a65364 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1634.g65364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a65363, trivial⟩

theorem a65365 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1634.g65365 ⟨a65364, a65361, trivial, trivial, trivial, trivial⟩

theorem a65366 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1634.g65366 ⟨trivial, a65365, trivial⟩

theorem a65367 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1634.g65367 ⟨trivial, a65366, trivial⟩

theorem a65368 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1634.g65368 ⟨trivial, trivial, trivial, trivial⟩

theorem a65369 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1634.g65369 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65370 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1634.g65370 ⟨trivial, trivial, a65369, trivial⟩

theorem a65371 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1634.g65371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a65370, trivial⟩

theorem a65372 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block1634.g65372 ⟨a65371, trivial, a65368, trivial, trivial⟩

theorem a65373 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1634.g65373 ⟨trivial, a65372, trivial⟩

theorem a65374 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1634.g65374 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65375 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1634.g65375 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65376 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1634.g65376 ⟨trivial, trivial, a65375, trivial⟩

theorem a65377 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1634.g65377 ⟨trivial, a65376, trivial⟩

theorem a65378 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 45 Block1634.g65378 ⟨trivial, a65377, trivial, trivial, a65374, trivial, trivial⟩

theorem a65379 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1634.g65379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65380 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1634.g65380 ⟨trivial, a65379, trivial⟩

theorem a65381 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1634.g65381 ⟨trivial, a65380, trivial⟩

theorem a65382 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1634.g65382 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65383 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1634.g65383 ⟨trivial, a65382, trivial⟩

theorem a65384 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1634.g65384 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65385 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1634.g65385 ⟨a65384, a65383, a65381, trivial, trivial, trivial, trivial, a65378, trivial⟩

theorem a65386 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1634.g65386 ⟨a65385, a65373, a65367, trivial, trivial, trivial, trivial, a65358, trivial⟩

theorem a65387 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1634.g65387 ⟨a65386, a65346, trivial, trivial, trivial⟩

theorem a65388 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1634.g65388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65389 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1634.g65389 ⟨a65388, trivial, trivial, trivial, trivial⟩

theorem a65390 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1634.g65390 ⟨trivial, a65389, trivial⟩

theorem a65391 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1634.g65391 ⟨a65390, a65387, trivial⟩

theorem a65392 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1634.g65392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65393 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1634.g65393 ⟨trivial, trivial, a65392, trivial⟩

theorem a65394 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1634.g65394 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65395 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block1634.g65395 ⟨trivial, trivial, trivial, a65394, trivial, trivial⟩

theorem a65396 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1634.g65396 ⟨trivial, trivial, trivial, trivial⟩

theorem a65397 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1634.g65397 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65398 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1634.g65398 ⟨trivial, a65397, trivial⟩

theorem a65399 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1634.g65399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65400 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block1635.g65400 ⟨a65399, a65398, trivial, a65396, trivial, trivial, trivial, a65395, trivial⟩

theorem a65401 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1635.g65401 ⟨a65400, a65393, trivial, trivial, trivial⟩

theorem a65402 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1635.g65402 ⟨trivial, trivial, trivial⟩

theorem a65403 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1635.g65403 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65404 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1635.g65404 ⟨trivial, trivial, a65403, trivial⟩

theorem a65405 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1635.g65405 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65406 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1635.g65406 ⟨trivial, a65405, trivial⟩

theorem a65407 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1635.g65407 ⟨trivial, a65406, a65404, trivial⟩

theorem a65408 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1635.g65408 ⟨trivial, trivial, trivial, trivial⟩

theorem a65409 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1635.g65409 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65410 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1635.g65410 ⟨trivial, trivial, a65409, trivial⟩

theorem a65411 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1635.g65411 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a65410, trivial⟩

theorem a65412 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block1635.g65412 ⟨a65411, trivial, a65408, trivial, trivial⟩

theorem a65413 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1635.g65413 ⟨trivial, a65412, trivial⟩

theorem a65414 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1635.g65414 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65415 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block1635.g65415 ⟨trivial, trivial, trivial, a65414, trivial, trivial⟩

theorem a65416 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1635.g65416 ⟨trivial, trivial, trivial, trivial⟩

theorem a65417 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1635.g65417 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65418 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1635.g65418 ⟨trivial, a65417, trivial⟩

theorem a65419 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1635.g65419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65420 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 94 Block1635.g65420 ⟨a65419, a65418, trivial, a65416, trivial, trivial, trivial, trivial, a65415, trivial⟩

theorem a65421 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block1635.g65421 ⟨a65420, a65413, a65407, trivial, trivial, trivial⟩

theorem a65422 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1635.g65422 ⟨trivial, a65421, trivial⟩

theorem a65423 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1635.g65423 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65424 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1635.g65424 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65425 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1635.g65425 ⟨trivial, a65424, trivial⟩

theorem a65426 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1635.g65426 ⟨trivial, a65425, trivial, trivial, trivial, trivial, trivial⟩

theorem a65427 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1635.g65427 ⟨trivial, a65426, trivial⟩

theorem a65428 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1635.g65428 ⟨trivial, a65427, trivial, trivial, trivial, trivial, trivial, a65423, trivial⟩

theorem a65429 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1635.g65429 ⟨a65428, a65422, a65402, trivial, trivial, trivial, a65401, trivial⟩

theorem a65430 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1635.g65430 ⟨a65429, a65391, trivial, trivial⟩

theorem a65431 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1635.g65431 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65432 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1635.g65432 ⟨a65431, trivial, trivial, trivial, trivial⟩

theorem a65433 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1635.g65433 ⟨trivial, a65432, trivial⟩

theorem a65434 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1635.g65434 ⟨trivial, a65433, trivial, trivial⟩

theorem a65435 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1635.g65435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65436 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1635.g65436 ⟨trivial, a65435, trivial⟩

theorem a65437 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1635.g65437 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65438 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block1635.g65438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a65437, trivial⟩

theorem a65439 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1635.g65439 ⟨a65438, a65436, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
