module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0832
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0833
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0834
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0835
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0207

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a33280 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0832.g33280 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33281 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0832.g33281 ⟨trivial, a33280, trivial⟩

theorem a33282 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0832.g33282 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33283 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0832.g33283 ⟨a33282, a33281, trivial, trivial⟩

theorem a33284 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0832.g33284 ⟨trivial, trivial, trivial, trivial⟩

theorem a33285 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0832.g33285 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33286 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0832.g33286 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33287 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0832.g33287 ⟨trivial, a33286, trivial⟩

theorem a33288 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0832.g33288 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33289 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0832.g33289 ⟨a33288, a33287, a33285, trivial, trivial, a33284, trivial⟩

theorem a33290 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0832.g33290 ⟨a33289, a33283, trivial⟩

theorem a33291 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0832.g33291 ⟨trivial, trivial, trivial, trivial⟩

theorem a33292 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0832.g33292 ⟨trivial, trivial, a33291, trivial⟩

theorem a33293 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0832.g33293 ⟨trivial, trivial, trivial, trivial⟩

theorem a33294 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0832.g33294 ⟨trivial, a33293, trivial⟩

theorem a33295 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0832.g33295 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33296 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0832.g33296 ⟨a33295, a33294, trivial, trivial⟩

theorem a33297 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0832.g33297 ⟨trivial, a33296, trivial⟩

theorem a33298 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0832.g33298 ⟨trivial, a33297, trivial⟩

theorem a33299 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0832.g33299 ⟨trivial, trivial, trivial, trivial⟩

theorem a33300 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0832.g33300 ⟨trivial, a33299, trivial⟩

theorem a33301 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0832.g33301 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33302 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0832.g33302 ⟨a33301, a33300, a33298, trivial⟩

theorem a33303 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0832.g33303 ⟨trivial, trivial, trivial, trivial⟩

theorem a33304 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0832.g33304 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33305 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0832.g33305 ⟨a33304, a33303, trivial⟩

theorem a33306 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0832.g33306 ⟨trivial, a33305, trivial⟩

theorem a33307 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0832.g33307 ⟨trivial, a33306, trivial⟩

theorem a33308 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0832.g33308 ⟨trivial, trivial, trivial, trivial⟩

theorem a33309 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0832.g33309 ⟨trivial, trivial, trivial⟩

theorem a33310 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0832.g33310 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33311 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0832.g33311 ⟨a33310, a33309, a33308, trivial⟩

theorem a33312 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0832.g33312 ⟨trivial, trivial, trivial, trivial⟩

theorem a33313 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 5, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0832.g33313 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33314 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 5, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0832.g33314 ⟨trivial, a33313, trivial⟩

theorem a33315 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 5, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0832.g33315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33316 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0832.g33316 ⟨a33315, a33314, trivial, trivial, trivial, a33312, trivial⟩

theorem a33317 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0832.g33317 ⟨a33316, a33311, trivial⟩

theorem a33318 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0832.g33318 ⟨trivial, a33317, trivial⟩

theorem a33319 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0832.g33319 ⟨trivial, trivial, trivial, trivial⟩

theorem a33320 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0833.g33320 ⟨trivial, trivial, a33319, trivial⟩

theorem a33321 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0833.g33321 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33322 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0833.g33322 ⟨trivial, a33321, trivial⟩

theorem a33323 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0833.g33323 ⟨trivial, a33322, trivial⟩

theorem a33324 : GoodAt (mkPar 11 4) tab11 [4, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0833.g33324 ⟨trivial, trivial, a33323, trivial⟩

theorem a33325 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0833.g33325 ⟨trivial, trivial, trivial, trivial⟩

theorem a33326 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0833.g33326 ⟨trivial, a33325, trivial⟩

theorem a33327 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0833.g33327 ⟨trivial, a33326, trivial⟩

theorem a33328 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0833.g33328 ⟨trivial, trivial, trivial, trivial⟩

theorem a33329 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0833.g33329 ⟨trivial, trivial, trivial, trivial⟩

theorem a33330 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0833.g33330 ⟨trivial, a33329, trivial⟩

theorem a33331 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0833.g33331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33332 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0833.g33332 ⟨a33331, a33330, a33328, trivial⟩

theorem a33333 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0833.g33333 ⟨trivial, a33332, trivial⟩

theorem a33334 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0833.g33334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33335 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0833.g33335 ⟨a33334, a33333, a33327, a33324, trivial, trivial, trivial, a33320, trivial⟩

theorem a33336 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0833.g33336 ⟨a33335, a33318, a33307, a33302, a33292, trivial, a33290, trivial⟩

theorem a33337 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0833.g33337 ⟨a33336, a33279, trivial, trivial⟩

theorem a33338 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0833.g33338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33339 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0833.g33339 ⟨a33338, trivial, trivial, trivial⟩

theorem a33340 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0833.g33340 ⟨trivial, a33339, trivial⟩

theorem a33341 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0833.g33341 ⟨a33340, a33337, trivial⟩

theorem a33342 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0833.g33342 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33343 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0833.g33343 ⟨trivial, trivial, a33342, trivial⟩

theorem a33344 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0833.g33344 ⟨trivial, trivial, trivial, trivial⟩

theorem a33345 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0833.g33345 ⟨trivial, a33344, trivial⟩

theorem a33346 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0833.g33346 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33347 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0833.g33347 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33348 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0833.g33348 ⟨trivial, trivial, trivial, trivial⟩

theorem a33349 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0833.g33349 ⟨trivial, trivial, a33348, trivial⟩

theorem a33350 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0833.g33350 ⟨trivial, a33349, trivial⟩

theorem a33351 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0833.g33351 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33352 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 22 Block0833.g33352 ⟨a33351, a33350, a33347, trivial, a33346, trivial, trivial, a33345, trivial⟩

theorem a33353 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0833.g33353 ⟨a33352, a33343, trivial, trivial⟩

theorem a33354 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0833.g33354 ⟨trivial, trivial, trivial⟩

theorem a33355 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0833.g33355 ⟨trivial, a33354, trivial, trivial⟩

theorem a33356 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0833.g33356 ⟨trivial, trivial, a33355, trivial⟩

theorem a33357 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0833.g33357 ⟨trivial, trivial, trivial⟩

theorem a33358 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0833.g33358 ⟨trivial, a33357, trivial⟩

theorem a33359 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0833.g33359 ⟨trivial, a33358, trivial, trivial⟩

theorem a33360 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0834.g33360 ⟨trivial, a33359, trivial⟩

theorem a33361 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0834.g33361 ⟨trivial, a33360, a33356, trivial⟩

theorem a33362 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0834.g33362 ⟨trivial, trivial, trivial⟩

theorem a33363 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0834.g33363 ⟨trivial, a33362, trivial⟩

theorem a33364 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0834.g33364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33365 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0834.g33365 ⟨a33364, a33363, trivial, trivial, trivial⟩

theorem a33366 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0834.g33366 ⟨trivial, trivial, a33365, trivial⟩

theorem a33367 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0834.g33367 ⟨trivial, trivial, trivial, trivial⟩

theorem a33368 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0834.g33368 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33369 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0834.g33369 ⟨trivial, a33368, trivial⟩

theorem a33370 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0834.g33370 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33371 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0834.g33371 ⟨a33370, a33369, trivial, trivial⟩

theorem a33372 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0834.g33372 ⟨trivial, trivial, trivial, trivial⟩

theorem a33373 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0834.g33373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33374 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 30 Block0834.g33374 ⟨a33373, trivial, trivial, trivial, trivial, a33372, trivial⟩

theorem a33375 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0834.g33375 ⟨a33374, a33371, trivial⟩

theorem a33376 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0834.g33376 ⟨trivial, a33375, trivial⟩

theorem a33377 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0834.g33377 ⟨trivial, trivial, trivial, trivial⟩

theorem a33378 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0834.g33378 ⟨trivial, a33377, trivial⟩

theorem a33379 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0834.g33379 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33380 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0834.g33380 ⟨trivial, trivial, trivial, trivial⟩

theorem a33381 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0834.g33381 ⟨trivial, a33380, trivial⟩

theorem a33382 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0834.g33382 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33383 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 54 Block0834.g33383 ⟨a33382, a33381, trivial, trivial, a33379, trivial, trivial, a33378, trivial⟩

theorem a33384 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0834.g33384 ⟨a33383, a33376, a33367, trivial, trivial⟩

theorem a33385 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0834.g33385 ⟨trivial, a33384, trivial⟩

theorem a33386 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0834.g33386 ⟨trivial, trivial, trivial⟩

theorem a33387 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0834.g33387 ⟨trivial, a33386, trivial⟩

theorem a33388 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0834.g33388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33389 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0834.g33389 ⟨a33388, a33387, trivial, trivial, trivial⟩

theorem a33390 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0834.g33390 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33391 : GoodAt (mkPar 11 4) tab11 [2, 4, 5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0834.g33391 ⟨trivial, a33390, trivial⟩

theorem a33392 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0834.g33392 ⟨trivial, a33391, trivial, trivial, trivial⟩

theorem a33393 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0834.g33393 ⟨trivial, trivial, trivial, trivial⟩

theorem a33394 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 6, 5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0834.g33394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33395 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0834.g33395 ⟨a33394, a33393, trivial⟩

theorem a33396 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0834.g33396 ⟨trivial, a33395, trivial⟩

theorem a33397 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0834.g33397 ⟨trivial, a33396, trivial, trivial, trivial, trivial⟩

theorem a33398 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0834.g33398 ⟨trivial, a33397, trivial⟩

theorem a33399 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0834.g33399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33400 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 46 Block0835.g33400 ⟨a33399, a33398, trivial, a33392, trivial, trivial, trivial, a33389, trivial⟩

theorem a33401 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0835.g33401 ⟨a33400, a33385, a33366, a33361, trivial, a33353, trivial⟩

theorem a33402 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0835.g33402 ⟨a33401, a33341, a33270, trivial⟩

theorem a33403 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0835.g33403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33404 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0835.g33404 ⟨a33403, trivial, trivial, trivial⟩

theorem a33405 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0835.g33405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33406 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0835.g33406 ⟨a33405, trivial, trivial, trivial⟩

theorem a33407 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0835.g33407 ⟨trivial, a33406, trivial⟩

theorem a33408 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0835.g33408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33409 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0835.g33409 ⟨a33408, a33407, a33404, trivial⟩

theorem a33410 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0835.g33410 ⟨trivial, a33409, trivial⟩

theorem a33411 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0835.g33411 ⟨a33410, a33402, trivial⟩

theorem a33412 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0835.g33412 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33413 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0835.g33413 ⟨trivial, trivial, a33412, trivial⟩

theorem a33414 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0835.g33414 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33415 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 61 Block0835.g33415 ⟨trivial, trivial, trivial, trivial, a33414, trivial, trivial⟩

theorem a33416 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0835.g33416 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33417 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0835.g33417 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33418 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0835.g33418 ⟨trivial, trivial, a33417, trivial, trivial⟩

theorem a33419 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0835.g33419 ⟨trivial, a33418, trivial⟩

theorem a33420 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0835.g33420 ⟨trivial, a33419, trivial⟩

theorem a33421 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0835.g33421 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33422 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 19 Block0835.g33422 ⟨a33421, a33420, trivial, a33416, a33415, trivial, trivial, trivial⟩

theorem a33423 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0835.g33423 ⟨a33422, a33413, trivial, trivial⟩

theorem a33424 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0835.g33424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33425 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0835.g33425 ⟨trivial, a33424, trivial⟩

theorem a33426 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0835.g33426 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33427 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0835.g33427 ⟨trivial, a33426, trivial⟩

theorem a33428 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0835.g33428 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33429 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 1, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0835.g33429 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33430 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0835.g33430 ⟨trivial, a33429, trivial⟩

theorem a33431 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0835.g33431 ⟨trivial, a33430, trivial⟩

theorem a33432 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 1, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0835.g33432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33433 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 54 Block0835.g33433 ⟨a33432, a33431, trivial, trivial, a33428, trivial, trivial, a33427, trivial⟩

theorem a33434 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0835.g33434 ⟨a33433, a33425, trivial, trivial⟩

theorem a33435 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0835.g33435 ⟨trivial, a33434, trivial⟩

theorem a33436 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0835.g33436 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33437 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0835.g33437 ⟨a33436, trivial, trivial, trivial⟩

theorem a33438 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0835.g33438 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33439 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 5, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0835.g33439 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
