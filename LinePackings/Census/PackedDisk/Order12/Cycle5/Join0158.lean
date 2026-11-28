module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0632
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0633
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0634
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0635
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0157

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a25280 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 175 Block0632.g25280 ⟨trivial, a25279, trivial, a25274, trivial, trivial, trivial, trivial, trivial⟩

theorem a25281 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0632.g25281 ⟨a25280, a25273, a25264, trivial, trivial, a25260, trivial⟩

theorem a25282 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0632.g25282 ⟨a25281, trivial, trivial⟩

theorem a25283 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0632.g25283 ⟨trivial, trivial, trivial, trivial⟩

theorem a25284 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0632.g25284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25285 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0632.g25285 ⟨a25284, trivial, trivial⟩

theorem a25286 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0632.g25286 ⟨trivial, a25285, trivial⟩

theorem a25287 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0632.g25287 ⟨trivial, a25286, trivial⟩

theorem a25288 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0632.g25288 ⟨trivial, a25287, trivial⟩

theorem a25289 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0632.g25289 ⟨trivial, trivial, trivial⟩

theorem a25290 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0632.g25290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25291 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0632.g25291 ⟨a25290, a25289, trivial⟩

theorem a25292 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0632.g25292 ⟨trivial, a25291, trivial⟩

theorem a25293 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0632.g25293 ⟨trivial, trivial, trivial, trivial⟩

theorem a25294 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0632.g25294 ⟨trivial, a25293, trivial⟩

theorem a25295 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0632.g25295 ⟨trivial, a25294, trivial⟩

theorem a25296 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0632.g25296 ⟨trivial, a25295, trivial⟩

theorem a25297 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0632.g25297 ⟨trivial, trivial, trivial, trivial⟩

theorem a25298 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0632.g25298 ⟨trivial, a25297, trivial⟩

theorem a25299 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 351 Block0632.g25299 ⟨trivial, a25298, trivial, a25296, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25300 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0632.g25300 ⟨a25299, a25292, a25288, trivial, trivial, a25283, trivial⟩

theorem a25301 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0632.g25301 ⟨a25300, trivial, trivial⟩

theorem a25302 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0632.g25302 ⟨trivial, a25301, trivial⟩

theorem a25303 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0632.g25303 ⟨trivial, trivial, trivial⟩

theorem a25304 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0632.g25304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25305 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0632.g25305 ⟨a25304, a25303, trivial⟩

theorem a25306 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0632.g25306 ⟨trivial, a25305, trivial⟩

theorem a25307 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0632.g25307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25308 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0632.g25308 ⟨a25307, a25306, trivial, trivial⟩

theorem a25309 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0632.g25309 ⟨trivial, trivial, trivial⟩

theorem a25310 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0632.g25310 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25311 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0632.g25311 ⟨a25310, a25309, trivial⟩

theorem a25312 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0632.g25312 ⟨trivial, a25311, trivial⟩

theorem a25313 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0632.g25313 ⟨trivial, trivial, trivial, trivial⟩

theorem a25314 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0632.g25314 ⟨trivial, a25313, trivial⟩

theorem a25315 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0632.g25315 ⟨trivial, a25314, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25316 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0632.g25316 ⟨a25315, a25312, trivial, trivial⟩

theorem a25317 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0632.g25317 ⟨trivial, a25316, trivial⟩

theorem a25318 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0632.g25318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25319 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0632.g25319 ⟨a25318, a25317, trivial, trivial, trivial, a25308, trivial⟩

theorem a25320 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0633.g25320 ⟨a25319, a25302, a25282, trivial⟩

theorem a25321 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0633.g25321 ⟨trivial, trivial, trivial, trivial⟩

theorem a25322 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0633.g25322 ⟨trivial, a25321, trivial⟩

theorem a25323 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0633.g25323 ⟨a25322, a25320, trivial⟩

theorem a25324 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0633.g25324 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25325 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0633.g25325 ⟨trivial, trivial, a25324, trivial⟩

theorem a25326 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0633.g25326 ⟨trivial, trivial, trivial⟩

theorem a25327 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0633.g25327 ⟨trivial, a25326, a25325, trivial⟩

theorem a25328 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0633.g25328 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25329 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0633.g25329 ⟨a25328, a25327, trivial⟩

theorem a25330 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0633.g25330 ⟨trivial, trivial, trivial, trivial⟩

theorem a25331 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0633.g25331 ⟨trivial, trivial, trivial, trivial⟩

theorem a25332 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0633.g25332 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25333 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 22 Block0633.g25333 ⟨a25332, trivial, a25331, trivial, trivial, a25330, trivial⟩

theorem a25334 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0633.g25334 ⟨a25333, a25329, trivial⟩

theorem a25335 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0633.g25335 ⟨trivial, a25334, trivial⟩

theorem a25336 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0633.g25336 ⟨trivial, trivial, trivial⟩

theorem a25337 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0633.g25337 ⟨trivial, trivial, trivial⟩

theorem a25338 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0633.g25338 ⟨trivial, trivial, a25337, trivial⟩

theorem a25339 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0633.g25339 ⟨trivial, a25338, trivial⟩

theorem a25340 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0633.g25340 ⟨trivial, a25339, trivial, trivial, trivial, trivial, a25336, trivial⟩

theorem a25341 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0633.g25341 ⟨a25340, a25335, trivial, trivial⟩

theorem a25342 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0633.g25342 ⟨trivial, trivial, trivial⟩

theorem a25343 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0633.g25343 ⟨trivial, a25342, trivial, trivial⟩

theorem a25344 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0633.g25344 ⟨trivial, a25343, trivial⟩

theorem a25345 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0633.g25345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25346 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0633.g25346 ⟨a25345, a25344, trivial⟩

theorem a25347 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0633.g25347 ⟨trivial, a25346, trivial⟩

theorem a25348 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0633.g25348 ⟨trivial, trivial, trivial, trivial⟩

theorem a25349 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0633.g25349 ⟨trivial, a25348, trivial⟩

theorem a25350 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0633.g25350 ⟨trivial, a25349, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25351 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0633.g25351 ⟨a25350, a25347, trivial, trivial⟩

theorem a25352 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0633.g25352 ⟨trivial, a25351, trivial⟩

theorem a25353 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0633.g25353 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25354 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0633.g25354 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25355 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0633.g25355 ⟨trivial, a25354, trivial⟩

theorem a25356 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0633.g25356 ⟨trivial, a25355, trivial, trivial, trivial, trivial, trivial, a25353, trivial⟩

theorem a25357 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0633.g25357 ⟨a25356, a25352, trivial, a25341, trivial⟩

theorem a25358 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0633.g25358 ⟨trivial, trivial, trivial, trivial⟩

theorem a25359 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0633.g25359 ⟨trivial, a25358, trivial⟩

theorem a25360 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0634.g25360 ⟨trivial, a25359, trivial, trivial⟩

theorem a25361 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0634.g25361 ⟨trivial, a25360, trivial⟩

theorem a25362 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0634.g25362 ⟨trivial, trivial, a25361, trivial⟩

theorem a25363 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0634.g25363 ⟨trivial, trivial, trivial, trivial⟩

theorem a25364 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0634.g25364 ⟨trivial, a25363, trivial⟩

theorem a25365 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0634.g25365 ⟨trivial, a25364, trivial⟩

theorem a25366 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0634.g25366 ⟨trivial, a25365, a25362, trivial⟩

theorem a25367 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0634.g25367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25368 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0634.g25368 ⟨a25367, trivial, trivial⟩

theorem a25369 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0634.g25369 ⟨trivial, a25368, trivial⟩

theorem a25370 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0634.g25370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25371 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0634.g25371 ⟨a25370, a25369, trivial, trivial, trivial⟩

theorem a25372 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0634.g25372 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25373 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0634.g25373 ⟨trivial, a25372, trivial⟩

theorem a25374 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0634.g25374 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25375 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0634.g25375 ⟨a25374, a25373, a25371, trivial⟩

theorem a25376 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0634.g25376 ⟨trivial, trivial, trivial, trivial⟩

theorem a25377 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0634.g25377 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25378 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0634.g25378 ⟨a25377, trivial, trivial⟩

theorem a25379 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0634.g25379 ⟨trivial, trivial, trivial, trivial⟩

theorem a25380 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0634.g25380 ⟨trivial, trivial, trivial, trivial⟩

theorem a25381 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0634.g25381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25382 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 46 Block0634.g25382 ⟨a25381, trivial, a25380, trivial, trivial, trivial, a25379, trivial⟩

theorem a25383 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0634.g25383 ⟨a25382, a25378, trivial⟩

theorem a25384 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0634.g25384 ⟨trivial, a25383, trivial⟩

theorem a25385 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0634.g25385 ⟨trivial, trivial, trivial, trivial⟩

theorem a25386 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0634.g25386 ⟨trivial, a25385, trivial⟩

theorem a25387 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0634.g25387 ⟨trivial, a25386, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25388 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0634.g25388 ⟨a25387, a25384, a25376, trivial, trivial⟩

theorem a25389 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0634.g25389 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25390 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0634.g25390 ⟨a25389, trivial, trivial⟩

theorem a25391 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0634.g25391 ⟨trivial, a25390, trivial⟩

theorem a25392 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0634.g25392 ⟨trivial, a25391, trivial⟩

theorem a25393 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0634.g25393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25394 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0634.g25394 ⟨a25393, trivial, trivial⟩

theorem a25395 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0634.g25395 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25396 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0634.g25396 ⟨a25395, a25394, trivial⟩

theorem a25397 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0634.g25397 ⟨trivial, a25396, trivial⟩

theorem a25398 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0634.g25398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25399 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0634.g25399 ⟨a25398, a25397, a25392, trivial, trivial⟩

theorem a25400 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0635.g25400 ⟨trivial, a25399, trivial⟩

theorem a25401 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0635.g25401 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25402 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0635.g25402 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25403 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0635.g25403 ⟨trivial, a25402, trivial⟩

theorem a25404 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0635.g25404 ⟨trivial, a25403, trivial, trivial, trivial, a25401, trivial⟩

theorem a25405 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0635.g25405 ⟨a25404, a25400, a25388, trivial⟩

theorem a25406 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0635.g25406 ⟨trivial, a25405, trivial⟩

theorem a25407 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0635.g25407 ⟨trivial, trivial, trivial, trivial⟩

theorem a25408 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0635.g25408 ⟨a25407, a25406, a25375, trivial⟩

theorem a25409 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0635.g25409 ⟨trivial, trivial, trivial, trivial⟩

theorem a25410 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0635.g25410 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25411 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0635.g25411 ⟨a25410, a25409, trivial⟩

theorem a25412 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0635.g25412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25413 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0635.g25413 ⟨a25412, a25411, trivial⟩

theorem a25414 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0635.g25414 ⟨trivial, a25413, trivial⟩

theorem a25415 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0635.g25415 ⟨trivial, trivial, trivial, trivial⟩

theorem a25416 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0635.g25416 ⟨trivial, a25415, trivial⟩

theorem a25417 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0635.g25417 ⟨trivial, a25416, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25418 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0635.g25418 ⟨a25417, a25414, trivial, trivial⟩

theorem a25419 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0635.g25419 ⟨trivial, trivial, trivial⟩

theorem a25420 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0635.g25420 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25421 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0635.g25421 ⟨a25420, a25419, trivial⟩

theorem a25422 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0635.g25422 ⟨trivial, a25421, trivial⟩

theorem a25423 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0635.g25423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25424 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0635.g25424 ⟨a25423, a25422, trivial, trivial⟩

theorem a25425 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0635.g25425 ⟨trivial, a25424, trivial⟩

theorem a25426 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0635.g25426 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25427 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0635.g25427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a25426, trivial⟩

theorem a25428 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0635.g25428 ⟨a25427, a25425, trivial, a25418, trivial⟩

theorem a25429 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0635.g25429 ⟨trivial, a25428, trivial⟩

theorem a25430 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0635.g25430 ⟨trivial, trivial, trivial, trivial⟩

theorem a25431 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0635.g25431 ⟨trivial, a25430, trivial⟩

theorem a25432 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0635.g25432 ⟨trivial, a25431, trivial⟩

theorem a25433 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0635.g25433 ⟨trivial, a25432, trivial⟩

theorem a25434 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0635.g25434 ⟨trivial, a25433, trivial, trivial, trivial⟩

theorem a25435 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0635.g25435 ⟨trivial, trivial, trivial⟩

theorem a25436 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0635.g25436 ⟨trivial, a25435, trivial⟩

theorem a25437 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0635.g25437 ⟨trivial, a25436, trivial, trivial, trivial⟩

theorem a25438 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0635.g25438 ⟨trivial, a25437, trivial⟩

theorem a25439 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0635.g25439 ⟨trivial, a25438, trivial, trivial, a25434, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
