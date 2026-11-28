module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2132
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2133
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2134
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2135
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0530
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0531
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0532

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a85280 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2132.g85280 ⟨trivial, a85279, trivial⟩

theorem a85281 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2132.g85281 ⟨trivial, a85280, trivial, trivial⟩

theorem a85282 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2132.g85282 ⟨trivial, trivial, trivial, trivial⟩

theorem a85283 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2132.g85283 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85284 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2132.g85284 ⟨a85283, a85282, trivial⟩

theorem a85285 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2132.g85285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85286 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2132.g85286 ⟨a85285, a85284, trivial⟩

theorem a85287 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2132.g85287 ⟨trivial, a85286, trivial⟩

theorem a85288 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2132.g85288 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85289 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2132.g85289 ⟨a85288, a85287, a85281, trivial, trivial⟩

theorem a85290 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2132.g85290 ⟨trivial, a85289, trivial⟩

theorem a85291 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2132.g85291 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85292 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2132.g85292 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85293 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2132.g85293 ⟨trivial, a85292, trivial⟩

theorem a85294 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2132.g85294 ⟨trivial, a85293, trivial, trivial, trivial, trivial, a85291, trivial⟩

theorem a85295 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2132.g85295 ⟨a85294, a85290, a85277, a85276, trivial⟩

theorem a85296 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2132.g85296 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85297 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2132.g85297 ⟨trivial, a85296, trivial⟩

theorem a85298 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2132.g85298 ⟨a85297, a85295, trivial⟩

theorem a85299 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2132.g85299 ⟨trivial, trivial, trivial, trivial⟩

theorem a85300 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2132.g85300 ⟨trivial, a85299, trivial⟩

theorem a85301 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2132.g85301 ⟨trivial, a85300, trivial⟩

theorem a85302 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2132.g85302 ⟨trivial, a85301, trivial⟩

theorem a85303 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2132.g85303 ⟨trivial, a85302, trivial, trivial, trivial⟩

theorem a85304 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2132.g85304 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85305 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2132.g85305 ⟨trivial, a85304, trivial⟩

theorem a85306 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2132.g85306 ⟨trivial, a85305, trivial, trivial, a85303, trivial⟩

theorem a85307 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2132.g85307 ⟨trivial, trivial, trivial, trivial⟩

theorem a85308 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2132.g85308 ⟨trivial, trivial, trivial, trivial⟩

theorem a85309 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2132.g85309 ⟨trivial, a85308, trivial⟩

theorem a85310 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2132.g85310 ⟨trivial, a85309, a85307, trivial⟩

theorem a85311 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2132.g85311 ⟨trivial, trivial, trivial⟩

theorem a85312 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2132.g85312 ⟨trivial, trivial, a85311, trivial⟩

theorem a85313 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2132.g85313 ⟨trivial, a85312, trivial⟩

theorem a85314 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2132.g85314 ⟨trivial, a85313, trivial, trivial, trivial, trivial⟩

theorem a85315 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2132.g85315 ⟨trivial, trivial, trivial, trivial⟩

theorem a85316 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2132.g85316 ⟨trivial, trivial, trivial, trivial⟩

theorem a85317 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2132.g85317 ⟨trivial, a85316, trivial⟩

theorem a85318 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block2132.g85318 ⟨trivial, a85317, a85315, trivial, trivial, trivial⟩

theorem a85319 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2132.g85319 ⟨trivial, a85318, trivial⟩

theorem a85320 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2133.g85320 ⟨trivial, a85319, trivial, trivial, a85314, trivial⟩

theorem a85321 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2133.g85321 ⟨trivial, a85320, trivial⟩

theorem a85322 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2133.g85322 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85323 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2133.g85323 ⟨a85322, trivial⟩

theorem a85324 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block2133.g85324 ⟨a85323, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85325 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 94 Block2133.g85325 ⟨a85324, a85321, trivial, a85310, trivial, trivial, trivial, trivial, a85306, trivial⟩

theorem a85326 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2133.g85326 ⟨a85325, a85298, a85261, a85258, trivial, trivial, trivial, a85251, trivial⟩

theorem a85327 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2133.g85327 ⟨a85326, a85226, a85083, trivial, trivial, a85078, trivial⟩

theorem a85328 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2133.g85328 ⟨a85327, a85000, a84837, trivial⟩

theorem a85329 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2133.g85329 ⟨trivial, trivial, trivial⟩

theorem a85330 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2133.g85330 ⟨trivial, a85329, trivial⟩

theorem a85331 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2133.g85331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85332 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2133.g85332 ⟨a85331, a85330, trivial, trivial⟩

theorem a85333 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2133.g85333 ⟨a85332, trivial, trivial⟩

theorem a85334 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2133.g85334 ⟨trivial, trivial, trivial, trivial⟩

theorem a85335 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2133.g85335 ⟨trivial, a85334, trivial⟩

theorem a85336 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2133.g85336 ⟨trivial, a85335, trivial, trivial, trivial, trivial⟩

theorem a85337 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2133.g85337 ⟨a85336, a85333, trivial⟩

theorem a85338 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2133.g85338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85339 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2133.g85339 ⟨a85338, trivial, trivial, trivial, trivial, trivial⟩

theorem a85340 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2133.g85340 ⟨a85339, trivial, trivial⟩

theorem a85341 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2133.g85341 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85342 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2133.g85342 ⟨a85341, a85340, trivial⟩

theorem a85343 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2133.g85343 ⟨trivial, a85342, trivial⟩

theorem a85344 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2133.g85344 ⟨trivial, trivial, trivial, trivial⟩

theorem a85345 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2133.g85345 ⟨trivial, trivial, trivial⟩

theorem a85346 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2133.g85346 ⟨trivial, a85345, trivial⟩

theorem a85347 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2133.g85347 ⟨trivial, a85346, trivial, trivial⟩

theorem a85348 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2133.g85348 ⟨trivial, trivial, trivial, trivial⟩

theorem a85349 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2133.g85349 ⟨trivial, a85348, trivial⟩

theorem a85350 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2133.g85350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85351 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2133.g85351 ⟨a85350, a85349, a85347, trivial⟩

theorem a85352 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2133.g85352 ⟨trivial, a85351, trivial⟩

theorem a85353 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2133.g85353 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85354 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2133.g85354 ⟨trivial, a85353, trivial⟩

theorem a85355 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2133.g85355 ⟨trivial, a85354, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85356 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2133.g85356 ⟨a85355, a85352, trivial, trivial, trivial, a85344, trivial⟩

theorem a85357 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2133.g85357 ⟨a85356, a85343, a85337, trivial⟩

theorem a85358 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2133.g85358 ⟨trivial, trivial, trivial, trivial⟩

theorem a85359 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2133.g85359 ⟨trivial, a85358, trivial⟩

theorem a85360 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2134.g85360 ⟨a85359, a85357, trivial⟩

theorem a85361 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2134.g85361 ⟨a85360, a85328, trivial⟩

theorem a85362 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2134.g85362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85363 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2134.g85363 ⟨trivial, trivial, trivial, a85362, trivial⟩

theorem a85364 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2134.g85364 ⟨trivial, a85363, trivial⟩

theorem a85365 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2134.g85365 ⟨trivial, a85364, trivial, trivial, trivial, trivial, trivial⟩

theorem a85366 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2134.g85366 ⟨a85365, trivial, trivial, trivial⟩

theorem a85367 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2134.g85367 ⟨trivial, a85366, trivial⟩

theorem a85368 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2134.g85368 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85369 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2134.g85369 ⟨a85368, a85367, trivial⟩

theorem a85370 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2134.g85370 ⟨trivial, a85369, trivial⟩

theorem a85371 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2134.g85371 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85372 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2134.g85372 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85373 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2134.g85373 ⟨trivial, trivial, trivial⟩

theorem a85374 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2134.g85374 ⟨trivial, trivial, a85373, trivial⟩

theorem a85375 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2134.g85375 ⟨trivial, a85374, trivial⟩

theorem a85376 : GoodAt (mkPar 12 5) tab12 [6, 2, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2134.g85376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85377 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 19 Block2134.g85377 ⟨a85376, a85375, trivial, a85372, a85371, trivial, trivial, trivial⟩

theorem a85378 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2134.g85378 ⟨a85377, a85370, trivial, trivial⟩

theorem a85379 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2134.g85379 ⟨a85378, trivial, trivial⟩

theorem a85380 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2134.g85380 ⟨trivial, trivial, trivial, trivial⟩

theorem a85381 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2134.g85381 ⟨trivial, a85380, trivial⟩

theorem a85382 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2134.g85382 ⟨trivial, trivial, a85381, trivial⟩

theorem a85383 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2134.g85383 ⟨trivial, trivial, trivial, trivial⟩

theorem a85384 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2134.g85384 ⟨trivial, a85383, trivial⟩

theorem a85385 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2134.g85385 ⟨trivial, a85384, trivial, trivial, trivial, trivial, trivial⟩

theorem a85386 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2134.g85386 ⟨a85385, trivial, trivial, trivial⟩

theorem a85387 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2134.g85387 ⟨trivial, a85386, trivial⟩

theorem a85388 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2134.g85388 ⟨trivial, a85387, trivial⟩

theorem a85389 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2134.g85389 ⟨trivial, a85388, trivial⟩

theorem a85390 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2134.g85390 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85391 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2134.g85391 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85392 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2134.g85392 ⟨trivial, a85391, trivial⟩

theorem a85393 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2134.g85393 ⟨trivial, a85392, trivial, trivial⟩

theorem a85394 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2134.g85394 ⟨trivial, a85393, trivial⟩

theorem a85395 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2134.g85395 ⟨trivial, a85394, trivial⟩

theorem a85396 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2134.g85396 ⟨trivial, a85395, trivial⟩

theorem a85397 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2134.g85397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85398 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 190 Block2134.g85398 ⟨a85397, trivial, a85396, trivial, trivial, trivial, trivial, trivial, a85390, trivial⟩

theorem a85399 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2134.g85399 ⟨a85398, a85389, trivial, trivial, a85382, trivial⟩

theorem a85400 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2135.g85400 ⟨a85399, trivial, trivial⟩

theorem a85401 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2135.g85401 ⟨trivial, a85400, trivial⟩

theorem a85402 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2135.g85402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85403 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2135.g85403 ⟨a85402, trivial, trivial⟩

theorem a85404 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2135.g85404 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85405 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2135.g85405 ⟨a85404, trivial, trivial, trivial⟩

theorem a85406 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2135.g85406 ⟨trivial, a85405, trivial⟩

theorem a85407 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2135.g85407 ⟨trivial, a85406, trivial⟩

theorem a85408 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2135.g85408 ⟨trivial, a85407, trivial⟩

theorem a85409 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2135.g85409 ⟨trivial, trivial, trivial⟩

theorem a85410 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2135.g85410 ⟨trivial, a85409, trivial, trivial, trivial, trivial, trivial⟩

theorem a85411 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2135.g85411 ⟨a85410, a85408, trivial, trivial⟩

theorem a85412 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2135.g85412 ⟨trivial, a85411, trivial⟩

theorem a85413 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2135.g85413 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85414 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2135.g85414 ⟨trivial, a85413, trivial⟩

theorem a85415 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2135.g85415 ⟨trivial, a85414, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85416 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2135.g85416 ⟨a85415, a85412, trivial, trivial, trivial, a85403, trivial⟩

theorem a85417 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2135.g85417 ⟨a85416, a85401, a85379, trivial⟩

theorem a85418 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2135.g85418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85419 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2135.g85419 ⟨a85418, trivial, trivial, trivial, trivial⟩

theorem a85420 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2135.g85420 ⟨a85419, trivial, trivial⟩

theorem a85421 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2135.g85421 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85422 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2135.g85422 ⟨a85421, a85420, trivial⟩

theorem a85423 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2135.g85423 ⟨trivial, trivial, a85422, trivial⟩

theorem a85424 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2135.g85424 ⟨trivial, trivial, trivial, trivial⟩

theorem a85425 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2135.g85425 ⟨trivial, trivial, a85424, trivial⟩

theorem a85426 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2135.g85426 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85427 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2135.g85427 ⟨a85426, a85425, trivial⟩

theorem a85428 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2135.g85428 ⟨trivial, a85427, trivial⟩

theorem a85429 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2135.g85429 ⟨trivial, trivial, trivial, trivial⟩

theorem a85430 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2135.g85430 ⟨trivial, a85429, trivial⟩

theorem a85431 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2135.g85431 ⟨trivial, a85430, trivial⟩

theorem a85432 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2135.g85432 ⟨trivial, a85431, trivial⟩

theorem a85433 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2135.g85433 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85434 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2135.g85434 ⟨trivial, trivial, trivial, a85433, trivial⟩

theorem a85435 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2135.g85435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85436 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2135.g85436 ⟨trivial, trivial, trivial⟩

theorem a85437 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2135.g85437 ⟨trivial, a85436, trivial, trivial⟩

theorem a85438 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2135.g85438 ⟨trivial, a85437, trivial⟩

theorem a85439 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2135.g85439 ⟨trivial, a85438, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
