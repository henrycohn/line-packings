module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1232
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1233
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1234
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1235
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0305
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0306
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0307

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a49280 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1232.g49280 ⟨trivial, a49279, trivial⟩

theorem a49281 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1232.g49281 ⟨trivial, trivial, trivial, trivial⟩

theorem a49282 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1232.g49282 ⟨a49281, a49280, trivial⟩

theorem a49283 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1232.g49283 ⟨trivial, trivial, trivial⟩

theorem a49284 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1232.g49284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49285 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1232.g49285 ⟨a49284, a49283, trivial⟩

theorem a49286 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1232.g49286 ⟨trivial, a49285, trivial⟩

theorem a49287 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1232.g49287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49288 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1232.g49288 ⟨a49287, a49286, trivial, trivial, trivial⟩

theorem a49289 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1232.g49289 ⟨trivial, trivial, trivial⟩

theorem a49290 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1232.g49290 ⟨trivial, a49289, trivial⟩

theorem a49291 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1232.g49291 ⟨trivial, a49290, trivial, trivial, trivial⟩

theorem a49292 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1232.g49292 ⟨trivial, a49291, trivial⟩

theorem a49293 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1232.g49293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49294 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1232.g49294 ⟨a49293, a49292, trivial, a49288, trivial⟩

theorem a49295 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1232.g49295 ⟨trivial, a49294, trivial⟩

theorem a49296 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1232.g49296 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49297 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1232.g49297 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49298 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1232.g49298 ⟨trivial, a49297, trivial⟩

theorem a49299 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1232.g49299 ⟨trivial, a49298, trivial, trivial, trivial, a49296, trivial⟩

theorem a49300 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1232.g49300 ⟨trivial, trivial, trivial, trivial⟩

theorem a49301 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1232.g49301 ⟨trivial, a49300, trivial, trivial, trivial⟩

theorem a49302 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1232.g49302 ⟨trivial, a49301, trivial⟩

theorem a49303 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1232.g49303 ⟨trivial, a49302, trivial, trivial, trivial⟩

theorem a49304 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1232.g49304 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49305 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1232.g49305 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49306 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1232.g49306 ⟨trivial, a49305, trivial⟩

theorem a49307 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1232.g49307 ⟨trivial, a49306, trivial, trivial⟩

theorem a49308 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1232.g49308 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49309 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1232.g49309 ⟨trivial, a49308, trivial⟩

theorem a49310 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 8 Block1232.g49310 ⟨trivial, a49309, a49307, a49304, trivial⟩

theorem a49311 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1232.g49311 ⟨trivial, a49310, trivial⟩

theorem a49312 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1232.g49312 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49313 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1232.g49313 ⟨a49312, a49311, trivial, a49303, trivial⟩

theorem a49314 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1232.g49314 ⟨a49313, trivial⟩

theorem a49315 : GoodAt (mkPar 12 5) tab12 [5, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1232.g49315 ⟨trivial, a49314, trivial⟩

theorem a49316 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1232.g49316 ⟨trivial, trivial, trivial⟩

theorem a49317 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1232.g49317 ⟨trivial, a49316, trivial, trivial, trivial, trivial⟩

theorem a49318 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1232.g49318 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49319 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1232.g49319 ⟨trivial, a49318, trivial⟩

theorem a49320 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1233.g49320 ⟨trivial, a49319, trivial, trivial, a49317, trivial⟩

theorem a49321 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1233.g49321 ⟨trivial, a49320, trivial⟩

theorem a49322 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1233.g49322 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49323 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1233.g49323 ⟨a49322, trivial⟩

theorem a49324 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block1233.g49324 ⟨a49323, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49325 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block1233.g49325 ⟨a49324, a49321, a49315, trivial, trivial, trivial, trivial, a49299, trivial⟩

theorem a49326 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block1233.g49326 ⟨a49325, a49295, a49282, a49259, trivial, trivial, trivial, a49249, trivial⟩

theorem a49327 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1233.g49327 ⟨a49326, a49238, a49193, trivial, trivial, trivial, a49174, trivial⟩

theorem a49328 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1233.g49328 ⟨a49327, a49127, trivial, trivial, a49042, trivial⟩

theorem a49329 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1233.g49329 ⟨a49328, a48941, trivial⟩

theorem a49330 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1233.g49330 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49331 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1233.g49331 ⟨a49330, trivial, trivial, trivial, trivial⟩

theorem a49332 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1233.g49332 ⟨a49331, trivial, trivial⟩

theorem a49333 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1233.g49333 ⟨a49332, trivial, trivial⟩

theorem a49334 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1233.g49334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49335 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1233.g49335 ⟨a49334, trivial, trivial, trivial, trivial, trivial⟩

theorem a49336 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1233.g49336 ⟨a49335, trivial, trivial, trivial, trivial⟩

theorem a49337 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1233.g49337 ⟨a49336, a49333, trivial⟩

theorem a49338 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1233.g49338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49339 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1233.g49339 ⟨a49338, trivial, trivial, trivial⟩

theorem a49340 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1233.g49340 ⟨trivial, trivial, trivial⟩

theorem a49341 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1233.g49341 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49342 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1233.g49342 ⟨a49341, a49340, trivial⟩

theorem a49343 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1233.g49343 ⟨a49342, trivial⟩

theorem a49344 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1233.g49344 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49345 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1233.g49345 ⟨trivial, trivial, trivial, trivial⟩

theorem a49346 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1233.g49346 ⟨a49345, trivial⟩

theorem a49347 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1233.g49347 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49348 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1233.g49348 ⟨a49347, a49346, trivial, trivial, trivial, trivial, a49344, trivial⟩

theorem a49349 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1233.g49349 ⟨a49348, a49343, trivial, trivial, a49339, trivial⟩

theorem a49350 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1233.g49350 ⟨a49349, a49337, trivial⟩

theorem a49351 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1233.g49351 ⟨trivial, trivial, trivial⟩

theorem a49352 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1233.g49352 ⟨trivial, a49351, trivial⟩

theorem a49353 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1233.g49353 ⟨a49352, a49350, trivial⟩

theorem a49354 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1233.g49354 ⟨a49353, a49329, trivial⟩

theorem a49355 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1233.g49355 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49356 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1233.g49356 ⟨trivial, a49355, trivial⟩

theorem a49357 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1233.g49357 ⟨trivial, a49356, trivial, trivial, trivial⟩

theorem a49358 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1233.g49358 ⟨trivial, a49357, trivial⟩

theorem a49359 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1233.g49359 ⟨a49358, trivial⟩

theorem a49360 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1234.g49360 ⟨a49359, trivial, trivial⟩

theorem a49361 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1234.g49361 ⟨a49360, trivial⟩

theorem a49362 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1234.g49362 ⟨a49361, trivial⟩

theorem a49363 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1234.g49363 ⟨trivial, trivial, trivial⟩

theorem a49364 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1234.g49364 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49365 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1234.g49365 ⟨a49364, a49363, trivial⟩

theorem a49366 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1234.g49366 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49367 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1234.g49367 ⟨trivial, a49366, trivial⟩

theorem a49368 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1234.g49368 ⟨trivial, a49367, trivial, trivial⟩

theorem a49369 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1234.g49369 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49370 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1234.g49370 ⟨a49369, a49368, trivial⟩

theorem a49371 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1234.g49371 ⟨a49370, trivial⟩

theorem a49372 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1234.g49372 ⟨trivial, a49371, trivial, trivial, trivial⟩

theorem a49373 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1234.g49373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49374 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1234.g49374 ⟨a49373, trivial, trivial, trivial⟩

theorem a49375 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1234.g49375 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49376 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1234.g49376 ⟨a49375, a49374, trivial⟩

theorem a49377 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1234.g49377 ⟨trivial, trivial, trivial, trivial⟩

theorem a49378 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1234.g49378 ⟨trivial, a49377, trivial⟩

theorem a49379 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1234.g49379 ⟨trivial, a49378, trivial, trivial, trivial, trivial⟩

theorem a49380 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1234.g49380 ⟨a49379, a49376, trivial⟩

theorem a49381 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1234.g49381 ⟨trivial, a49380, trivial⟩

theorem a49382 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1234.g49382 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49383 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1234.g49383 ⟨trivial, a49382, trivial⟩

theorem a49384 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1234.g49384 ⟨trivial, a49383, trivial, trivial⟩

theorem a49385 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1234.g49385 ⟨trivial, trivial, trivial, trivial⟩

theorem a49386 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1234.g49386 ⟨trivial, a49385, trivial⟩

theorem a49387 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1234.g49387 ⟨trivial, a49386, a49384, trivial⟩

theorem a49388 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1234.g49388 ⟨a49387, trivial⟩

theorem a49389 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1234.g49389 ⟨trivial, a49388, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49390 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1234.g49390 ⟨a49389, a49381, a49372, trivial, a49365, trivial⟩

theorem a49391 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1234.g49391 ⟨a49390, trivial, trivial⟩

theorem a49392 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1234.g49392 ⟨a49391, a49362, trivial⟩

theorem a49393 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1234.g49393 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49394 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1234.g49394 ⟨trivial, trivial, trivial, trivial, trivial, a49393, trivial⟩

theorem a49395 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1234.g49395 ⟨trivial, trivial, a49394, trivial⟩

theorem a49396 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1234.g49396 ⟨a49395, trivial⟩

theorem a49397 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1234.g49397 ⟨trivial, a49396, trivial, trivial, trivial, trivial⟩

theorem a49398 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1234.g49398 ⟨a49397, trivial, trivial, trivial⟩

theorem a49399 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1234.g49399 ⟨a49398, trivial, trivial⟩

theorem a49400 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1235.g49400 ⟨trivial, a49399, trivial⟩

theorem a49401 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1235.g49401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49402 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1235.g49402 ⟨a49401, trivial, trivial, trivial⟩

theorem a49403 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1235.g49403 ⟨a49402, a49400, trivial⟩

theorem a49404 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1235.g49404 ⟨trivial, trivial, trivial, trivial⟩

theorem a49405 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1235.g49405 ⟨trivial, a49404, trivial⟩

theorem a49406 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1235.g49406 ⟨trivial, trivial, a49405, trivial⟩

theorem a49407 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1235.g49407 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49408 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1235.g49408 ⟨a49407, trivial, trivial, trivial⟩

theorem a49409 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1235.g49409 ⟨trivial, a49408, trivial⟩

theorem a49410 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1235.g49410 ⟨trivial, a49409, trivial⟩

theorem a49411 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1235.g49411 ⟨trivial, a49410, trivial⟩

theorem a49412 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1235.g49412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49413 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1235.g49413 ⟨a49412, a49411, trivial, trivial, a49406, trivial⟩

theorem a49414 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1235.g49414 ⟨a49413, a49403, trivial⟩

theorem a49415 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1235.g49415 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49416 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1235.g49416 ⟨trivial, trivial, a49415, trivial⟩

theorem a49417 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1235.g49417 ⟨a49416, trivial⟩

theorem a49418 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1235.g49418 ⟨trivial, a49417, trivial, trivial, trivial, trivial⟩

theorem a49419 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1235.g49419 ⟨a49418, trivial, trivial, trivial⟩

theorem a49420 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1235.g49420 ⟨a49419, trivial, trivial⟩

theorem a49421 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1235.g49421 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49422 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1235.g49422 ⟨trivial, a49421, trivial⟩

theorem a49423 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1235.g49423 ⟨trivial, a49422, trivial, trivial, trivial, trivial, trivial⟩

theorem a49424 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1235.g49424 ⟨a49423, trivial, trivial, trivial⟩

theorem a49425 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1235.g49425 ⟨a49424, a49420, trivial⟩

theorem a49426 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1235.g49426 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49427 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1235.g49427 ⟨a49426, trivial, trivial, trivial⟩

theorem a49428 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1235.g49428 ⟨a49427, a49425, trivial⟩

theorem a49429 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1235.g49429 ⟨trivial, trivial, trivial⟩

theorem a49430 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1235.g49430 ⟨trivial, trivial, a49429, trivial⟩

theorem a49431 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1235.g49431 ⟨trivial, trivial, trivial, trivial⟩

theorem a49432 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1235.g49432 ⟨trivial, a49431, trivial⟩

theorem a49433 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1235.g49433 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49434 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1235.g49434 ⟨a49433, a49432, trivial⟩

theorem a49435 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1235.g49435 ⟨trivial, a49434, trivial⟩

theorem a49436 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1235.g49436 ⟨trivial, trivial, trivial, trivial⟩

theorem a49437 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1235.g49437 ⟨trivial, a49436, trivial⟩

theorem a49438 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1235.g49438 ⟨trivial, a49437, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49439 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1235.g49439 ⟨a49438, a49435, trivial, trivial, a49430, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
