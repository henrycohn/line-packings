module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2332
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2333
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2334
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2335
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0582

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a93280 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2332.g93280 ⟨a93279, a93273, trivial, trivial⟩

theorem a93281 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2332.g93281 ⟨trivial, a93280, trivial⟩

theorem a93282 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2332.g93282 ⟨trivial, trivial, trivial, trivial⟩

theorem a93283 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2332.g93283 ⟨a93282, a93281, trivial⟩

theorem a93284 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2332.g93284 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93285 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2332.g93285 ⟨trivial, a93284, trivial⟩

theorem a93286 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2332.g93286 ⟨trivial, trivial, trivial, trivial⟩

theorem a93287 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2332.g93287 ⟨trivial, a93286, trivial⟩

theorem a93288 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2332.g93288 ⟨trivial, a93287, trivial⟩

theorem a93289 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2332.g93289 ⟨trivial, a93288, trivial⟩

theorem a93290 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2332.g93290 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93291 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2332.g93291 ⟨trivial, a93290, trivial⟩

theorem a93292 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2332.g93292 ⟨trivial, trivial, a93291, trivial⟩

theorem a93293 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2332.g93293 ⟨trivial, trivial, trivial, trivial⟩

theorem a93294 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2332.g93294 ⟨trivial, a93293, trivial⟩

theorem a93295 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2332.g93295 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93296 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2332.g93296 ⟨a93295, a93294, trivial, trivial, trivial, trivial, trivial, a93292, trivial⟩

theorem a93297 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2332.g93297 ⟨a93296, a93289, a93285, trivial, trivial⟩

theorem a93298 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2332.g93298 ⟨trivial, trivial, trivial⟩

theorem a93299 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2332.g93299 ⟨trivial, a93298, trivial⟩

theorem a93300 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2332.g93300 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93301 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2332.g93301 ⟨a93300, a93299, trivial, trivial, trivial⟩

theorem a93302 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2332.g93302 ⟨trivial, a93301, trivial⟩

theorem a93303 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2332.g93303 ⟨trivial, a93302, trivial⟩

theorem a93304 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2332.g93304 ⟨trivial, trivial, trivial, trivial⟩

theorem a93305 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2332.g93305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93306 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2332.g93306 ⟨a93305, a93304, trivial, trivial⟩

theorem a93307 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2332.g93307 ⟨trivial, a93306, trivial⟩

theorem a93308 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2332.g93308 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93309 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2332.g93309 ⟨trivial, trivial, trivial⟩

theorem a93310 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2332.g93310 ⟨trivial, a93309, trivial⟩

theorem a93311 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2332.g93311 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93312 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2332.g93312 ⟨trivial, a93311, trivial⟩

theorem a93313 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 158 Block2332.g93313 ⟨trivial, a93312, a93310, trivial, trivial, trivial, trivial, a93308, trivial⟩

theorem a93314 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2332.g93314 ⟨a93313, a93307, a93303, trivial, trivial, trivial, a93297, trivial⟩

theorem a93315 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2332.g93315 ⟨a93314, a93283, a93270, trivial⟩

theorem a93316 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2332.g93316 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93317 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2332.g93317 ⟨a93316, trivial, trivial, trivial⟩

theorem a93318 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2332.g93318 ⟨trivial, a93317, trivial⟩

theorem a93319 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2332.g93319 ⟨a93318, a93315, trivial⟩

theorem a93320 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2333.g93320 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93321 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2333.g93321 ⟨a93320, trivial, trivial, trivial⟩

theorem a93322 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2333.g93322 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93323 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2333.g93323 ⟨trivial, trivial, a93322, trivial⟩

theorem a93324 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2333.g93324 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93325 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2333.g93325 ⟨trivial, trivial, trivial, trivial⟩

theorem a93326 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2333.g93326 ⟨trivial, trivial, trivial⟩

theorem a93327 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 174 Block2333.g93327 ⟨trivial, a93326, trivial, a93325, trivial, trivial, trivial, a93324, trivial⟩

theorem a93328 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2333.g93328 ⟨a93327, a93323, a93321, trivial⟩

theorem a93329 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2333.g93329 ⟨trivial, trivial, trivial⟩

theorem a93330 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2333.g93330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93331 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2333.g93331 ⟨a93330, trivial, trivial, trivial⟩

theorem a93332 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2333.g93332 ⟨trivial, trivial, trivial, trivial⟩

theorem a93333 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2333.g93333 ⟨trivial, trivial, trivial⟩

theorem a93334 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2333.g93334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93335 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2333.g93335 ⟨a93334, a93333, trivial, trivial⟩

theorem a93336 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2333.g93336 ⟨trivial, a93335, trivial⟩

theorem a93337 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2333.g93337 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93338 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2333.g93338 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93339 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2333.g93339 ⟨trivial, a93338, trivial⟩

theorem a93340 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2333.g93340 ⟨trivial, a93339, trivial, trivial, trivial, trivial, trivial, a93337, trivial⟩

theorem a93341 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2333.g93341 ⟨a93340, a93336, a93332, a93331, trivial⟩

theorem a93342 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2333.g93342 ⟨trivial, a93341, trivial⟩

theorem a93343 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2333.g93343 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93344 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2333.g93344 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93345 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2333.g93345 ⟨trivial, a93344, trivial⟩

theorem a93346 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2333.g93346 ⟨trivial, a93345, trivial, trivial, trivial, trivial, a93343, trivial⟩

theorem a93347 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2333.g93347 ⟨a93346, a93342, a93329, trivial, trivial, a93328, trivial⟩

theorem a93348 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2333.g93348 ⟨a93347, a93319, a93259, trivial⟩

theorem a93349 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2333.g93349 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93350 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2333.g93350 ⟨a93349, trivial, trivial, trivial⟩

theorem a93351 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2333.g93351 ⟨trivial, trivial, trivial, trivial⟩

theorem a93352 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2333.g93352 ⟨trivial, a93351, trivial⟩

theorem a93353 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2333.g93353 ⟨trivial, a93352, trivial, trivial⟩

theorem a93354 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2333.g93354 ⟨trivial, trivial, trivial, trivial⟩

theorem a93355 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2333.g93355 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93356 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2333.g93356 ⟨trivial, a93355, trivial⟩

theorem a93357 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2333.g93357 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93358 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2333.g93358 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a93357, trivial⟩

theorem a93359 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2333.g93359 ⟨a93358, a93356, a93354, trivial⟩

theorem a93360 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93360 ⟨trivial, a93359, trivial⟩

theorem a93361 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2334.g93361 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93362 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93362 ⟨trivial, a93361, trivial⟩

theorem a93363 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2334.g93363 ⟨trivial, a93362, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93364 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2334.g93364 ⟨a93363, a93360, a93353, a93350, trivial⟩

theorem a93365 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2334.g93365 ⟨trivial, trivial, trivial, trivial⟩

theorem a93366 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93366 ⟨trivial, a93365, trivial⟩

theorem a93367 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2334.g93367 ⟨trivial, a93366, trivial, trivial, trivial⟩

theorem a93368 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2334.g93368 ⟨trivial, trivial, trivial⟩

theorem a93369 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2334.g93369 ⟨trivial, trivial, trivial, trivial⟩

theorem a93370 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93370 ⟨trivial, a93369, trivial⟩

theorem a93371 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2334.g93371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93372 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2334.g93372 ⟨a93371, a93370, a93368, trivial, trivial⟩

theorem a93373 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93373 ⟨trivial, a93372, trivial⟩

theorem a93374 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2334.g93374 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93375 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93375 ⟨trivial, a93374, trivial⟩

theorem a93376 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2334.g93376 ⟨trivial, a93375, trivial, trivial, trivial, trivial, trivial⟩

theorem a93377 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2334.g93377 ⟨a93376, a93373, trivial, a93367, trivial⟩

theorem a93378 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93378 ⟨trivial, a93377, trivial⟩

theorem a93379 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2334.g93379 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93380 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93380 ⟨trivial, a93379, trivial⟩

theorem a93381 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2334.g93381 ⟨trivial, a93380, trivial, trivial, trivial, trivial⟩

theorem a93382 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2334.g93382 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93383 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93383 ⟨trivial, a93382, trivial⟩

theorem a93384 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2334.g93384 ⟨trivial, a93383, trivial, trivial, trivial, trivial⟩

theorem a93385 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93385 ⟨trivial, a93384, trivial⟩

theorem a93386 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2334.g93386 ⟨trivial, a93385, trivial, trivial, trivial, trivial, a93381, trivial⟩

theorem a93387 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2334.g93387 ⟨a93386, a93378, trivial, trivial, a93364, trivial⟩

theorem a93388 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2334.g93388 ⟨a93387, a93348, trivial⟩

theorem a93389 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2334.g93389 ⟨a93388, trivial⟩

theorem a93390 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2334.g93390 ⟨trivial, trivial, trivial, trivial⟩

theorem a93391 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2334.g93391 ⟨trivial, trivial, trivial, trivial⟩

theorem a93392 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2334.g93392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93393 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93393 ⟨trivial, a93392, trivial⟩

theorem a93394 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93394 ⟨trivial, a93393, trivial⟩

theorem a93395 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93395 ⟨trivial, a93394, trivial⟩

theorem a93396 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93396 ⟨trivial, a93395, trivial⟩

theorem a93397 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2334.g93397 ⟨trivial, a93396, trivial⟩

theorem a93398 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2334.g93398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93399 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2334.g93399 ⟨a93398, a93397, trivial, trivial⟩

theorem a93400 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2335.g93400 ⟨trivial, a93399, trivial⟩

theorem a93401 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2335.g93401 ⟨trivial, a93400, trivial⟩

theorem a93402 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2335.g93402 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93403 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2335.g93403 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93404 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2335.g93404 ⟨trivial, a93403, trivial⟩

theorem a93405 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2335.g93405 ⟨trivial, a93404, trivial⟩

theorem a93406 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block2335.g93406 ⟨trivial, trivial, a93405, trivial, trivial, trivial, a93402, trivial⟩

theorem a93407 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2335.g93407 ⟨a93406, a93401, a93391, trivial⟩

theorem a93408 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2335.g93408 ⟨trivial, a93407, trivial⟩

theorem a93409 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2335.g93409 ⟨trivial, trivial, trivial, trivial⟩

theorem a93410 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2335.g93410 ⟨trivial, trivial, trivial, trivial⟩

theorem a93411 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2335.g93411 ⟨trivial, a93410, trivial⟩

theorem a93412 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2335.g93412 ⟨trivial, a93411, trivial, trivial, trivial⟩

theorem a93413 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2335.g93413 ⟨trivial, a93412, trivial⟩

theorem a93414 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2335.g93414 ⟨trivial, a93413, trivial, trivial, trivial, a93409, trivial⟩

theorem a93415 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2335.g93415 ⟨a93414, a93408, a93390, trivial⟩

theorem a93416 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2335.g93416 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93417 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2335.g93417 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93418 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2335.g93418 ⟨trivial, a93417, trivial⟩

theorem a93419 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2335.g93419 ⟨trivial, a93418, trivial, trivial, a93416, trivial⟩

theorem a93420 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2335.g93420 ⟨a93419, a93415, trivial⟩

theorem a93421 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2335.g93421 ⟨a93420, trivial⟩

theorem a93422 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2335.g93422 ⟨a93421, a93389, trivial, trivial⟩

theorem a93423 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2335.g93423 ⟨a93422, a93247, trivial⟩

theorem a93424 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2335.g93424 ⟨trivial, trivial, trivial, trivial⟩

theorem a93425 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2335.g93425 ⟨trivial, trivial, trivial, trivial⟩

theorem a93426 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2335.g93426 ⟨trivial, a93425, trivial⟩

theorem a93427 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2335.g93427 ⟨trivial, a93426, trivial⟩

theorem a93428 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2335.g93428 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93429 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2335.g93429 ⟨a93428, a93427, trivial, trivial, trivial, a93424, trivial⟩

theorem a93430 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2335.g93430 ⟨a93429, trivial, trivial⟩

theorem a93431 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2335.g93431 ⟨trivial, trivial, trivial, trivial⟩

theorem a93432 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2335.g93432 ⟨trivial, a93431, trivial⟩

theorem a93433 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2335.g93433 ⟨trivial, a93432, trivial⟩

theorem a93434 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2335.g93434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93435 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2335.g93435 ⟨a93434, a93433, trivial, trivial⟩

theorem a93436 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2335.g93436 ⟨a93435, trivial⟩

theorem a93437 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2335.g93437 ⟨a93436, trivial⟩

theorem a93438 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2335.g93438 ⟨trivial, trivial, trivial, trivial⟩

theorem a93439 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2335.g93439 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
