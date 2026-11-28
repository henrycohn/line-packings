module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2032
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2033
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2034
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2035
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0507

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a81280 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2032.g81280 ⟨a81279, trivial, trivial⟩

theorem a81281 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2032.g81281 ⟨trivial, a81280, trivial⟩

theorem a81282 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2032.g81282 ⟨trivial, trivial, trivial, trivial⟩

theorem a81283 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2032.g81283 ⟨trivial, trivial, trivial⟩

theorem a81284 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2032.g81284 ⟨trivial, a81283, trivial, trivial⟩

theorem a81285 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2032.g81285 ⟨trivial, a81284, trivial⟩

theorem a81286 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2032.g81286 ⟨trivial, a81285, trivial⟩

theorem a81287 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2032.g81287 ⟨trivial, trivial, trivial, trivial⟩

theorem a81288 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2032.g81288 ⟨trivial, a81287, trivial⟩

theorem a81289 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2032.g81289 ⟨trivial, a81288, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81290 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2032.g81290 ⟨a81289, a81286, trivial, trivial, trivial, a81282, trivial⟩

theorem a81291 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2032.g81291 ⟨a81290, a81281, trivial⟩

theorem a81292 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2032.g81292 ⟨trivial, a81291, trivial⟩

theorem a81293 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2032.g81293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81294 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2032.g81294 ⟨a81293, trivial, trivial⟩

theorem a81295 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2032.g81295 ⟨trivial, trivial, trivial⟩

theorem a81296 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2032.g81296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81297 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2032.g81297 ⟨a81296, trivial, trivial⟩

theorem a81298 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2032.g81298 ⟨trivial, a81297, trivial⟩

theorem a81299 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2032.g81299 ⟨trivial, a81298, trivial⟩

theorem a81300 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2032.g81300 ⟨trivial, trivial, trivial, trivial⟩

theorem a81301 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2032.g81301 ⟨trivial, a81300, trivial⟩

theorem a81302 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2032.g81302 ⟨trivial, a81301, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81303 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2032.g81303 ⟨a81302, a81299, a81295, trivial⟩

theorem a81304 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2032.g81304 ⟨trivial, a81303, trivial⟩

theorem a81305 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2032.g81305 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81306 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2032.g81306 ⟨a81305, trivial⟩

theorem a81307 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2032.g81307 ⟨trivial, a81306, trivial, trivial, trivial, trivial⟩

theorem a81308 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2032.g81308 ⟨a81307, a81304, trivial, trivial, a81294, trivial⟩

theorem a81309 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2032.g81309 ⟨a81308, a81292, trivial, trivial⟩

theorem a81310 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2032.g81310 ⟨a81309, a81278, trivial⟩

theorem a81311 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2032.g81311 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81312 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2032.g81312 ⟨a81311, trivial, trivial⟩

theorem a81313 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2032.g81313 ⟨trivial, trivial, trivial, trivial⟩

theorem a81314 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2032.g81314 ⟨trivial, a81313, trivial⟩

theorem a81315 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2032.g81315 ⟨trivial, a81314, trivial, trivial, trivial⟩

theorem a81316 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2032.g81316 ⟨trivial, a81315, trivial⟩

theorem a81317 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2032.g81317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81318 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2032.g81318 ⟨a81317, a81316, trivial, trivial, trivial, trivial⟩

theorem a81319 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2032.g81319 ⟨a81318, trivial, trivial, a81312, trivial⟩

theorem a81320 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2033.g81320 ⟨a81319, a81310, trivial⟩

theorem a81321 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2033.g81321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81322 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2033.g81322 ⟨a81321, trivial, trivial, trivial⟩

theorem a81323 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2033.g81323 ⟨a81322, trivial, trivial⟩

theorem a81324 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2033.g81324 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81325 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2033.g81325 ⟨a81324, trivial, trivial⟩

theorem a81326 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2033.g81326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81327 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2033.g81327 ⟨a81326, trivial, trivial⟩

theorem a81328 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2033.g81328 ⟨trivial, a81327, trivial⟩

theorem a81329 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2033.g81329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81330 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2033.g81330 ⟨a81329, a81328, trivial, trivial, trivial, a81325, trivial⟩

theorem a81331 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2033.g81331 ⟨a81330, a81323, trivial⟩

theorem a81332 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2033.g81332 ⟨trivial, trivial, trivial⟩

theorem a81333 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2033.g81333 ⟨trivial, trivial, trivial, trivial⟩

theorem a81334 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2033.g81334 ⟨trivial, trivial, trivial, trivial, trivial, a81333, trivial⟩

theorem a81335 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2033.g81335 ⟨a81334, a81332, a81331, trivial⟩

theorem a81336 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2033.g81336 ⟨trivial, trivial, trivial⟩

theorem a81337 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2033.g81337 ⟨trivial, a81336, trivial⟩

theorem a81338 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2033.g81338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81339 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2033.g81339 ⟨a81338, a81337, trivial, trivial, trivial⟩

theorem a81340 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2033.g81340 ⟨a81339, trivial, trivial⟩

theorem a81341 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2033.g81341 ⟨trivial, trivial, trivial⟩

theorem a81342 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2033.g81342 ⟨trivial, a81341, trivial⟩

theorem a81343 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2033.g81343 ⟨trivial, trivial, trivial⟩

theorem a81344 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2033.g81344 ⟨trivial, trivial, a81343, trivial⟩

theorem a81345 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2033.g81345 ⟨trivial, trivial, trivial⟩

theorem a81346 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2033.g81346 ⟨trivial, a81345, trivial⟩

theorem a81347 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2033.g81347 ⟨trivial, trivial, trivial⟩

theorem a81348 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2033.g81348 ⟨trivial, a81347, trivial⟩

theorem a81349 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2033.g81349 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81350 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2033.g81350 ⟨a81349, a81348, a81346, trivial, trivial, a81344, trivial⟩

theorem a81351 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2033.g81351 ⟨a81350, a81342, trivial⟩

theorem a81352 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2033.g81352 ⟨trivial, a81351, trivial⟩

theorem a81353 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2033.g81353 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81354 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2033.g81354 ⟨a81353, trivial, trivial⟩

theorem a81355 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2033.g81355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81356 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2033.g81356 ⟨a81355, trivial, trivial, trivial⟩

theorem a81357 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2033.g81357 ⟨trivial, a81356, trivial⟩

theorem a81358 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2033.g81358 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81359 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2033.g81359 ⟨a81358, a81357, trivial, trivial, trivial, a81354, trivial⟩

theorem a81360 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2034.g81360 ⟨a81359, a81352, a81340, trivial⟩

theorem a81361 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2034.g81361 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81362 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2034.g81362 ⟨trivial, trivial, trivial, trivial⟩

theorem a81363 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2034.g81363 ⟨trivial, a81362, trivial⟩

theorem a81364 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2034.g81364 ⟨trivial, a81363, trivial, trivial, trivial⟩

theorem a81365 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2034.g81365 ⟨trivial, a81364, trivial⟩

theorem a81366 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2034.g81366 ⟨trivial, a81365, trivial, trivial, a81361, trivial⟩

theorem a81367 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2034.g81367 ⟨a81366, a81360, trivial⟩

theorem a81368 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2034.g81368 ⟨trivial, trivial, trivial⟩

theorem a81369 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2034.g81369 ⟨trivial, a81368, trivial⟩

theorem a81370 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2034.g81370 ⟨a81369, a81367, trivial⟩

theorem a81371 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2034.g81371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81372 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2034.g81372 ⟨a81371, trivial, trivial⟩

theorem a81373 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2034.g81373 ⟨trivial, a81372, trivial⟩

theorem a81374 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2034.g81374 ⟨trivial, a81373, trivial, trivial⟩

theorem a81375 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2034.g81375 ⟨trivial, trivial, trivial, trivial⟩

theorem a81376 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2034.g81376 ⟨trivial, a81375, trivial⟩

theorem a81377 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2034.g81377 ⟨trivial, a81376, trivial, a81374, trivial⟩

theorem a81378 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2034.g81378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81379 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2034.g81379 ⟨a81378, trivial, trivial⟩

theorem a81380 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2034.g81380 ⟨trivial, a81379, trivial⟩

theorem a81381 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2034.g81381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81382 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2034.g81382 ⟨a81381, a81380, trivial, trivial, trivial⟩

theorem a81383 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2034.g81383 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81384 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2034.g81384 ⟨trivial, a81383, trivial⟩

theorem a81385 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2034.g81385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81386 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2034.g81386 ⟨a81385, a81384, a81382, trivial⟩

theorem a81387 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2034.g81387 ⟨trivial, a81386, trivial⟩

theorem a81388 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2034.g81388 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81389 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2034.g81389 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81390 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2034.g81390 ⟨trivial, trivial, trivial, a81389, trivial⟩

theorem a81391 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2034.g81391 ⟨trivial, a81390, trivial⟩

theorem a81392 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2034.g81392 ⟨trivial, a81391, trivial, trivial, trivial, trivial, trivial, a81388, trivial⟩

theorem a81393 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2034.g81393 ⟨a81392, a81387, trivial, trivial, trivial, trivial, a81377, trivial⟩

theorem a81394 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2034.g81394 ⟨a81393, a81370, trivial, trivial, a81335, trivial⟩

theorem a81395 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2034.g81395 ⟨a81394, a81320, trivial⟩

theorem a81396 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2034.g81396 ⟨trivial, trivial, trivial, trivial⟩

theorem a81397 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2034.g81397 ⟨trivial, a81396, trivial⟩

theorem a81398 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2034.g81398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81399 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2034.g81399 ⟨a81398, a81397, trivial, trivial⟩

theorem a81400 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2035.g81400 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81401 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2035.g81401 ⟨a81400, a81399, trivial⟩

theorem a81402 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2035.g81402 ⟨a81401, trivial⟩

theorem a81403 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2035.g81403 ⟨trivial, a81402, trivial, trivial⟩

theorem a81404 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2035.g81404 ⟨a81403, trivial, trivial⟩

theorem a81405 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2035.g81405 ⟨a81404, trivial⟩

theorem a81406 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2035.g81406 ⟨trivial, trivial, trivial, trivial⟩

theorem a81407 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2035.g81407 ⟨trivial, trivial, trivial, trivial⟩

theorem a81408 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2035.g81408 ⟨trivial, a81407, trivial⟩

theorem a81409 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2035.g81409 ⟨trivial, a81408, trivial⟩

theorem a81410 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2035.g81410 ⟨trivial, trivial, trivial⟩

theorem a81411 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2035.g81411 ⟨trivial, a81410, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81412 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2035.g81412 ⟨a81411, a81409, trivial, trivial, trivial, a81406, trivial⟩

theorem a81413 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2035.g81413 ⟨a81412, trivial, trivial⟩

theorem a81414 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2035.g81414 ⟨trivial, a81413, trivial⟩

theorem a81415 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2035.g81415 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81416 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2035.g81416 ⟨a81415, trivial, trivial⟩

theorem a81417 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2035.g81417 ⟨trivial, a81416, trivial⟩

theorem a81418 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2035.g81418 ⟨trivial, a81417, trivial⟩

theorem a81419 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2035.g81419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81420 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2035.g81420 ⟨a81419, a81418, trivial, trivial⟩

theorem a81421 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2035.g81421 ⟨trivial, a81420, trivial⟩

theorem a81422 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2035.g81422 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81423 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2035.g81423 ⟨a81422, a81421, trivial, trivial, trivial, trivial⟩

theorem a81424 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2035.g81424 ⟨a81423, a81414, trivial, trivial⟩

theorem a81425 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2035.g81425 ⟨a81424, a81405, trivial⟩

theorem a81426 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2035.g81426 ⟨trivial, trivial, trivial⟩

theorem a81427 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2035.g81427 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81428 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2035.g81428 ⟨trivial, a81427, trivial⟩

theorem a81429 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2035.g81429 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81430 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2035.g81430 ⟨a81429, a81428, trivial, trivial, trivial, trivial⟩

theorem a81431 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2035.g81431 ⟨a81430, trivial, trivial, a81426, trivial⟩

theorem a81432 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2035.g81432 ⟨a81431, a81425, trivial⟩

theorem a81433 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2035.g81433 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81434 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2035.g81434 ⟨a81433, trivial, trivial, trivial⟩

theorem a81435 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2035.g81435 ⟨a81434, trivial, trivial⟩

theorem a81436 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2035.g81436 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81437 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2035.g81437 ⟨a81436, trivial, trivial⟩

theorem a81438 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2035.g81438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81439 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2035.g81439 ⟨a81438, trivial, trivial, trivial, trivial, a81437, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
