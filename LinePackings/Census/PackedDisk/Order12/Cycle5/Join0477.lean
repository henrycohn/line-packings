module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1908
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1909
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1910
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1911
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0476

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a76320 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 79 Block1908.g76320 ⟨trivial, a76319, a76317, trivial, trivial, trivial, trivial, trivial⟩

theorem a76321 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1908.g76321 ⟨a76320, a76313, trivial, trivial, a76308, trivial⟩

theorem a76322 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1908.g76322 ⟨a76321, a76306, trivial⟩

theorem a76323 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1908.g76323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76324 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1908.g76324 ⟨a76323, trivial, trivial, trivial⟩

theorem a76325 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1908.g76325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76326 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1908.g76326 ⟨a76325, trivial, a76324, trivial⟩

theorem a76327 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1908.g76327 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76328 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1908.g76328 ⟨a76327, trivial, trivial, trivial⟩

theorem a76329 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1908.g76329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76330 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1908.g76330 ⟨a76329, a76328, trivial⟩

theorem a76331 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1908.g76331 ⟨trivial, a76330, trivial⟩

theorem a76332 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1908.g76332 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76333 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1908.g76333 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76334 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1908.g76334 ⟨a76333, trivial⟩

theorem a76335 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1908.g76335 ⟨trivial, a76334, trivial⟩

theorem a76336 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1908.g76336 ⟨trivial, a76335, trivial⟩

theorem a76337 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1908.g76337 ⟨trivial, a76336, trivial⟩

theorem a76338 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1908.g76338 ⟨trivial, trivial, trivial, trivial⟩

theorem a76339 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1908.g76339 ⟨trivial, a76338, trivial⟩

theorem a76340 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1908.g76340 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76341 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block1908.g76341 ⟨a76340, a76339, trivial, a76337, trivial, trivial, trivial, a76332, trivial⟩

theorem a76342 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1908.g76342 ⟨a76341, a76331, trivial, trivial, a76326, trivial⟩

theorem a76343 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1908.g76343 ⟨a76342, a76322, trivial⟩

theorem a76344 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1908.g76344 ⟨trivial, trivial, trivial⟩

theorem a76345 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1908.g76345 ⟨trivial, a76344, trivial⟩

theorem a76346 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1908.g76346 ⟨a76345, a76343, trivial⟩

theorem a76347 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1908.g76347 ⟨trivial, trivial, trivial, trivial⟩

theorem a76348 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1908.g76348 ⟨trivial, a76347, trivial⟩

theorem a76349 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1908.g76349 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76350 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1908.g76350 ⟨a76349, a76348, trivial, trivial⟩

theorem a76351 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1908.g76351 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76352 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1908.g76352 ⟨a76351, a76350, trivial⟩

theorem a76353 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1908.g76353 ⟨trivial, trivial, trivial, trivial⟩

theorem a76354 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1908.g76354 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76355 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1908.g76355 ⟨a76354, a76353, trivial⟩

theorem a76356 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1908.g76356 ⟨trivial, a76355, trivial⟩

theorem a76357 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1908.g76357 ⟨trivial, trivial, trivial, trivial⟩

theorem a76358 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1908.g76358 ⟨trivial, trivial, trivial, trivial⟩

theorem a76359 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1908.g76359 ⟨trivial, a76358, trivial⟩

theorem a76360 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1909.g76360 ⟨trivial, a76359, trivial, trivial, trivial, trivial, a76357, trivial⟩

theorem a76361 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1909.g76361 ⟨a76360, a76356, a76352, trivial⟩

theorem a76362 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1909.g76362 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76363 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1909.g76363 ⟨a76362, trivial, trivial, trivial⟩

theorem a76364 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1909.g76364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76365 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1909.g76365 ⟨a76364, a76363, trivial⟩

theorem a76366 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1909.g76366 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76367 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1909.g76367 ⟨a76366, trivial, trivial, trivial⟩

theorem a76368 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1909.g76368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76369 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1909.g76369 ⟨a76368, a76367, trivial⟩

theorem a76370 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1909.g76370 ⟨trivial, a76369, trivial⟩

theorem a76371 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1909.g76371 ⟨trivial, trivial, trivial, trivial⟩

theorem a76372 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1909.g76372 ⟨trivial, trivial, trivial, trivial⟩

theorem a76373 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1909.g76373 ⟨trivial, a76372, trivial⟩

theorem a76374 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1909.g76374 ⟨trivial, a76373, trivial, trivial, trivial, a76371, trivial⟩

theorem a76375 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1909.g76375 ⟨a76374, a76370, a76365, trivial⟩

theorem a76376 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1909.g76376 ⟨trivial, a76375, trivial⟩

theorem a76377 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1909.g76377 ⟨trivial, trivial, trivial, trivial⟩

theorem a76378 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1909.g76378 ⟨trivial, trivial, trivial, trivial⟩

theorem a76379 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1909.g76379 ⟨trivial, a76378, trivial⟩

theorem a76380 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1909.g76380 ⟨trivial, a76379, trivial, a76377, trivial⟩

theorem a76381 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1909.g76381 ⟨trivial, trivial, trivial, trivial⟩

theorem a76382 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1909.g76382 ⟨trivial, trivial, trivial, trivial⟩

theorem a76383 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1909.g76383 ⟨trivial, a76382, trivial⟩

theorem a76384 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1909.g76384 ⟨trivial, a76383, trivial, a76381, trivial⟩

theorem a76385 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1909.g76385 ⟨trivial, a76384, trivial⟩

theorem a76386 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1909.g76386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76387 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1909.g76387 ⟨a76386, a76385, trivial, trivial, trivial, trivial, trivial, a76380, trivial⟩

theorem a76388 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1909.g76388 ⟨a76387, a76376, trivial, trivial, trivial, a76361, trivial⟩

theorem a76389 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1909.g76389 ⟨a76388, a76346, a76289, trivial⟩

theorem a76390 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1909.g76390 ⟨trivial, trivial, trivial⟩

theorem a76391 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1909.g76391 ⟨trivial, a76390, trivial⟩

theorem a76392 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1909.g76392 ⟨trivial, trivial, trivial⟩

theorem a76393 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1909.g76393 ⟨trivial, a76392, trivial⟩

theorem a76394 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1909.g76394 ⟨trivial, a76393, trivial⟩

theorem a76395 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1909.g76395 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76396 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1909.g76396 ⟨a76395, a76394, a76391, trivial⟩

theorem a76397 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1909.g76397 ⟨trivial, a76396, trivial⟩

theorem a76398 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1909.g76398 ⟨a76397, a76389, trivial⟩

theorem a76399 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1909.g76399 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76400 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1910.g76400 ⟨trivial, a76399, trivial⟩

theorem a76401 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1910.g76401 ⟨trivial, trivial, trivial, trivial⟩

theorem a76402 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1910.g76402 ⟨a76401, a76400, trivial⟩

theorem a76403 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1910.g76403 ⟨trivial, a76402, trivial⟩

theorem a76404 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1910.g76404 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76405 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1910.g76405 ⟨a76404, a76403, trivial⟩

theorem a76406 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1910.g76406 ⟨trivial, trivial, trivial, trivial⟩

theorem a76407 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1910.g76407 ⟨trivial, a76406, trivial⟩

theorem a76408 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1910.g76408 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76409 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1910.g76409 ⟨a76408, a76407, trivial, trivial⟩

theorem a76410 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1910.g76410 ⟨trivial, a76409, trivial⟩

theorem a76411 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1910.g76411 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76412 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1910.g76412 ⟨a76411, a76410, trivial⟩

theorem a76413 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1910.g76413 ⟨trivial, a76412, trivial⟩

theorem a76414 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1910.g76414 ⟨trivial, trivial, trivial, trivial⟩

theorem a76415 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1910.g76415 ⟨trivial, trivial, trivial, trivial⟩

theorem a76416 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1910.g76416 ⟨trivial, a76415, trivial⟩

theorem a76417 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1910.g76417 ⟨trivial, a76416, trivial, trivial, trivial, trivial, a76414, trivial⟩

theorem a76418 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1910.g76418 ⟨a76417, a76413, a76405, trivial⟩

theorem a76419 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1910.g76419 ⟨trivial, trivial, trivial, trivial⟩

theorem a76420 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1910.g76420 ⟨trivial, a76419, trivial⟩

theorem a76421 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1910.g76421 ⟨trivial, trivial, a76420, trivial⟩

theorem a76422 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1910.g76422 ⟨trivial, trivial, trivial, trivial⟩

theorem a76423 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1910.g76423 ⟨trivial, a76422, trivial⟩

theorem a76424 : GoodAt (mkPar 12 5) tab12 [2, 3, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1910.g76424 ⟨trivial, a76423, trivial⟩

theorem a76425 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block1910.g76425 ⟨trivial, a76424, a76421, trivial, trivial⟩

theorem a76426 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1910.g76426 ⟨trivial, trivial, trivial, trivial⟩

theorem a76427 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1910.g76427 ⟨trivial, trivial, a76426, trivial⟩

theorem a76428 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1910.g76428 ⟨trivial, trivial, trivial, trivial⟩

theorem a76429 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1910.g76429 ⟨trivial, a76428, trivial⟩

theorem a76430 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1910.g76430 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76431 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1910.g76431 ⟨a76430, a76429, trivial⟩

theorem a76432 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1910.g76432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76433 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1910.g76433 ⟨a76432, trivial, trivial, trivial⟩

theorem a76434 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1910.g76434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76435 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1910.g76435 ⟨a76434, a76433, trivial⟩

theorem a76436 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1910.g76436 ⟨trivial, a76435, trivial⟩

theorem a76437 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1910.g76437 ⟨trivial, trivial, trivial⟩

theorem a76438 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1910.g76438 ⟨trivial, trivial, trivial, trivial⟩

theorem a76439 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1910.g76439 ⟨trivial, a76438, trivial⟩

theorem a76440 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1911.g76440 ⟨trivial, a76439, trivial, trivial, trivial, a76437, trivial⟩

theorem a76441 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1911.g76441 ⟨a76440, a76436, a76431, trivial⟩

theorem a76442 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1911.g76442 ⟨trivial, trivial, trivial⟩

theorem a76443 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1911.g76443 ⟨trivial, trivial, a76442, trivial⟩

theorem a76444 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1911.g76444 ⟨trivial, trivial, trivial⟩

theorem a76445 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1911.g76445 ⟨trivial, trivial, trivial⟩

theorem a76446 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1911.g76446 ⟨trivial, a76445, trivial, trivial⟩

theorem a76447 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1911.g76447 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76448 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1911.g76448 ⟨a76447, a76446, trivial, trivial, trivial, trivial⟩

theorem a76449 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1911.g76449 ⟨a76448, a76444, trivial, trivial⟩

theorem a76450 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1911.g76450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76451 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1911.g76451 ⟨a76450, a76449, trivial⟩

theorem a76452 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1911.g76452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76453 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1911.g76453 ⟨a76452, trivial, trivial, trivial⟩

theorem a76454 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1911.g76454 ⟨trivial, a76453, trivial⟩

theorem a76455 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1911.g76455 ⟨trivial, a76454, trivial⟩

theorem a76456 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1911.g76456 ⟨trivial, trivial, trivial, trivial⟩

theorem a76457 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1911.g76457 ⟨trivial, trivial, trivial, trivial⟩

theorem a76458 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1911.g76458 ⟨trivial, trivial, trivial, trivial⟩

theorem a76459 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1911.g76459 ⟨trivial, a76458, trivial⟩

theorem a76460 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1911.g76460 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76461 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1911.g76461 ⟨a76460, a76459, a76457, trivial, trivial, a76456, trivial⟩

theorem a76462 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1911.g76462 ⟨a76461, a76455, a76451, trivial⟩

theorem a76463 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1911.g76463 ⟨trivial, a76462, trivial⟩

theorem a76464 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1911.g76464 ⟨trivial, trivial, trivial⟩

theorem a76465 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1911.g76465 ⟨trivial, trivial, trivial, a76464, trivial⟩

theorem a76466 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1911.g76466 ⟨trivial, trivial, trivial, trivial⟩

theorem a76467 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1911.g76467 ⟨trivial, trivial, trivial, trivial⟩

theorem a76468 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1911.g76468 ⟨trivial, a76467, trivial⟩

theorem a76469 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1911.g76469 ⟨trivial, a76468, trivial, a76466, trivial⟩

theorem a76470 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1911.g76470 ⟨trivial, a76469, trivial⟩

theorem a76471 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1911.g76471 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76472 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1911.g76472 ⟨a76471, a76470, trivial, trivial, trivial, trivial, a76465, trivial⟩

theorem a76473 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1911.g76473 ⟨a76472, a76463, a76443, a76441, trivial⟩

theorem a76474 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1911.g76474 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76475 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1911.g76475 ⟨trivial, a76474, trivial⟩

theorem a76476 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1911.g76476 ⟨a76475, a76473, trivial⟩

theorem a76477 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1911.g76477 ⟨trivial, trivial, trivial, trivial⟩

theorem a76478 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1911.g76478 ⟨trivial, trivial, trivial, trivial⟩

theorem a76479 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1911.g76479 ⟨trivial, a76478, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
