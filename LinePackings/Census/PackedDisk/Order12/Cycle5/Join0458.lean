module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1832
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1833
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1834
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1835
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0456
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0457

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a73280 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1832.g73280 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73281 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1832.g73281 ⟨trivial, a73280, trivial⟩

theorem a73282 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1832.g73282 ⟨trivial, a73281, trivial, trivial, a73279, trivial⟩

theorem a73283 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1832.g73283 ⟨trivial, a73282, trivial⟩

theorem a73284 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1832.g73284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73285 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 94 Block1832.g73285 ⟨a73284, a73283, trivial, a73276, trivial, trivial, trivial, trivial, a73272, trivial⟩

theorem a73286 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block1832.g73286 ⟨a73285, a73270, trivial, a73254, trivial, trivial, trivial, a73247, trivial⟩

theorem a73287 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1832.g73287 ⟨a73286, a73235, trivial, trivial, trivial, a73179, trivial⟩

theorem a73288 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1832.g73288 ⟨a73287, a73148, a73066, trivial⟩

theorem a73289 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1832.g73289 ⟨trivial, trivial, trivial⟩

theorem a73290 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1832.g73290 ⟨trivial, a73289, trivial⟩

theorem a73291 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1832.g73291 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73292 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1832.g73292 ⟨a73291, trivial, trivial⟩

theorem a73293 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1832.g73293 ⟨trivial, a73292, trivial⟩

theorem a73294 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1832.g73294 ⟨trivial, a73293, trivial⟩

theorem a73295 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1832.g73295 ⟨trivial, trivial, trivial, trivial⟩

theorem a73296 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1832.g73296 ⟨trivial, a73295, trivial⟩

theorem a73297 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1832.g73297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73298 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1832.g73298 ⟨a73297, a73296, trivial, trivial, trivial, trivial⟩

theorem a73299 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1832.g73299 ⟨a73298, a73294, a73290, trivial⟩

theorem a73300 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1832.g73300 ⟨trivial, a73299, trivial⟩

theorem a73301 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1832.g73301 ⟨a73300, a73288, trivial⟩

theorem a73302 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1832.g73302 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73303 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1832.g73303 ⟨trivial, a73302, trivial⟩

theorem a73304 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1832.g73304 ⟨a73303, trivial⟩

theorem a73305 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1832.g73305 ⟨trivial, a73304, trivial, trivial⟩

theorem a73306 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1832.g73306 ⟨a73305, trivial⟩

theorem a73307 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1832.g73307 ⟨a73306, trivial⟩

theorem a73308 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1832.g73308 ⟨trivial, trivial, trivial⟩

theorem a73309 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1832.g73309 ⟨trivial, a73308, trivial, trivial, trivial, trivial, trivial⟩

theorem a73310 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1832.g73310 ⟨a73309, trivial, trivial, trivial⟩

theorem a73311 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1832.g73311 ⟨trivial, a73310, trivial⟩

theorem a73312 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1832.g73312 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73313 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1832.g73313 ⟨a73312, a73311, trivial⟩

theorem a73314 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1832.g73314 ⟨trivial, a73313, trivial⟩

theorem a73315 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1832.g73315 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73316 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1832.g73316 ⟨trivial, trivial, trivial, trivial⟩

theorem a73317 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1832.g73317 ⟨trivial, a73316, trivial⟩

theorem a73318 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1832.g73318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73319 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 11 Block1832.g73319 ⟨a73318, a73317, trivial, a73315, trivial, trivial, trivial⟩

theorem a73320 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1833.g73320 ⟨a73319, a73314, trivial, trivial⟩

theorem a73321 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1833.g73321 ⟨a73320, a73307, trivial⟩

theorem a73322 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1833.g73322 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73323 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1833.g73323 ⟨trivial, trivial, trivial, trivial, a73322, trivial⟩

theorem a73324 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1833.g73324 ⟨trivial, trivial, a73323, trivial⟩

theorem a73325 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1833.g73325 ⟨a73324, trivial⟩

theorem a73326 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1833.g73326 ⟨trivial, a73325, trivial⟩

theorem a73327 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1833.g73327 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73328 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1833.g73328 ⟨trivial, trivial, a73327, trivial⟩

theorem a73329 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1833.g73329 ⟨a73328, trivial⟩

theorem a73330 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1833.g73330 ⟨trivial, a73329, trivial, trivial, trivial, trivial⟩

theorem a73331 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1833.g73331 ⟨a73330, a73326, trivial, trivial, trivial⟩

theorem a73332 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1833.g73332 ⟨a73331, trivial, trivial⟩

theorem a73333 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1833.g73333 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73334 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1833.g73334 ⟨a73333, trivial⟩

theorem a73335 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1833.g73335 ⟨trivial, a73334, trivial⟩

theorem a73336 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1833.g73336 ⟨trivial, a73335, trivial, trivial, trivial, trivial, trivial⟩

theorem a73337 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1833.g73337 ⟨a73336, trivial, trivial, trivial⟩

theorem a73338 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1833.g73338 ⟨a73337, a73332, trivial⟩

theorem a73339 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1833.g73339 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73340 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1833.g73340 ⟨a73339, trivial, trivial, trivial⟩

theorem a73341 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1833.g73341 ⟨a73340, a73338, trivial⟩

theorem a73342 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1833.g73342 ⟨trivial, trivial, trivial⟩

theorem a73343 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1833.g73343 ⟨trivial, trivial, a73342, trivial⟩

theorem a73344 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1833.g73344 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73345 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1833.g73345 ⟨a73344, trivial, trivial, trivial⟩

theorem a73346 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1833.g73346 ⟨trivial, a73345, trivial⟩

theorem a73347 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1833.g73347 ⟨trivial, a73346, trivial⟩

theorem a73348 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1833.g73348 ⟨trivial, a73347, trivial⟩

theorem a73349 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1833.g73349 ⟨trivial, trivial, trivial, trivial⟩

theorem a73350 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1833.g73350 ⟨trivial, a73349, trivial⟩

theorem a73351 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1833.g73351 ⟨trivial, a73350, trivial⟩

theorem a73352 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1833.g73352 ⟨trivial, a73351, trivial⟩

theorem a73353 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1833.g73353 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73354 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 95 Block1833.g73354 ⟨a73353, trivial, a73352, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73355 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1833.g73355 ⟨a73354, a73348, trivial, trivial, a73343, trivial⟩

theorem a73356 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1833.g73356 ⟨a73355, a73341, trivial⟩

theorem a73357 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1833.g73357 ⟨trivial, a73356, trivial⟩

theorem a73358 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1833.g73358 ⟨trivial, trivial, trivial⟩

theorem a73359 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1833.g73359 ⟨trivial, a73358, trivial⟩

theorem a73360 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1834.g73360 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73361 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1834.g73361 ⟨a73360, a73359, trivial⟩

theorem a73362 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1834.g73362 ⟨trivial, trivial, trivial⟩

theorem a73363 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1834.g73363 ⟨trivial, a73362, trivial⟩

theorem a73364 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1834.g73364 ⟨trivial, trivial, trivial, trivial⟩

theorem a73365 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1834.g73365 ⟨trivial, a73364, trivial⟩

theorem a73366 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1834.g73366 ⟨trivial, a73365, trivial⟩

theorem a73367 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1834.g73367 ⟨trivial, a73366, trivial⟩

theorem a73368 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1834.g73368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73369 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1834.g73369 ⟨a73368, a73367, a73363, trivial⟩

theorem a73370 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1834.g73370 ⟨trivial, a73369, trivial⟩

theorem a73371 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1834.g73371 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73372 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1834.g73372 ⟨trivial, a73371, trivial⟩

theorem a73373 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1834.g73373 ⟨trivial, a73372, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73374 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1834.g73374 ⟨a73373, a73370, trivial, trivial, trivial, a73361, trivial⟩

theorem a73375 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1834.g73375 ⟨a73374, a73357, a73321, trivial⟩

theorem a73376 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1834.g73376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73377 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1834.g73377 ⟨a73376, trivial, trivial⟩

theorem a73378 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1834.g73378 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73379 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1834.g73379 ⟨a73378, a73377, trivial⟩

theorem a73380 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1834.g73380 ⟨trivial, trivial, a73379, trivial⟩

theorem a73381 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1834.g73381 ⟨trivial, trivial, trivial, trivial⟩

theorem a73382 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1834.g73382 ⟨a73381, trivial⟩

theorem a73383 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1834.g73383 ⟨trivial, a73382, trivial, trivial, trivial⟩

theorem a73384 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1834.g73384 ⟨a73383, trivial, trivial⟩

theorem a73385 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1834.g73385 ⟨a73384, trivial⟩

theorem a73386 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1834.g73386 ⟨trivial, a73385, trivial⟩

theorem a73387 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1834.g73387 ⟨trivial, trivial, trivial⟩

theorem a73388 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1834.g73388 ⟨trivial, a73387, trivial⟩

theorem a73389 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1834.g73389 ⟨trivial, trivial, trivial⟩

theorem a73390 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1834.g73390 ⟨trivial, a73389, trivial⟩

theorem a73391 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1834.g73391 ⟨trivial, a73390, trivial⟩

theorem a73392 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1834.g73392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73393 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1834.g73393 ⟨trivial, trivial, trivial, a73392, trivial⟩

theorem a73394 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1834.g73394 ⟨trivial, trivial, trivial⟩

theorem a73395 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1834.g73395 ⟨trivial, a73394, trivial⟩

theorem a73396 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1834.g73396 ⟨trivial, a73395, trivial, trivial⟩

theorem a73397 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1834.g73397 ⟨trivial, trivial, trivial⟩

theorem a73398 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1834.g73398 ⟨trivial, a73397, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73399 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 39 Block1834.g73399 ⟨a73398, trivial, a73396, a73393, trivial, trivial, trivial, trivial⟩

theorem a73400 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1835.g73400 ⟨a73399, a73391, trivial, trivial, a73388, trivial⟩

theorem a73401 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1835.g73401 ⟨a73400, a73386, trivial⟩

theorem a73402 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1835.g73402 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73403 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1835.g73403 ⟨a73402, trivial⟩

theorem a73404 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1835.g73404 ⟨trivial, a73403, trivial⟩

theorem a73405 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1835.g73405 ⟨trivial, a73404, trivial, trivial, trivial, trivial, trivial⟩

theorem a73406 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1835.g73406 ⟨a73405, trivial, trivial, trivial⟩

theorem a73407 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1835.g73407 ⟨a73406, trivial, trivial⟩

theorem a73408 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1835.g73408 ⟨trivial, a73407, trivial⟩

theorem a73409 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1835.g73409 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73410 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1835.g73410 ⟨a73409, trivial, trivial, trivial, trivial, trivial⟩

theorem a73411 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1835.g73411 ⟨a73410, a73408, trivial⟩

theorem a73412 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1835.g73412 ⟨trivial, a73411, trivial⟩

theorem a73413 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1835.g73413 ⟨trivial, trivial, trivial⟩

theorem a73414 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1835.g73414 ⟨trivial, a73413, trivial⟩

theorem a73415 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1835.g73415 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73416 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1835.g73416 ⟨a73415, a73414, trivial, trivial⟩

theorem a73417 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1835.g73417 ⟨trivial, trivial, trivial⟩

theorem a73418 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1835.g73418 ⟨trivial, a73417, trivial⟩

theorem a73419 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1835.g73419 ⟨trivial, a73418, trivial, trivial⟩

theorem a73420 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1835.g73420 ⟨trivial, trivial, trivial⟩

theorem a73421 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1835.g73421 ⟨trivial, a73420, trivial⟩

theorem a73422 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1835.g73422 ⟨trivial, a73421, trivial, trivial⟩

theorem a73423 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1835.g73423 ⟨trivial, a73422, trivial⟩

theorem a73424 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1835.g73424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73425 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1835.g73425 ⟨a73424, a73423, a73419, trivial, trivial, a73416, trivial⟩

theorem a73426 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1835.g73426 ⟨a73425, a73412, a73401, trivial⟩

theorem a73427 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1835.g73427 ⟨trivial, a73426, trivial⟩

theorem a73428 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1835.g73428 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73429 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1835.g73429 ⟨a73428, trivial, trivial⟩

theorem a73430 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1835.g73430 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73431 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1835.g73431 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73432 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1835.g73432 ⟨a73431, trivial, trivial⟩

theorem a73433 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1835.g73433 ⟨trivial, a73432, trivial⟩

theorem a73434 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1835.g73434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73435 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1835.g73435 ⟨a73434, a73433, a73430, a73429, trivial⟩

theorem a73436 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1835.g73436 ⟨trivial, trivial, trivial, trivial⟩

theorem a73437 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1835.g73437 ⟨trivial, trivial, a73436, trivial⟩

theorem a73438 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1835.g73438 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73439 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1835.g73439 ⟨trivial, trivial, a73438, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
