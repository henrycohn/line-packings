module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1732
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1733
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1734
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1735
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0432

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a69280 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1732.g69280 ⟨trivial, a69279, trivial⟩

theorem a69281 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1732.g69281 ⟨trivial, a69280, trivial⟩

theorem a69282 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1732.g69282 ⟨trivial, trivial, trivial⟩

theorem a69283 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1732.g69283 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69284 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1732.g69284 ⟨a69283, a69282, trivial⟩

theorem a69285 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1732.g69285 ⟨trivial, a69284, trivial⟩

theorem a69286 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1732.g69286 ⟨trivial, trivial, trivial, trivial⟩

theorem a69287 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1732.g69287 ⟨trivial, a69286, trivial⟩

theorem a69288 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block1732.g69288 ⟨trivial, a69287, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69289 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1732.g69289 ⟨a69288, a69285, a69281, trivial, trivial, a69276, trivial⟩

theorem a69290 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1732.g69290 ⟨a69289, trivial, trivial⟩

theorem a69291 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1732.g69291 ⟨trivial, trivial, trivial, trivial⟩

theorem a69292 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1732.g69292 ⟨trivial, trivial, trivial⟩

theorem a69293 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1732.g69293 ⟨trivial, a69292, trivial⟩

theorem a69294 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1732.g69294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69295 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1732.g69295 ⟨a69294, a69293, trivial, trivial, trivial, a69291, trivial⟩

theorem a69296 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1732.g69296 ⟨a69295, trivial, trivial⟩

theorem a69297 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1732.g69297 ⟨trivial, a69296, trivial⟩

theorem a69298 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1732.g69298 ⟨trivial, trivial, trivial⟩

theorem a69299 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1732.g69299 ⟨trivial, a69298, trivial⟩

theorem a69300 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1732.g69300 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69301 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1732.g69301 ⟨a69300, a69299, trivial, trivial⟩

theorem a69302 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1732.g69302 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69303 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1732.g69303 ⟨a69302, trivial, trivial⟩

theorem a69304 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1732.g69304 ⟨trivial, a69303, trivial⟩

theorem a69305 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1732.g69305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69306 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1732.g69306 ⟨a69305, a69304, trivial, trivial⟩

theorem a69307 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1732.g69307 ⟨trivial, a69306, trivial⟩

theorem a69308 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1732.g69308 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69309 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1732.g69309 ⟨a69308, a69307, trivial, trivial, trivial, a69301, trivial⟩

theorem a69310 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1732.g69310 ⟨a69309, a69297, a69290, trivial⟩

theorem a69311 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1732.g69311 ⟨trivial, trivial, trivial⟩

theorem a69312 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1732.g69312 ⟨trivial, a69311, trivial⟩

theorem a69313 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1732.g69313 ⟨trivial, trivial, trivial⟩

theorem a69314 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1732.g69314 ⟨trivial, a69313, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69315 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block1732.g69315 ⟨a69314, a69312, trivial, trivial, trivial, trivial, trivial⟩

theorem a69316 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1732.g69316 ⟨a69315, trivial, trivial⟩

theorem a69317 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1732.g69317 ⟨trivial, trivial, trivial, trivial⟩

theorem a69318 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1732.g69318 ⟨trivial, trivial, trivial⟩

theorem a69319 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1732.g69319 ⟨trivial, a69318, trivial⟩

theorem a69320 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1733.g69320 ⟨trivial, a69319, trivial, trivial⟩

theorem a69321 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69321 ⟨trivial, a69320, trivial⟩

theorem a69322 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1733.g69322 ⟨trivial, a69321, trivial, trivial, a69317, trivial⟩

theorem a69323 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1733.g69323 ⟨a69322, a69316, trivial⟩

theorem a69324 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69324 ⟨trivial, a69323, trivial⟩

theorem a69325 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1733.g69325 ⟨trivial, trivial, trivial⟩

theorem a69326 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1733.g69326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69327 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1733.g69327 ⟨a69326, a69325, trivial⟩

theorem a69328 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69328 ⟨trivial, a69327, trivial⟩

theorem a69329 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1733.g69329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69330 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1733.g69330 ⟨a69329, a69328, trivial, trivial⟩

theorem a69331 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1733.g69331 ⟨trivial, trivial, trivial⟩

theorem a69332 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69332 ⟨trivial, a69331, trivial⟩

theorem a69333 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1733.g69333 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69334 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1733.g69334 ⟨a69333, a69332, trivial, trivial⟩

theorem a69335 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69335 ⟨trivial, a69334, trivial⟩

theorem a69336 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1733.g69336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69337 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1733.g69337 ⟨a69336, a69335, trivial, a69330, trivial⟩

theorem a69338 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1733.g69338 ⟨trivial, trivial, trivial⟩

theorem a69339 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69339 ⟨trivial, a69338, trivial⟩

theorem a69340 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1733.g69340 ⟨trivial, a69339, trivial, trivial⟩

theorem a69341 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69341 ⟨trivial, a69340, trivial⟩

theorem a69342 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69342 ⟨trivial, a69341, trivial⟩

theorem a69343 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69343 ⟨trivial, a69342, trivial⟩

theorem a69344 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1733.g69344 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69345 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1733.g69345 ⟨a69344, trivial, trivial⟩

theorem a69346 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69346 ⟨trivial, a69345, trivial⟩

theorem a69347 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1733.g69347 ⟨trivial, a69346, trivial, trivial⟩

theorem a69348 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1733.g69348 ⟨trivial, trivial, trivial, trivial⟩

theorem a69349 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69349 ⟨trivial, a69348, trivial⟩

theorem a69350 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1733.g69350 ⟨trivial, a69349, a69347, trivial⟩

theorem a69351 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69351 ⟨trivial, a69350, trivial⟩

theorem a69352 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1733.g69352 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69353 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1733.g69353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69354 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1733.g69354 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69355 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69355 ⟨trivial, a69354, trivial⟩

theorem a69356 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1733.g69356 ⟨trivial, a69355, trivial, a69353, trivial⟩

theorem a69357 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1733.g69357 ⟨a69356, trivial⟩

theorem a69358 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69358 ⟨trivial, a69357, trivial⟩

theorem a69359 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1733.g69359 ⟨trivial, a69358, trivial⟩

theorem a69360 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1734.g69360 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69361 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1734.g69361 ⟨trivial, a69360, trivial⟩

theorem a69362 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1734.g69362 ⟨trivial, a69361, trivial, trivial⟩

theorem a69363 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1734.g69363 ⟨trivial, a69362, trivial⟩

theorem a69364 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1734.g69364 ⟨trivial, a69363, trivial⟩

theorem a69365 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1734.g69365 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69366 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1734.g69366 ⟨trivial, a69365, trivial⟩

theorem a69367 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1734.g69367 ⟨trivial, a69366, trivial, trivial, trivial⟩

theorem a69368 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1734.g69368 ⟨trivial, a69367, trivial⟩

theorem a69369 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1734.g69369 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69370 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block1734.g69370 ⟨a69369, a69368, a69364, a69359, trivial, trivial, trivial, a69352, trivial⟩

theorem a69371 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1734.g69371 ⟨a69370, a69351, a69343, trivial, trivial, trivial, a69337, trivial⟩

theorem a69372 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1734.g69372 ⟨a69371, a69324, trivial, trivial, a69310, trivial⟩

theorem a69373 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1734.g69373 ⟨a69372, a69275, trivial⟩

theorem a69374 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1734.g69374 ⟨trivial, trivial, trivial, trivial⟩

theorem a69375 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1734.g69375 ⟨a69374, trivial⟩

theorem a69376 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1734.g69376 ⟨trivial, a69375, trivial⟩

theorem a69377 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1734.g69377 ⟨trivial, a69376, trivial⟩

theorem a69378 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1734.g69378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69379 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1734.g69379 ⟨a69378, a69377, trivial, trivial⟩

theorem a69380 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1734.g69380 ⟨a69379, trivial, trivial⟩

theorem a69381 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1734.g69381 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69382 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1734.g69382 ⟨a69381, a69380, trivial⟩

theorem a69383 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1734.g69383 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69384 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1734.g69384 ⟨a69383, a69382, trivial⟩

theorem a69385 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1734.g69385 ⟨trivial, a69384, trivial⟩

theorem a69386 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1734.g69386 ⟨a69385, a69373, trivial⟩

theorem a69387 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1734.g69387 ⟨trivial, trivial, trivial, trivial⟩

theorem a69388 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1734.g69388 ⟨a69387, trivial⟩

theorem a69389 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1734.g69389 ⟨trivial, a69388, trivial, trivial, trivial⟩

theorem a69390 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1734.g69390 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69391 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1734.g69391 ⟨a69390, trivial, a69389, trivial⟩

theorem a69392 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1734.g69392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69393 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1734.g69393 ⟨trivial, trivial, a69392, trivial⟩

theorem a69394 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1734.g69394 ⟨trivial, trivial, a69393, trivial⟩

theorem a69395 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1734.g69395 ⟨trivial, a69394, trivial⟩

theorem a69396 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1734.g69396 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69397 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1734.g69397 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69398 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1734.g69398 ⟨trivial, a69397, trivial⟩

theorem a69399 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1734.g69399 ⟨a69398, trivial⟩

theorem a69400 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1735.g69400 ⟨trivial, a69399, trivial, trivial, trivial⟩

theorem a69401 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1735.g69401 ⟨trivial, trivial, trivial, trivial⟩

theorem a69402 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1735.g69402 ⟨trivial, trivial, a69401, trivial⟩

theorem a69403 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1735.g69403 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69404 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1735.g69404 ⟨a69403, a69402, trivial⟩

theorem a69405 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1735.g69405 ⟨trivial, a69404, trivial⟩

theorem a69406 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1735.g69406 ⟨trivial, trivial, trivial⟩

theorem a69407 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1735.g69407 ⟨a69406, trivial⟩

theorem a69408 : GoodAt (mkPar 12 5) tab12 [6, 2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block1735.g69408 ⟨a69407, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69409 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1735.g69409 ⟨a69408, a69405, a69400, a69396, trivial, trivial, a69395, trivial⟩

theorem a69410 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1735.g69410 ⟨a69409, a69391, trivial, trivial⟩

theorem a69411 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1735.g69411 ⟨a69410, trivial, trivial⟩

theorem a69412 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1735.g69412 ⟨trivial, trivial, trivial⟩

theorem a69413 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1735.g69413 ⟨trivial, a69412, trivial, trivial, trivial, trivial, trivial⟩

theorem a69414 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1735.g69414 ⟨a69413, trivial, trivial⟩

theorem a69415 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1735.g69415 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69416 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1735.g69416 ⟨a69415, trivial, trivial⟩

theorem a69417 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1735.g69417 ⟨trivial, a69416, trivial⟩

theorem a69418 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1735.g69418 ⟨trivial, trivial, trivial, trivial⟩

theorem a69419 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1735.g69419 ⟨trivial, trivial, trivial⟩

theorem a69420 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1735.g69420 ⟨trivial, a69419, trivial⟩

theorem a69421 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1735.g69421 ⟨trivial, a69420, trivial, trivial⟩

theorem a69422 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1735.g69422 ⟨trivial, a69421, trivial⟩

theorem a69423 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 183 Block1735.g69423 ⟨trivial, a69422, trivial, trivial, a69418, trivial, trivial, trivial, trivial⟩

theorem a69424 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1735.g69424 ⟨a69423, a69417, trivial, trivial, a69414, trivial⟩

theorem a69425 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1735.g69425 ⟨a69424, a69411, trivial⟩

theorem a69426 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1735.g69426 ⟨trivial, trivial, trivial⟩

theorem a69427 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1735.g69427 ⟨trivial, trivial, trivial, trivial⟩

theorem a69428 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1735.g69428 ⟨a69427, trivial⟩

theorem a69429 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1735.g69429 ⟨trivial, a69428, trivial, trivial⟩

theorem a69430 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1735.g69430 ⟨trivial, trivial, a69429, trivial⟩

theorem a69431 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1735.g69431 ⟨trivial, trivial, a69430, trivial⟩

theorem a69432 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1735.g69432 ⟨trivial, trivial, trivial⟩

theorem a69433 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1735.g69433 ⟨trivial, a69432, trivial, trivial⟩

theorem a69434 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1735.g69434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69435 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 95 Block1735.g69435 ⟨a69434, trivial, a69433, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69436 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1735.g69436 ⟨a69435, a69431, trivial, trivial, a69426, trivial⟩

theorem a69437 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1735.g69437 ⟨a69436, trivial, trivial⟩

theorem a69438 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1735.g69438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69439 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1735.g69439 ⟨a69438, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
