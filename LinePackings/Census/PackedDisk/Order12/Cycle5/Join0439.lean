module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1756
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1757
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1758
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1759
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0437
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0438

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a70240 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1756.g70240 ⟨trivial, a70239, trivial⟩

theorem a70241 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1756.g70241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70242 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block1756.g70242 ⟨a70241, a70240, trivial, trivial, trivial, trivial, trivial, trivial, a70235, trivial⟩

theorem a70243 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1756.g70243 ⟨a70242, a70232, a70195, a70192, trivial, trivial, a70191, trivial⟩

theorem a70244 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1756.g70244 ⟨a70243, a70169, a70019, a70006, trivial⟩

theorem a70245 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1756.g70245 ⟨trivial, trivial, trivial⟩

theorem a70246 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1756.g70246 ⟨trivial, a70245, trivial⟩

theorem a70247 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1756.g70247 ⟨trivial, a70246, trivial, trivial⟩

theorem a70248 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1756.g70248 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70249 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1756.g70249 ⟨a70248, trivial, trivial⟩

theorem a70250 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1756.g70250 ⟨trivial, a70249, trivial⟩

theorem a70251 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1756.g70251 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70252 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1756.g70252 ⟨a70251, trivial, a70250, trivial⟩

theorem a70253 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1756.g70253 ⟨trivial, a70252, trivial⟩

theorem a70254 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1756.g70254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70255 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1756.g70255 ⟨a70254, a70253, trivial, a70247, trivial⟩

theorem a70256 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1756.g70256 ⟨trivial, a70255, trivial⟩

theorem a70257 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1756.g70257 ⟨a70256, a70244, trivial⟩

theorem a70258 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1756.g70258 ⟨trivial, trivial, trivial, trivial⟩

theorem a70259 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1756.g70259 ⟨a70258, trivial⟩

theorem a70260 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1756.g70260 ⟨trivial, a70259, trivial⟩

theorem a70261 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1756.g70261 ⟨trivial, trivial, trivial, trivial⟩

theorem a70262 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1756.g70262 ⟨trivial, a70261, trivial⟩

theorem a70263 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1756.g70263 ⟨trivial, a70262, trivial⟩

theorem a70264 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1756.g70264 ⟨trivial, a70263, trivial, trivial, trivial, trivial, trivial⟩

theorem a70265 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1756.g70265 ⟨a70264, trivial, trivial⟩

theorem a70266 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1756.g70266 ⟨trivial, a70265, trivial⟩

theorem a70267 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1756.g70267 ⟨trivial, a70266, trivial⟩

theorem a70268 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1756.g70268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70269 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1756.g70269 ⟨a70268, a70267, a70260, trivial⟩

theorem a70270 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1756.g70270 ⟨trivial, trivial, trivial⟩

theorem a70271 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1756.g70271 ⟨trivial, trivial, a70270, trivial⟩

theorem a70272 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1756.g70272 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70273 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1756.g70273 ⟨trivial, trivial, trivial, trivial⟩

theorem a70274 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1756.g70274 ⟨trivial, a70273, trivial⟩

theorem a70275 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1756.g70275 ⟨trivial, a70274, trivial, trivial⟩

theorem a70276 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1756.g70276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70277 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1756.g70277 ⟨a70276, a70275, a70272, trivial, trivial⟩

theorem a70278 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1756.g70278 ⟨a70277, trivial, trivial⟩

theorem a70279 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1756.g70279 ⟨trivial, a70278, trivial⟩

theorem a70280 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1757.g70280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70281 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1757.g70281 ⟨a70280, trivial, trivial⟩

theorem a70282 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1757.g70282 ⟨trivial, a70281, trivial⟩

theorem a70283 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1757.g70283 ⟨trivial, a70282, trivial⟩

theorem a70284 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1757.g70284 ⟨trivial, trivial, trivial, trivial⟩

theorem a70285 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1757.g70285 ⟨trivial, a70284, trivial⟩

theorem a70286 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1757.g70286 ⟨trivial, a70285, trivial⟩

theorem a70287 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1757.g70287 ⟨trivial, a70286, trivial, trivial⟩

theorem a70288 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1757.g70288 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70289 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 23 Block1757.g70289 ⟨a70288, trivial, a70287, trivial, trivial, trivial, trivial⟩

theorem a70290 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1757.g70290 ⟨a70289, a70283, a70279, trivial⟩

theorem a70291 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1757.g70291 ⟨trivial, a70290, trivial⟩

theorem a70292 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1757.g70292 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70293 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1757.g70293 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70294 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1757.g70294 ⟨trivial, a70293, trivial⟩

theorem a70295 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1757.g70295 ⟨trivial, a70294, trivial, trivial, trivial, trivial, trivial, a70292, trivial⟩

theorem a70296 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1757.g70296 ⟨a70295, a70291, a70271, a70269, trivial⟩

theorem a70297 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1757.g70297 ⟨trivial, trivial, trivial, trivial⟩

theorem a70298 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1757.g70298 ⟨trivial, a70297, trivial⟩

theorem a70299 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1757.g70299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70300 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1757.g70300 ⟨a70299, a70298, trivial, trivial⟩

theorem a70301 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1757.g70301 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70302 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1757.g70302 ⟨a70301, a70300, trivial⟩

theorem a70303 : GoodAt (mkPar 12 5) tab12 [1, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1757.g70303 ⟨a70302, trivial⟩

theorem a70304 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1757.g70304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70305 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1757.g70305 ⟨a70304, trivial, trivial, trivial⟩

theorem a70306 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1757.g70306 ⟨trivial, a70305, trivial⟩

theorem a70307 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1757.g70307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70308 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1757.g70308 ⟨a70307, a70306, trivial, trivial⟩

theorem a70309 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1757.g70309 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70310 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1757.g70310 ⟨a70309, a70308, trivial⟩

theorem a70311 : GoodAt (mkPar 12 5) tab12 [2, 3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1757.g70311 ⟨a70310, trivial⟩

theorem a70312 : GoodAt (mkPar 12 5) tab12 [3, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block1757.g70312 ⟨trivial, a70311, a70303, trivial, trivial⟩

theorem a70313 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1757.g70313 ⟨trivial, trivial, trivial, trivial⟩

theorem a70314 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1757.g70314 ⟨a70313, trivial⟩

theorem a70315 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1757.g70315 ⟨trivial, trivial, a70314, trivial⟩

theorem a70316 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1757.g70316 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70317 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1757.g70317 ⟨a70316, trivial, trivial⟩

theorem a70318 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1757.g70318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70319 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1757.g70319 ⟨a70318, a70317, trivial⟩

theorem a70320 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1758.g70320 ⟨trivial, a70319, trivial⟩

theorem a70321 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1758.g70321 ⟨trivial, a70320, trivial, trivial⟩

theorem a70322 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1758.g70322 ⟨trivial, trivial, trivial⟩

theorem a70323 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1758.g70323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70324 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1758.g70324 ⟨a70323, trivial, a70322, trivial⟩

theorem a70325 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1758.g70325 ⟨trivial, a70324, trivial⟩

theorem a70326 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1758.g70326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70327 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1758.g70327 ⟨a70326, a70325, trivial, a70321, trivial⟩

theorem a70328 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1758.g70328 ⟨trivial, trivial, trivial, trivial⟩

theorem a70329 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1758.g70329 ⟨trivial, a70328, trivial⟩

theorem a70330 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1758.g70330 ⟨trivial, a70329, trivial, trivial, trivial⟩

theorem a70331 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1758.g70331 ⟨a70330, trivial⟩

theorem a70332 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1758.g70332 ⟨a70331, trivial, a70327, trivial⟩

theorem a70333 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1758.g70333 ⟨trivial, trivial, trivial, trivial⟩

theorem a70334 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block1758.g70334 ⟨trivial, trivial, a70333, trivial, trivial⟩

theorem a70335 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1758.g70335 ⟨a70334, trivial⟩

theorem a70336 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1758.g70336 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70337 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1758.g70337 ⟨a70336, a70335, trivial⟩

theorem a70338 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1758.g70338 ⟨trivial, trivial, trivial⟩

theorem a70339 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1758.g70339 ⟨trivial, trivial, a70338, trivial⟩

theorem a70340 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1758.g70340 ⟨trivial, trivial, trivial, trivial⟩

theorem a70341 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 1, 0, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1758.g70341 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70342 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 1, 0, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1758.g70342 ⟨trivial, trivial, a70341, trivial⟩

theorem a70343 : GoodAt (mkPar 12 5) tab12 [1, 5, 1, 0, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1758.g70343 ⟨trivial, a70342, trivial⟩

theorem a70344 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1758.g70344 ⟨trivial, a70343, trivial, trivial⟩

theorem a70345 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1758.g70345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70346 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 15 Block1758.g70346 ⟨a70345, a70344, a70340, trivial, trivial, trivial, trivial, trivial⟩

theorem a70347 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1758.g70347 ⟨a70346, trivial, trivial⟩

theorem a70348 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1758.g70348 ⟨trivial, trivial, trivial, trivial⟩

theorem a70349 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1758.g70349 ⟨trivial, trivial, trivial, trivial⟩

theorem a70350 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 54 Block1758.g70350 ⟨trivial, trivial, a70349, trivial, trivial, a70348, trivial⟩

theorem a70351 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1758.g70351 ⟨a70350, a70347, trivial⟩

theorem a70352 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1758.g70352 ⟨trivial, a70351, trivial⟩

theorem a70353 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1758.g70353 ⟨trivial, trivial, trivial, trivial⟩

theorem a70354 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1758.g70354 ⟨trivial, a70353, trivial⟩

theorem a70355 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1758.g70355 ⟨trivial, a70354, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70356 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1758.g70356 ⟨a70355, a70352, a70339, a70337, trivial⟩

theorem a70357 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1758.g70357 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70358 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1758.g70358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70359 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1758.g70359 ⟨a70358, trivial, trivial⟩

theorem a70360 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1759.g70360 ⟨trivial, a70359, trivial⟩

theorem a70361 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1759.g70361 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70362 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1759.g70362 ⟨a70361, trivial, a70360, trivial⟩

theorem a70363 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1759.g70363 ⟨trivial, trivial, a70362, trivial⟩

theorem a70364 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1759.g70364 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70365 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1759.g70365 ⟨trivial, trivial, trivial, trivial⟩

theorem a70366 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1759.g70366 ⟨trivial, a70365, trivial⟩

theorem a70367 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1759.g70367 ⟨trivial, a70366, trivial, trivial⟩

theorem a70368 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1759.g70368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70369 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block1759.g70369 ⟨a70368, a70367, a70364, trivial, trivial, trivial⟩

theorem a70370 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1759.g70370 ⟨a70369, trivial, trivial⟩

theorem a70371 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1759.g70371 ⟨trivial, trivial, trivial, trivial⟩

theorem a70372 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1759.g70372 ⟨trivial, a70371, trivial⟩

theorem a70373 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1759.g70373 ⟨trivial, a70372, trivial, trivial⟩

theorem a70374 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block1759.g70374 ⟨trivial, trivial, a70373, trivial, trivial, trivial, trivial⟩

theorem a70375 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1759.g70375 ⟨a70374, a70370, trivial⟩

theorem a70376 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1759.g70376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70377 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1759.g70377 ⟨a70376, trivial, trivial⟩

theorem a70378 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1759.g70378 ⟨trivial, a70377, trivial⟩

theorem a70379 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1759.g70379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70380 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1759.g70380 ⟨a70379, trivial, trivial⟩

theorem a70381 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1759.g70381 ⟨trivial, a70380, trivial⟩

theorem a70382 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1759.g70382 ⟨trivial, a70381, trivial⟩

theorem a70383 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1759.g70383 ⟨trivial, a70382, a70378, trivial⟩

theorem a70384 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1759.g70384 ⟨trivial, trivial, trivial, trivial⟩

theorem a70385 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1759.g70385 ⟨trivial, a70384, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70386 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1759.g70386 ⟨a70385, trivial, trivial⟩

theorem a70387 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1759.g70387 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70388 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1759.g70388 ⟨a70387, a70386, trivial⟩

theorem a70389 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1759.g70389 ⟨trivial, a70388, trivial⟩

theorem a70390 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1759.g70390 ⟨trivial, trivial, trivial, trivial⟩

theorem a70391 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1759.g70391 ⟨trivial, trivial, trivial, trivial⟩

theorem a70392 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1759.g70392 ⟨trivial, trivial, trivial, trivial⟩

theorem a70393 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1759.g70393 ⟨trivial, trivial, a70392, trivial⟩

theorem a70394 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1759.g70394 ⟨trivial, a70393, trivial⟩

theorem a70395 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1759.g70395 ⟨trivial, a70394, a70391, trivial⟩

theorem a70396 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1759.g70396 ⟨trivial, trivial, trivial, trivial⟩

theorem a70397 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1759.g70397 ⟨trivial, a70396, trivial⟩

theorem a70398 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1759.g70398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70399 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1759.g70399 ⟨a70398, a70397, a70395, trivial, trivial, trivial, a70390, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
