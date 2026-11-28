module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1156
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1157
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1158
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1159
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0288

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a46240 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1156.g46240 ⟨a46239, a46238, trivial, trivial, a46236, trivial⟩

theorem a46241 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1156.g46241 ⟨a46240, a46235, trivial⟩

theorem a46242 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1156.g46242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46243 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1156.g46243 ⟨trivial, trivial, a46242, trivial⟩

theorem a46244 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1156.g46244 ⟨trivial, trivial, trivial, trivial, trivial, a46243, trivial⟩

theorem a46245 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1156.g46245 ⟨trivial, trivial, a46244, trivial⟩

theorem a46246 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1156.g46246 ⟨a46245, trivial⟩

theorem a46247 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1156.g46247 ⟨trivial, a46246, trivial, trivial, trivial, trivial⟩

theorem a46248 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1156.g46248 ⟨a46247, trivial, trivial, trivial⟩

theorem a46249 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1156.g46249 ⟨a46248, trivial, trivial⟩

theorem a46250 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1156.g46250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46251 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1156.g46251 ⟨trivial, trivial, a46250, trivial⟩

theorem a46252 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1156.g46252 ⟨trivial, a46251, trivial⟩

theorem a46253 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1156.g46253 ⟨trivial, a46252, trivial, trivial, trivial⟩

theorem a46254 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1156.g46254 ⟨trivial, a46253, trivial⟩

theorem a46255 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1156.g46255 ⟨trivial, a46254, trivial, trivial, trivial, trivial, trivial⟩

theorem a46256 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1156.g46256 ⟨a46255, trivial, trivial, trivial⟩

theorem a46257 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1156.g46257 ⟨a46256, a46249, trivial⟩

theorem a46258 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1156.g46258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46259 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1156.g46259 ⟨a46258, trivial, trivial, trivial, trivial⟩

theorem a46260 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1156.g46260 ⟨a46259, a46257, trivial⟩

theorem a46261 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1156.g46261 ⟨trivial, trivial, trivial, trivial⟩

theorem a46262 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1156.g46262 ⟨trivial, trivial, trivial⟩

theorem a46263 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1156.g46263 ⟨trivial, a46262, trivial⟩

theorem a46264 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1156.g46264 ⟨trivial, a46263, trivial⟩

theorem a46265 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1156.g46265 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46266 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1156.g46266 ⟨a46265, a46264, trivial, trivial, a46261, trivial⟩

theorem a46267 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1156.g46267 ⟨a46266, a46260, trivial⟩

theorem a46268 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1156.g46268 ⟨trivial, a46267, trivial⟩

theorem a46269 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1156.g46269 ⟨trivial, trivial, trivial⟩

theorem a46270 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1156.g46270 ⟨trivial, trivial, trivial⟩

theorem a46271 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1156.g46271 ⟨trivial, a46270, trivial⟩

theorem a46272 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1156.g46272 ⟨trivial, a46271, trivial⟩

theorem a46273 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1156.g46273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46274 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1156.g46274 ⟨a46273, a46272, a46269, trivial⟩

theorem a46275 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1156.g46275 ⟨trivial, trivial, trivial⟩

theorem a46276 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1156.g46276 ⟨trivial, a46275, trivial⟩

theorem a46277 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1156.g46277 ⟨trivial, a46276, trivial, trivial, trivial⟩

theorem a46278 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1156.g46278 ⟨trivial, trivial, trivial⟩

theorem a46279 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1156.g46279 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46280 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1157.g46280 ⟨a46279, a46278, trivial⟩

theorem a46281 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1157.g46281 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46282 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1157.g46282 ⟨a46281, trivial, trivial, trivial⟩

theorem a46283 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1157.g46283 ⟨trivial, a46282, trivial⟩

theorem a46284 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1157.g46284 ⟨trivial, a46283, trivial⟩

theorem a46285 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1157.g46285 ⟨trivial, a46284, trivial⟩

theorem a46286 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1157.g46286 ⟨trivial, trivial, trivial, trivial⟩

theorem a46287 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1157.g46287 ⟨trivial, a46286, trivial⟩

theorem a46288 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1157.g46288 ⟨trivial, a46287, trivial, trivial, trivial, trivial, trivial⟩

theorem a46289 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1157.g46289 ⟨a46288, a46285, a46280, trivial⟩

theorem a46290 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1157.g46290 ⟨trivial, a46289, trivial⟩

theorem a46291 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1157.g46291 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46292 : GoodAt (mkPar 12 5) tab12 [3, 6, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1157.g46292 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46293 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 6, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1157.g46293 ⟨trivial, trivial, trivial, trivial⟩

theorem a46294 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 5, 6, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1157.g46294 ⟨trivial, trivial, trivial, trivial⟩

theorem a46295 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 5, 6, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1157.g46295 ⟨trivial, a46294, trivial⟩

theorem a46296 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1157.g46296 ⟨trivial, a46295, a46293, trivial⟩

theorem a46297 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1157.g46297 ⟨a46296, trivial⟩

theorem a46298 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1157.g46298 ⟨trivial, a46297, trivial, trivial, trivial⟩

theorem a46299 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1157.g46299 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46300 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1157.g46300 ⟨trivial, a46299, trivial⟩

theorem a46301 : GoodAt (mkPar 12 5) tab12 [8, 6, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1157.g46301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46302 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 86 Block1157.g46302 ⟨a46301, a46300, trivial, a46298, trivial, a46292, trivial, trivial, a46291, trivial⟩

theorem a46303 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1157.g46303 ⟨a46302, a46290, trivial, a46277, trivial, trivial, a46274, trivial⟩

theorem a46304 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1157.g46304 ⟨a46303, a46268, trivial, trivial, a46241, trivial⟩

theorem a46305 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1157.g46305 ⟨a46304, a46220, trivial⟩

theorem a46306 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1157.g46306 ⟨trivial, trivial, trivial, trivial⟩

theorem a46307 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1157.g46307 ⟨trivial, a46306, trivial⟩

theorem a46308 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1157.g46308 ⟨trivial, a46307, trivial, trivial, trivial, trivial, trivial⟩

theorem a46309 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1157.g46309 ⟨trivial, trivial, trivial⟩

theorem a46310 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1157.g46310 ⟨trivial, a46309, trivial, trivial, trivial, trivial, trivial⟩

theorem a46311 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1157.g46311 ⟨trivial, a46310, trivial⟩

theorem a46312 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1157.g46312 ⟨trivial, a46311, trivial, a46308, trivial⟩

theorem a46313 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1157.g46313 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46314 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1157.g46314 ⟨a46313, trivial, a46312, trivial⟩

theorem a46315 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1157.g46315 ⟨a46314, trivial⟩

theorem a46316 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1157.g46316 ⟨a46315, trivial, trivial, trivial⟩

theorem a46317 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1157.g46317 ⟨a46316, trivial, trivial⟩

theorem a46318 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1157.g46318 ⟨a46317, trivial⟩

theorem a46319 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1157.g46319 ⟨trivial, trivial, trivial, trivial⟩

theorem a46320 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1158.g46320 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46321 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1158.g46321 ⟨trivial, trivial, trivial, a46320, trivial⟩

theorem a46322 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1158.g46322 ⟨trivial, a46321, trivial⟩

theorem a46323 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1158.g46323 ⟨trivial, a46322, trivial, trivial⟩

theorem a46324 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1158.g46324 ⟨a46323, trivial⟩

theorem a46325 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1158.g46325 ⟨trivial, a46324, trivial, trivial, trivial, a46319, trivial⟩

theorem a46326 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1158.g46326 ⟨a46325, trivial, trivial, trivial, trivial⟩

theorem a46327 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1158.g46327 ⟨a46326, trivial, trivial⟩

theorem a46328 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1158.g46328 ⟨a46327, a46318, trivial⟩

theorem a46329 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1158.g46329 ⟨trivial, trivial, trivial⟩

theorem a46330 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1158.g46330 ⟨trivial, trivial, trivial, trivial⟩

theorem a46331 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1158.g46331 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46332 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1158.g46332 ⟨trivial, a46331, trivial⟩

theorem a46333 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1158.g46333 ⟨trivial, a46332, trivial, trivial⟩

theorem a46334 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1158.g46334 ⟨a46333, trivial⟩

theorem a46335 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1158.g46335 ⟨trivial, a46334, trivial, trivial⟩

theorem a46336 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1158.g46336 ⟨trivial, trivial, trivial, trivial⟩

theorem a46337 : GoodAt (mkPar 12 5) tab12 [6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1158.g46337 ⟨trivial, a46336, trivial⟩

theorem a46338 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 175 Block1158.g46338 ⟨trivial, a46337, trivial, a46335, trivial, trivial, trivial, trivial, trivial⟩

theorem a46339 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1158.g46339 ⟨a46338, trivial, trivial, trivial, a46330, trivial⟩

theorem a46340 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1158.g46340 ⟨a46339, trivial, trivial, a46329, trivial⟩

theorem a46341 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1158.g46341 ⟨a46340, a46328, trivial⟩

theorem a46342 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1158.g46342 ⟨trivial, trivial, trivial, trivial⟩

theorem a46343 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1158.g46343 ⟨trivial, a46342, trivial⟩

theorem a46344 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1158.g46344 ⟨trivial, trivial, trivial, trivial⟩

theorem a46345 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1158.g46345 ⟨a46344, trivial⟩

theorem a46346 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block1158.g46346 ⟨a46345, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46347 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1158.g46347 ⟨a46346, a46343, trivial, trivial, trivial, trivial, trivial⟩

theorem a46348 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1158.g46348 ⟨a46347, trivial, trivial, trivial⟩

theorem a46349 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1158.g46349 ⟨a46348, trivial, trivial⟩

theorem a46350 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1158.g46350 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46351 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1158.g46351 ⟨a46350, a46349, trivial⟩

theorem a46352 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1158.g46352 ⟨trivial, trivial, trivial⟩

theorem a46353 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1158.g46353 ⟨trivial, a46352, trivial⟩

theorem a46354 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1158.g46354 ⟨trivial, trivial, trivial⟩

theorem a46355 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1158.g46355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46356 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1158.g46356 ⟨a46355, a46354, trivial, trivial, trivial, trivial, trivial⟩

theorem a46357 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1158.g46357 ⟨a46356, a46353, a46351, trivial⟩

theorem a46358 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1158.g46358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46359 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1158.g46359 ⟨trivial, a46358, trivial⟩

theorem a46360 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1159.g46360 ⟨trivial, a46359, trivial, trivial, trivial, trivial, trivial⟩

theorem a46361 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1159.g46361 ⟨a46360, trivial, trivial, trivial⟩

theorem a46362 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1159.g46362 ⟨a46361, trivial, trivial⟩

theorem a46363 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1159.g46363 ⟨trivial, a46362, trivial⟩

theorem a46364 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1159.g46364 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46365 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1159.g46365 ⟨a46364, a46363, trivial⟩

theorem a46366 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1159.g46366 ⟨trivial, a46365, trivial⟩

theorem a46367 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1159.g46367 ⟨trivial, trivial, trivial, trivial⟩

theorem a46368 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1159.g46368 ⟨trivial, trivial, trivial, trivial⟩

theorem a46369 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1159.g46369 ⟨trivial, a46368, trivial⟩

theorem a46370 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1159.g46370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46371 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1159.g46371 ⟨a46370, a46369, trivial, a46367, trivial⟩

theorem a46372 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1159.g46372 ⟨trivial, trivial, trivial⟩

theorem a46373 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1159.g46373 ⟨trivial, a46372, trivial⟩

theorem a46374 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1159.g46374 ⟨trivial, a46373, trivial, trivial⟩

theorem a46375 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1159.g46375 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46376 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1159.g46376 ⟨a46375, trivial, trivial⟩

theorem a46377 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1159.g46377 ⟨trivial, a46376, trivial⟩

theorem a46378 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1159.g46378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46379 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1159.g46379 ⟨a46378, trivial, a46377, trivial⟩

theorem a46380 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1159.g46380 ⟨trivial, a46379, trivial⟩

theorem a46381 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1159.g46381 ⟨trivial, trivial, trivial, trivial⟩

theorem a46382 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1159.g46382 ⟨a46381, trivial⟩

theorem a46383 : GoodAt (mkPar 12 5) tab12 [1, 4, 7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1159.g46383 ⟨trivial, a46382, trivial, trivial⟩

theorem a46384 : GoodAt (mkPar 12 5) tab12 [4, 7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1159.g46384 ⟨trivial, trivial, a46383, trivial, trivial⟩

theorem a46385 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1159.g46385 ⟨trivial, trivial, trivial, trivial⟩

theorem a46386 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1159.g46386 ⟨trivial, a46385, trivial⟩

theorem a46387 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1159.g46387 ⟨trivial, a46386, trivial, trivial⟩

theorem a46388 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1159.g46388 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46389 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1159.g46389 ⟨trivial, a46388, trivial⟩

theorem a46390 : GoodAt (mkPar 12 5) tab12 [9, 7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1159.g46390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46391 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 10 175 Block1159.g46391 ⟨a46390, a46389, trivial, a46387, trivial, a46384, trivial, trivial, trivial, trivial, trivial⟩

theorem a46392 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1159.g46392 ⟨a46391, a46380, trivial, a46374, trivial, trivial, trivial, a46371, trivial⟩

theorem a46393 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1159.g46393 ⟨a46392, a46366, trivial, trivial, a46357, trivial⟩

theorem a46394 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1159.g46394 ⟨a46393, a46341, trivial⟩

theorem a46395 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1159.g46395 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46396 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1159.g46396 ⟨a46395, trivial, trivial⟩

theorem a46397 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1159.g46397 ⟨trivial, a46396, trivial⟩

theorem a46398 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1159.g46398 ⟨a46397, a46394, trivial⟩

theorem a46399 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1159.g46399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
