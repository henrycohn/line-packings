module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1056
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1057
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1058
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1059
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0261
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0262
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0263

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a42240 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1056.g42240 ⟨trivial, trivial, a42239, trivial, trivial, trivial, trivial, trivial⟩

theorem a42241 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1056.g42241 ⟨a42240, trivial, trivial, trivial, trivial⟩

theorem a42242 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1056.g42242 ⟨a42241, a42236, trivial⟩

theorem a42243 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1056.g42243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42244 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1056.g42244 ⟨a42243, trivial, trivial, trivial, trivial, trivial⟩

theorem a42245 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1056.g42245 ⟨a42244, a42242, trivial⟩

theorem a42246 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1056.g42246 ⟨trivial, a42245, trivial⟩

theorem a42247 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1056.g42247 ⟨trivial, trivial, trivial⟩

theorem a42248 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1056.g42248 ⟨trivial, a42247, trivial⟩

theorem a42249 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1056.g42249 ⟨trivial, trivial, trivial⟩

theorem a42250 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1056.g42250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42251 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1056.g42251 ⟨a42250, trivial, a42249, trivial⟩

theorem a42252 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1056.g42252 ⟨trivial, a42251, trivial⟩

theorem a42253 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1056.g42253 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42254 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1056.g42254 ⟨trivial, a42253, trivial⟩

theorem a42255 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1056.g42255 ⟨trivial, a42254, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42256 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1056.g42256 ⟨a42255, a42252, trivial, trivial, trivial, a42248, trivial⟩

theorem a42257 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1056.g42257 ⟨a42256, a42246, trivial, trivial⟩

theorem a42258 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1056.g42258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42259 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1056.g42259 ⟨a42258, trivial, trivial, trivial, trivial⟩

theorem a42260 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1056.g42260 ⟨a42259, trivial, trivial⟩

theorem a42261 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1056.g42261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42262 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1056.g42262 ⟨a42261, trivial, trivial, trivial, trivial, trivial⟩

theorem a42263 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1056.g42263 ⟨a42262, a42260, trivial⟩

theorem a42264 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1056.g42264 ⟨trivial, a42263, trivial⟩

theorem a42265 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1056.g42265 ⟨trivial, trivial, trivial, trivial⟩

theorem a42266 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1056.g42266 ⟨trivial, trivial, trivial, trivial⟩

theorem a42267 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1056.g42267 ⟨trivial, a42266, trivial⟩

theorem a42268 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1056.g42268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42269 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 7 Block1056.g42269 ⟨a42268, a42267, a42265, trivial, trivial, trivial, trivial⟩

theorem a42270 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1056.g42270 ⟨a42269, a42264, trivial, trivial⟩

theorem a42271 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1056.g42271 ⟨trivial, a42270, trivial⟩

theorem a42272 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1056.g42272 ⟨trivial, trivial, trivial⟩

theorem a42273 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1056.g42273 ⟨trivial, a42272, trivial⟩

theorem a42274 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1056.g42274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42275 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1056.g42275 ⟨a42274, a42273, trivial, trivial, trivial⟩

theorem a42276 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1056.g42276 ⟨trivial, trivial, trivial, trivial⟩

theorem a42277 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1056.g42277 ⟨trivial, a42276, trivial⟩

theorem a42278 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1056.g42278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42279 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1056.g42279 ⟨a42278, a42277, trivial, trivial, trivial⟩

theorem a42280 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1057.g42280 ⟨trivial, a42279, trivial⟩

theorem a42281 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1057.g42281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42282 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1057.g42282 ⟨a42281, a42280, trivial, trivial, trivial, trivial, a42275, trivial⟩

theorem a42283 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1057.g42283 ⟨a42282, a42271, trivial, a42257, trivial⟩

theorem a42284 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1057.g42284 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42285 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1057.g42285 ⟨trivial, a42284, trivial⟩

theorem a42286 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1057.g42286 ⟨a42285, a42283, trivial⟩

theorem a42287 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1057.g42287 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42288 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1057.g42288 ⟨a42287, trivial, trivial⟩

theorem a42289 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1057.g42289 ⟨trivial, a42288, trivial⟩

theorem a42290 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1057.g42290 ⟨trivial, a42289, trivial⟩

theorem a42291 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1057.g42291 ⟨trivial, a42290, trivial⟩

theorem a42292 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1057.g42292 ⟨trivial, a42291, trivial⟩

theorem a42293 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1057.g42293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42294 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1057.g42294 ⟨a42293, a42292, trivial, trivial, trivial⟩

theorem a42295 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1057.g42295 ⟨trivial, trivial, trivial⟩

theorem a42296 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1057.g42296 ⟨trivial, a42295, trivial⟩

theorem a42297 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1057.g42297 ⟨trivial, a42296, trivial, trivial, trivial⟩

theorem a42298 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1057.g42298 ⟨trivial, a42297, trivial⟩

theorem a42299 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1057.g42299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42300 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1057.g42300 ⟨a42299, a42298, trivial, trivial, a42294, trivial⟩

theorem a42301 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1057.g42301 ⟨trivial, trivial, trivial, trivial⟩

theorem a42302 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1057.g42302 ⟨trivial, a42301, trivial⟩

theorem a42303 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1057.g42303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42304 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1057.g42304 ⟨a42303, a42302, trivial, trivial⟩

theorem a42305 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1057.g42305 ⟨trivial, a42304, trivial⟩

theorem a42306 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1057.g42306 ⟨a42305, trivial⟩

theorem a42307 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1057.g42307 ⟨trivial, a42306, trivial, trivial⟩

theorem a42308 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1057.g42308 ⟨trivial, a42307, trivial⟩

theorem a42309 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1057.g42309 ⟨trivial, trivial, trivial⟩

theorem a42310 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1057.g42310 ⟨trivial, a42309, trivial⟩

theorem a42311 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1057.g42311 ⟨trivial, a42310, trivial, trivial⟩

theorem a42312 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1057.g42312 ⟨trivial, trivial, a42311, trivial⟩

theorem a42313 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1057.g42313 ⟨trivial, a42312, trivial⟩

theorem a42314 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1057.g42314 ⟨trivial, a42313, trivial, trivial⟩

theorem a42315 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1057.g42315 ⟨trivial, trivial, trivial⟩

theorem a42316 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1057.g42316 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42317 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1057.g42317 ⟨a42316, a42315, trivial⟩

theorem a42318 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1057.g42318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42319 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1057.g42319 ⟨a42318, a42317, trivial⟩

theorem a42320 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1058.g42320 ⟨trivial, a42319, trivial⟩

theorem a42321 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1058.g42321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42322 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1058.g42322 ⟨a42321, a42320, trivial, trivial, trivial⟩

theorem a42323 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1058.g42323 ⟨trivial, trivial, trivial⟩

theorem a42324 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1058.g42324 ⟨trivial, a42323, trivial⟩

theorem a42325 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1058.g42325 ⟨trivial, a42324, trivial, trivial⟩

theorem a42326 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1058.g42326 ⟨trivial, trivial, trivial⟩

theorem a42327 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1058.g42327 ⟨trivial, a42326, trivial⟩

theorem a42328 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1058.g42328 ⟨trivial, a42327, trivial⟩

theorem a42329 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1058.g42329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42330 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1058.g42330 ⟨a42329, a42328, a42325, trivial, trivial⟩

theorem a42331 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1058.g42331 ⟨trivial, a42330, trivial⟩

theorem a42332 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1058.g42332 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42333 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1058.g42333 ⟨a42332, a42331, trivial, trivial, a42322, trivial⟩

theorem a42334 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1058.g42334 ⟨trivial, a42333, trivial⟩

theorem a42335 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1058.g42335 ⟨trivial, trivial, trivial⟩

theorem a42336 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1058.g42336 ⟨trivial, a42335, trivial, trivial, trivial, trivial⟩

theorem a42337 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1058.g42337 ⟨trivial, trivial, trivial, trivial, trivial, a42336, trivial⟩

theorem a42338 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1058.g42338 ⟨trivial, trivial, trivial⟩

theorem a42339 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1058.g42339 ⟨trivial, a42338, trivial, trivial, trivial⟩

theorem a42340 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1058.g42340 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42341 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1058.g42341 ⟨trivial, a42340, trivial⟩

theorem a42342 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1058.g42342 ⟨trivial, a42341, trivial, a42339, trivial⟩

theorem a42343 : GoodAt (mkPar 12 5) tab12 [1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1058.g42343 ⟨a42342, trivial⟩

theorem a42344 : GoodAt (mkPar 12 5) tab12 [5, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1058.g42344 ⟨trivial, a42343, trivial, trivial⟩

theorem a42345 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1058.g42345 ⟨trivial, trivial, trivial, trivial⟩

theorem a42346 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1058.g42346 ⟨trivial, a42345, trivial⟩

theorem a42347 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1058.g42347 ⟨trivial, a42346, trivial, trivial, trivial, trivial⟩

theorem a42348 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1058.g42348 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42349 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1058.g42349 ⟨trivial, a42348, trivial⟩

theorem a42350 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1058.g42350 ⟨trivial, a42349, trivial, trivial, trivial, a42347, trivial⟩

theorem a42351 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1058.g42351 ⟨trivial, a42350, trivial⟩

theorem a42352 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1058.g42352 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42353 : GoodAt (mkPar 12 5) tab12 [7, 8, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1058.g42353 ⟨a42352, trivial⟩

theorem a42354 : GoodAt (mkPar 12 5) tab12 [8, 8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 127 Block1058.g42354 ⟨a42353, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42355 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 94 Block1058.g42355 ⟨a42354, a42351, trivial, a42344, trivial, trivial, trivial, trivial, a42337, trivial⟩

theorem a42356 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 78 Block1058.g42356 ⟨a42355, a42334, trivial, a42314, a42308, trivial, trivial, trivial, a42300, trivial⟩

theorem a42357 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1058.g42357 ⟨a42356, a42286, trivial, a42230, trivial, trivial, trivial, a42224, trivial⟩

theorem a42358 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1058.g42358 ⟨a42357, a42177, trivial, trivial, trivial, a42084, trivial⟩

theorem a42359 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1058.g42359 ⟨a42358, a41986, a41843, trivial⟩

theorem a42360 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1059.g42360 ⟨trivial, trivial, trivial⟩

theorem a42361 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1059.g42361 ⟨trivial, trivial, trivial, a42360, trivial⟩

theorem a42362 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1059.g42362 ⟨a42361, trivial, trivial⟩

theorem a42363 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1059.g42363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42364 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1059.g42364 ⟨a42363, trivial, trivial⟩

theorem a42365 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1059.g42365 ⟨trivial, a42364, trivial⟩

theorem a42366 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1059.g42366 ⟨trivial, trivial, trivial, trivial⟩

theorem a42367 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1059.g42367 ⟨trivial, a42366, trivial⟩

theorem a42368 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1059.g42368 ⟨trivial, a42367, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42369 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1059.g42369 ⟨a42368, a42365, trivial, trivial, trivial⟩

theorem a42370 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1059.g42370 ⟨a42369, trivial, trivial⟩

theorem a42371 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1059.g42371 ⟨trivial, a42370, trivial⟩

theorem a42372 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1059.g42372 ⟨trivial, trivial, trivial, trivial⟩

theorem a42373 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1059.g42373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42374 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1059.g42374 ⟨a42373, trivial, trivial⟩

theorem a42375 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1059.g42375 ⟨trivial, a42374, trivial⟩

theorem a42376 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1059.g42376 ⟨trivial, a42375, trivial, trivial⟩

theorem a42377 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1059.g42377 ⟨trivial, a42376, trivial⟩

theorem a42378 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1059.g42378 ⟨trivial, a42377, trivial⟩

theorem a42379 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1059.g42379 ⟨trivial, trivial, trivial, trivial⟩

theorem a42380 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1059.g42380 ⟨trivial, a42379, trivial⟩

theorem a42381 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1059.g42381 ⟨trivial, a42380, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42382 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1059.g42382 ⟨a42381, a42378, trivial, trivial, a42372, trivial⟩

theorem a42383 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1059.g42383 ⟨a42382, a42371, trivial⟩

theorem a42384 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1059.g42384 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42385 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1059.g42385 ⟨a42384, trivial, trivial⟩

theorem a42386 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1059.g42386 ⟨trivial, a42385, trivial⟩

theorem a42387 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1059.g42387 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42388 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1059.g42388 ⟨a42387, a42386, trivial, trivial, trivial, trivial⟩

theorem a42389 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1059.g42389 ⟨a42388, trivial, trivial⟩

theorem a42390 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1059.g42390 ⟨trivial, trivial, trivial⟩

theorem a42391 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1059.g42391 ⟨trivial, a42390, trivial⟩

theorem a42392 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1059.g42392 ⟨trivial, a42391, trivial, trivial⟩

theorem a42393 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1059.g42393 ⟨trivial, a42392, trivial⟩

theorem a42394 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1059.g42394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42395 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1059.g42395 ⟨a42394, a42393, trivial, trivial, trivial⟩

theorem a42396 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1059.g42396 ⟨a42395, a42389, trivial⟩

theorem a42397 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1059.g42397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42398 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1059.g42398 ⟨a42397, trivial, trivial⟩

theorem a42399 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1059.g42399 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
