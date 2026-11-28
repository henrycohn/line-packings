module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2580
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2581
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2582
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2583
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0644

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a103200 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2580.g103200 ⟨a103199, a103194, trivial⟩

theorem a103201 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2580.g103201 ⟨trivial, a103200, trivial⟩

theorem a103202 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2580.g103202 ⟨trivial, trivial, trivial⟩

theorem a103203 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2580.g103203 ⟨trivial, trivial, a103202, trivial⟩

theorem a103204 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2580.g103204 ⟨trivial, trivial, trivial, trivial⟩

theorem a103205 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2580.g103205 ⟨trivial, trivial, trivial⟩

theorem a103206 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2580.g103206 ⟨trivial, a103205, a103204, trivial⟩

theorem a103207 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2580.g103207 ⟨trivial, a103206, trivial⟩

theorem a103208 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2580.g103208 ⟨trivial, a103207, trivial, trivial⟩

theorem a103209 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2580.g103209 ⟨trivial, trivial, trivial⟩

theorem a103210 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2580.g103210 ⟨trivial, trivial, a103209, trivial⟩

theorem a103211 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2580.g103211 ⟨trivial, a103210, trivial⟩

theorem a103212 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2580.g103212 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103213 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2580.g103213 ⟨a103212, a103211, a103208, trivial, trivial, trivial, a103203, trivial⟩

theorem a103214 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2580.g103214 ⟨a103213, a103201, a103184, a103176, trivial⟩

theorem a103215 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2580.g103215 ⟨trivial, a103214, trivial⟩

theorem a103216 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2580.g103216 ⟨trivial, trivial, trivial, trivial⟩

theorem a103217 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2580.g103217 ⟨a103216, a103215, a103164, trivial⟩

theorem a103218 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2580.g103218 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103219 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2580.g103219 ⟨a103218, trivial, trivial⟩

theorem a103220 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2580.g103220 ⟨trivial, trivial, trivial, trivial⟩

theorem a103221 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2580.g103221 ⟨trivial, a103220, trivial, trivial⟩

theorem a103222 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2580.g103222 ⟨trivial, a103221, trivial, trivial, trivial⟩

theorem a103223 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2580.g103223 ⟨a103222, a103219, trivial⟩

theorem a103224 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2580.g103224 ⟨trivial, trivial, trivial, trivial⟩

theorem a103225 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2580.g103225 ⟨trivial, trivial, a103224, trivial⟩

theorem a103226 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2580.g103226 ⟨trivial, trivial, a103225, trivial, trivial⟩

theorem a103227 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2580.g103227 ⟨trivial, trivial, trivial⟩

theorem a103228 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2580.g103228 ⟨trivial, a103227, trivial, trivial⟩

theorem a103229 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2580.g103229 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103230 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 7 Block2580.g103230 ⟨a103229, a103228, a103226, trivial, trivial, trivial, trivial⟩

theorem a103231 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2580.g103231 ⟨a103230, a103223, trivial⟩

theorem a103232 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2580.g103232 ⟨trivial, trivial, trivial, trivial⟩

theorem a103233 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2580.g103233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103234 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2580.g103234 ⟨a103233, a103232, trivial⟩

theorem a103235 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2580.g103235 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103236 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2580.g103236 ⟨a103235, a103234, trivial⟩

theorem a103237 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2580.g103237 ⟨trivial, trivial, a103236, trivial⟩

theorem a103238 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2580.g103238 ⟨trivial, trivial, a103237, trivial, trivial⟩

theorem a103239 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2580.g103239 ⟨trivial, trivial, trivial⟩

theorem a103240 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2581.g103240 ⟨trivial, trivial, trivial, trivial⟩

theorem a103241 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2581.g103241 ⟨trivial, a103240, trivial, trivial, trivial, trivial⟩

theorem a103242 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2581.g103242 ⟨a103241, a103239, trivial, trivial⟩

theorem a103243 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2581.g103243 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103244 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2581.g103244 ⟨trivial, a103243, trivial⟩

theorem a103245 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2581.g103245 ⟨trivial, a103244, trivial, trivial⟩

theorem a103246 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2581.g103246 ⟨trivial, a103245, trivial, trivial, trivial, trivial, trivial⟩

theorem a103247 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2581.g103247 ⟨a103246, a103242, trivial⟩

theorem a103248 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2581.g103248 ⟨trivial, trivial, trivial, trivial⟩

theorem a103249 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2581.g103249 ⟨trivial, trivial, trivial, trivial⟩

theorem a103250 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2581.g103250 ⟨trivial, a103249, trivial⟩

theorem a103251 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2581.g103251 ⟨trivial, a103250, trivial, trivial⟩

theorem a103252 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 54 Block2581.g103252 ⟨trivial, trivial, a103251, trivial, trivial, a103248, trivial⟩

theorem a103253 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2581.g103253 ⟨a103252, a103247, trivial⟩

theorem a103254 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2581.g103254 ⟨trivial, trivial, trivial, trivial⟩

theorem a103255 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2581.g103255 ⟨trivial, a103254, trivial⟩

theorem a103256 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2581.g103256 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103257 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2581.g103257 ⟨trivial, a103256, trivial⟩

theorem a103258 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2581.g103258 ⟨trivial, a103257, trivial, trivial⟩

theorem a103259 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2581.g103259 ⟨trivial, a103258, trivial, trivial, trivial, trivial⟩

theorem a103260 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2581.g103260 ⟨a103259, a103255, trivial, trivial⟩

theorem a103261 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2581.g103261 ⟨trivial, trivial, trivial, trivial⟩

theorem a103262 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2581.g103262 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103263 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2581.g103263 ⟨trivial, a103262, trivial⟩

theorem a103264 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2581.g103264 ⟨trivial, a103263, trivial, trivial⟩

theorem a103265 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2581.g103265 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103266 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2581.g103266 ⟨a103265, a103264, trivial, trivial, trivial, a103261, trivial⟩

theorem a103267 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2581.g103267 ⟨a103266, a103260, trivial⟩

theorem a103268 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2581.g103268 ⟨trivial, trivial, trivial, trivial⟩

theorem a103269 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2581.g103269 ⟨trivial, trivial, trivial⟩

theorem a103270 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2581.g103270 ⟨trivial, a103269, a103268, trivial⟩

theorem a103271 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2581.g103271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103272 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2581.g103272 ⟨trivial, a103271, trivial⟩

theorem a103273 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2581.g103273 ⟨trivial, a103272, trivial, trivial⟩

theorem a103274 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2581.g103274 ⟨trivial, a103273, trivial⟩

theorem a103275 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2581.g103275 ⟨trivial, a103274, trivial, trivial⟩

theorem a103276 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2581.g103276 ⟨trivial, trivial, trivial⟩

theorem a103277 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2581.g103277 ⟨trivial, a103276, trivial⟩

theorem a103278 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2581.g103278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103279 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2581.g103279 ⟨a103278, a103277, a103275, trivial, trivial, a103270, trivial⟩

theorem a103280 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2582.g103280 ⟨a103279, a103267, trivial⟩

theorem a103281 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2582.g103281 ⟨trivial, a103280, trivial⟩

theorem a103282 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2582.g103282 ⟨trivial, trivial, trivial, trivial⟩

theorem a103283 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2582.g103283 ⟨a103282, a103281, a103253, trivial⟩

theorem a103284 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2582.g103284 ⟨trivial, trivial, trivial, trivial⟩

theorem a103285 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2582.g103285 ⟨trivial, a103284, trivial⟩

theorem a103286 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2582.g103286 ⟨trivial, trivial, a103285, trivial⟩

theorem a103287 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2582.g103287 ⟨trivial, trivial, trivial, trivial⟩

theorem a103288 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2582.g103288 ⟨trivial, trivial, a103287, trivial⟩

theorem a103289 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2582.g103289 ⟨trivial, trivial, a103288, trivial⟩

theorem a103290 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2582.g103290 ⟨trivial, trivial, a103289, trivial, trivial⟩

theorem a103291 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2582.g103291 ⟨trivial, trivial, trivial⟩

theorem a103292 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2582.g103292 ⟨trivial, trivial, a103291, trivial⟩

theorem a103293 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2582.g103293 ⟨trivial, trivial, trivial, trivial⟩

theorem a103294 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2582.g103294 ⟨trivial, a103293, trivial⟩

theorem a103295 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2582.g103295 ⟨trivial, trivial, trivial, trivial⟩

theorem a103296 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2582.g103296 ⟨trivial, a103295, trivial⟩

theorem a103297 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2582.g103297 ⟨trivial, a103296, trivial⟩

theorem a103298 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2582.g103298 ⟨trivial, a103297, a103294, trivial⟩

theorem a103299 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2582.g103299 ⟨trivial, a103298, trivial⟩

theorem a103300 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2582.g103300 ⟨trivial, a103299, a103292, trivial⟩

theorem a103301 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2582.g103301 ⟨trivial, trivial, trivial⟩

theorem a103302 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2582.g103302 ⟨trivial, a103301, trivial⟩

theorem a103303 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2582.g103303 ⟨a103302, trivial⟩

theorem a103304 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2582.g103304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103305 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2582.g103305 ⟨a103304, a103303, a103300, a103290, trivial, trivial, trivial, a103286, trivial⟩

theorem a103306 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2582.g103306 ⟨a103305, a103283, a103238, a103231, trivial⟩

theorem a103307 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2582.g103307 ⟨trivial, trivial, trivial, trivial⟩

theorem a103308 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2582.g103308 ⟨trivial, a103307, trivial, trivial, trivial⟩

theorem a103309 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2582.g103309 ⟨trivial, a103308, trivial⟩

theorem a103310 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2582.g103310 ⟨a103309, a103306, trivial⟩

theorem a103311 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2582.g103311 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103312 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2582.g103312 ⟨trivial, trivial, trivial, a103311, trivial, trivial⟩

theorem a103313 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2582.g103313 ⟨trivial, trivial, trivial⟩

theorem a103314 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2582.g103314 ⟨trivial, a103313, trivial⟩

theorem a103315 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2582.g103315 ⟨trivial, a103314, trivial⟩

theorem a103316 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2582.g103316 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103317 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2582.g103317 ⟨a103316, a103315, a103312, trivial, trivial, trivial⟩

theorem a103318 : GoodAt (mkPar 12 5) tab12 [5, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2582.g103318 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103319 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2582.g103319 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103320 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 6, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2583.g103320 ⟨trivial, trivial, trivial⟩

theorem a103321 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 6, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2583.g103321 ⟨trivial, a103320, trivial⟩

theorem a103322 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2583.g103322 ⟨trivial, a103321, trivial, trivial⟩

theorem a103323 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 6, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2583.g103323 ⟨trivial, trivial, trivial⟩

theorem a103324 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 6, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2583.g103324 ⟨trivial, trivial, a103323, trivial⟩

theorem a103325 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2583.g103325 ⟨trivial, a103324, trivial⟩

theorem a103326 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2583.g103326 ⟨trivial, a103325, trivial, trivial, a103322, trivial⟩

theorem a103327 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2583.g103327 ⟨trivial, a103326, trivial⟩

theorem a103328 : GoodAt (mkPar 12 5) tab12 [6, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2583.g103328 ⟨trivial, a103327, a103319, trivial⟩

theorem a103329 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2583.g103329 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103330 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2583.g103330 ⟨trivial, trivial, trivial, trivial⟩

theorem a103331 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2583.g103331 ⟨trivial, a103330, trivial⟩

theorem a103332 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2583.g103332 ⟨trivial, a103331, trivial⟩

theorem a103333 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2583.g103333 ⟨trivial, a103332, trivial⟩

theorem a103334 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block2583.g103334 ⟨trivial, a103333, a103329, trivial, trivial, trivial⟩

theorem a103335 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2583.g103335 ⟨trivial, a103334, trivial⟩

theorem a103336 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2583.g103336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103337 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2583.g103337 ⟨a103336, a103335, a103328, a103318, trivial, trivial, trivial, trivial, a103317, trivial⟩

theorem a103338 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 0 Block2583.g103338 ⟨a103337, a103310, a103217, a103148, a103141, a103140, trivial⟩

theorem a103339 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2583.g103339 ⟨trivial, trivial, trivial, trivial⟩

theorem a103340 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2583.g103340 ⟨trivial, a103339, trivial, trivial, trivial⟩

theorem a103341 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 1, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2583.g103341 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103342 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 1, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2583.g103342 ⟨trivial, a103341, trivial⟩

theorem a103343 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2583.g103343 ⟨trivial, a103342, trivial, trivial⟩

theorem a103344 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 1, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2583.g103344 ⟨trivial, trivial, trivial, trivial⟩

theorem a103345 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2583.g103345 ⟨trivial, a103344, trivial, trivial, trivial⟩

theorem a103346 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2583.g103346 ⟨a103345, trivial⟩

theorem a103347 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block2583.g103347 ⟨trivial, a103346, a103343, trivial, trivial, a103340, trivial⟩

theorem a103348 : GoodAt (mkPar 12 5) tab12 [1, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2583.g103348 ⟨trivial, a103347, trivial⟩

theorem a103349 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2583.g103349 ⟨a103348, a103338, trivial⟩

theorem a103350 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 2, 0, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2583.g103350 ⟨trivial, trivial, trivial⟩

theorem a103351 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 2, 0, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2583.g103351 ⟨trivial, a103350, trivial⟩

theorem a103352 : GoodAt (mkPar 12 5) tab12 [2, 1, 2, 0, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2583.g103352 ⟨trivial, a103351, trivial⟩

theorem a103353 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2583.g103353 ⟨trivial, a103352, trivial, trivial, trivial⟩

theorem a103354 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2583.g103354 ⟨trivial, trivial, a103353, trivial, trivial⟩

theorem a103355 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2583.g103355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103356 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2583.g103356 ⟨a103355, a103354, trivial, trivial, trivial⟩

theorem a103357 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2583.g103357 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103358 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 3, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2583.g103358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103359 : GoodAt (mkPar 12 5) tab12 [2, 1, 3, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2583.g103359 ⟨trivial, a103358, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
