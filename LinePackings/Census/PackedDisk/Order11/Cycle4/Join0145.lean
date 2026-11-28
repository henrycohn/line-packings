module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0580
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0581
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0582
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0583
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0144

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a23200 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0580.g23200 ⟨a23199, trivial⟩

theorem a23201 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0580.g23201 ⟨trivial, trivial, trivial⟩

theorem a23202 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23202 ⟨trivial, a23201, trivial⟩

theorem a23203 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0580.g23203 ⟨trivial, trivial, a23202, trivial⟩

theorem a23204 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0580.g23204 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23205 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0580.g23205 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23206 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23206 ⟨trivial, a23205, trivial⟩

theorem a23207 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0580.g23207 ⟨trivial, a23206, trivial, trivial, trivial, trivial, trivial⟩

theorem a23208 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0580.g23208 ⟨a23207, a23204, trivial⟩

theorem a23209 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0580.g23209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23210 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23210 ⟨trivial, a23209, trivial⟩

theorem a23211 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0580.g23211 ⟨trivial, a23210, trivial, trivial, trivial, trivial⟩

theorem a23212 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0580.g23212 ⟨a23211, a23208, trivial⟩

theorem a23213 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0580.g23213 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23214 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0580.g23214 ⟨a23213, a23212, trivial⟩

theorem a23215 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23215 ⟨trivial, a23214, trivial⟩

theorem a23216 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0580.g23216 ⟨trivial, trivial, trivial⟩

theorem a23217 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0580.g23217 ⟨trivial, trivial, a23216, trivial⟩

theorem a23218 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0580.g23218 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23219 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0580.g23219 ⟨trivial, trivial, trivial⟩

theorem a23220 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 6, 3, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0580.g23220 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23221 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 3, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23221 ⟨trivial, a23220, trivial⟩

theorem a23222 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 3, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23222 ⟨trivial, a23221, trivial⟩

theorem a23223 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0580.g23223 ⟨trivial, a23222, a23219, trivial⟩

theorem a23224 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23224 ⟨trivial, a23223, trivial⟩

theorem a23225 : GoodAt (mkPar 11 4) tab11 [7, 3, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0580.g23225 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23226 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 54 Block0580.g23226 ⟨a23225, a23224, trivial, trivial, a23218, trivial, trivial, a23217, trivial⟩

theorem a23227 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0580.g23227 ⟨a23226, a23215, a23203, trivial, trivial⟩

theorem a23228 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0580.g23228 ⟨a23227, a23200, trivial⟩

theorem a23229 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0580.g23229 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23230 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0580.g23230 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23231 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0580.g23231 ⟨a23230, trivial⟩

theorem a23232 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23232 ⟨trivial, a23231, trivial⟩

theorem a23233 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23233 ⟨trivial, a23232, trivial⟩

theorem a23234 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0580.g23234 ⟨trivial, trivial, trivial, trivial⟩

theorem a23235 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0580.g23235 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23236 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23236 ⟨trivial, a23235, trivial⟩

theorem a23237 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0580.g23237 ⟨trivial, a23236, trivial, trivial, trivial, trivial⟩

theorem a23238 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0580.g23238 ⟨a23237, trivial⟩

theorem a23239 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23239 ⟨trivial, a23238, trivial⟩

theorem a23240 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0581.g23240 ⟨trivial, trivial, trivial, trivial⟩

theorem a23241 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23241 ⟨trivial, a23240, trivial⟩

theorem a23242 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0581.g23242 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23243 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0581.g23243 ⟨a23242, a23241, a23239, trivial, trivial, a23234, trivial⟩

theorem a23244 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0581.g23244 ⟨a23243, a23233, a23229, trivial⟩

theorem a23245 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0581.g23245 ⟨a23244, trivial⟩

theorem a23246 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0581.g23246 ⟨trivial, trivial, trivial, trivial⟩

theorem a23247 : GoodAt (mkPar 11 4) tab11 [4, 1, 1, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0581.g23247 ⟨trivial, trivial, trivial⟩

theorem a23248 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 1, 1, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0581.g23248 ⟨trivial, trivial, trivial, trivial⟩

theorem a23249 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 1, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23249 ⟨trivial, a23248, trivial⟩

theorem a23250 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 1, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0581.g23250 ⟨trivial, a23249, trivial, trivial⟩

theorem a23251 : GoodAt (mkPar 11 4) tab11 [5, 1, 1, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23251 ⟨trivial, a23250, trivial⟩

theorem a23252 : GoodAt (mkPar 11 4) tab11 [6, 1, 1, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0581.g23252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23253 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0581.g23253 ⟨a23252, a23251, a23247, trivial, trivial, trivial, a23246, trivial⟩

theorem a23254 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0581.g23254 ⟨a23253, trivial, trivial⟩

theorem a23255 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0581.g23255 ⟨a23254, a23245, trivial⟩

theorem a23256 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0581.g23256 ⟨trivial, trivial, trivial⟩

theorem a23257 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0581.g23257 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23258 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0581.g23258 ⟨a23257, a23256, trivial⟩

theorem a23259 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0581.g23259 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23260 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0581.g23260 ⟨a23259, a23258, trivial⟩

theorem a23261 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0581.g23261 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23262 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0581.g23262 ⟨a23261, trivial, trivial⟩

theorem a23263 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23263 ⟨trivial, a23262, trivial⟩

theorem a23264 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23264 ⟨trivial, a23263, trivial⟩

theorem a23265 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23265 ⟨trivial, a23264, trivial⟩

theorem a23266 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0581.g23266 ⟨trivial, trivial, trivial⟩

theorem a23267 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0581.g23267 ⟨trivial, trivial, trivial, trivial⟩

theorem a23268 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23268 ⟨trivial, a23267, trivial⟩

theorem a23269 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0581.g23269 ⟨trivial, a23268, trivial, trivial, trivial, trivial⟩

theorem a23270 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0581.g23270 ⟨a23269, a23266, trivial⟩

theorem a23271 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0581.g23271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23272 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0581.g23272 ⟨a23271, a23270, trivial⟩

theorem a23273 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23273 ⟨trivial, a23272, trivial⟩

theorem a23274 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0581.g23274 ⟨trivial, trivial, trivial, trivial⟩

theorem a23275 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0581.g23275 ⟨trivial, trivial, trivial, trivial⟩

theorem a23276 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23276 ⟨trivial, a23275, trivial⟩

theorem a23277 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23277 ⟨trivial, a23276, trivial⟩

theorem a23278 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0581.g23278 ⟨trivial, trivial, trivial, trivial⟩

theorem a23279 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23279 ⟨trivial, a23278, trivial⟩

theorem a23280 : GoodAt (mkPar 11 4) tab11 [8, 4, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0582.g23280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23281 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 9 62 Block0582.g23281 ⟨a23280, a23279, a23277, trivial, trivial, trivial, trivial, trivial, a23274, trivial⟩

theorem a23282 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0582.g23282 ⟨a23281, a23273, a23265, trivial, a23260, trivial⟩

theorem a23283 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0582.g23283 ⟨a23282, a23255, trivial⟩

theorem a23284 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0582.g23284 ⟨trivial, trivial, trivial⟩

theorem a23285 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0582.g23285 ⟨trivial, a23284, trivial⟩

theorem a23286 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0582.g23286 ⟨a23285, a23283, trivial⟩

theorem a23287 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0582.g23287 ⟨trivial, trivial, trivial, trivial⟩

theorem a23288 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0582.g23288 ⟨a23287, trivial⟩

theorem a23289 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0582.g23289 ⟨trivial, trivial, trivial, trivial⟩

theorem a23290 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0582.g23290 ⟨a23289, a23288, trivial⟩

theorem a23291 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0582.g23291 ⟨trivial, trivial, trivial, trivial⟩

theorem a23292 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0582.g23292 ⟨trivial, a23291, trivial⟩

theorem a23293 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0582.g23293 ⟨trivial, a23292, trivial, trivial, trivial, trivial, trivial⟩

theorem a23294 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0582.g23294 ⟨a23293, a23290, trivial⟩

theorem a23295 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0582.g23295 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23296 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0582.g23296 ⟨trivial, trivial, trivial, trivial⟩

theorem a23297 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0582.g23297 ⟨trivial, trivial, trivial, a23296, trivial, trivial⟩

theorem a23298 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0582.g23298 ⟨trivial, trivial, trivial, trivial⟩

theorem a23299 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0582.g23299 ⟨trivial, trivial, a23298, trivial⟩

theorem a23300 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0582.g23300 ⟨trivial, trivial, trivial, trivial⟩

theorem a23301 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0582.g23301 ⟨a23300, trivial⟩

theorem a23302 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0582.g23302 ⟨trivial, trivial, trivial, trivial⟩

theorem a23303 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0582.g23303 ⟨a23302, a23301, trivial⟩

theorem a23304 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0582.g23304 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23305 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0582.g23305 ⟨a23304, trivial, trivial⟩

theorem a23306 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0582.g23306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23307 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0582.g23307 ⟨a23306, trivial, trivial, trivial, trivial⟩

theorem a23308 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0582.g23308 ⟨a23307, a23305, trivial⟩

theorem a23309 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0582.g23309 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23310 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0582.g23310 ⟨a23309, a23308, trivial⟩

theorem a23311 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0582.g23311 ⟨trivial, a23310, trivial⟩

theorem a23312 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0582.g23312 ⟨trivial, trivial, trivial, trivial⟩

theorem a23313 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0582.g23313 ⟨trivial, a23312, trivial⟩

theorem a23314 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0582.g23314 ⟨trivial, a23313, trivial, trivial, trivial, trivial, trivial⟩

theorem a23315 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0582.g23315 ⟨a23314, a23311, a23303, trivial⟩

theorem a23316 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0582.g23316 ⟨trivial, a23315, trivial⟩

theorem a23317 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0582.g23317 ⟨trivial, trivial, trivial, trivial⟩

theorem a23318 : GoodAt (mkPar 11 4) tab11 [4, 6, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0582.g23318 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23319 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0582.g23319 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23320 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 8, 6, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0583.g23320 ⟨trivial, trivial, trivial⟩

theorem a23321 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 8, 6, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0583.g23321 ⟨trivial, a23320, trivial⟩

theorem a23322 : GoodAt (mkPar 11 4) tab11 [2, 0, 8, 6, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0583.g23322 ⟨trivial, a23321, trivial⟩

theorem a23323 : GoodAt (mkPar 11 4) tab11 [0, 8, 6, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0583.g23323 ⟨trivial, a23322, trivial, trivial, trivial⟩

theorem a23324 : GoodAt (mkPar 11 4) tab11 [8, 6, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0583.g23324 ⟨trivial, a23323, trivial⟩

theorem a23325 : GoodAt (mkPar 11 4) tab11 [9, 6, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0583.g23325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23326 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 10 206 Block0583.g23326 ⟨a23325, a23324, trivial, trivial, a23319, a23318, trivial, trivial, trivial, a23317, trivial⟩

theorem a23327 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0583.g23327 ⟨a23326, a23316, a23299, a23297, a23295, trivial, a23294, trivial⟩

theorem a23328 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0583.g23328 ⟨a23327, a23286, a23228, trivial⟩

theorem a23329 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 3, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0583.g23329 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23330 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0583.g23330 ⟨a23329, trivial, trivial⟩

theorem a23331 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0583.g23331 ⟨trivial, a23330, trivial⟩

theorem a23332 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0583.g23332 ⟨trivial, trivial, a23331, trivial⟩

theorem a23333 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0583.g23333 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23334 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0583.g23334 ⟨a23333, trivial, trivial⟩

theorem a23335 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0583.g23335 ⟨trivial, a23334, trivial⟩

theorem a23336 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0583.g23336 ⟨trivial, a23335, trivial⟩

theorem a23337 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0583.g23337 ⟨trivial, a23336, a23332, trivial⟩

theorem a23338 : GoodAt (mkPar 11 4) tab11 [2, 3, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0583.g23338 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23339 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0583.g23339 ⟨a23338, trivial, a23337, trivial⟩

theorem a23340 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0583.g23340 ⟨trivial, trivial, trivial, trivial⟩

theorem a23341 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0583.g23341 ⟨a23340, trivial⟩

theorem a23342 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0583.g23342 ⟨trivial, trivial, trivial, trivial⟩

theorem a23343 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0583.g23343 ⟨a23342, a23341, trivial⟩

theorem a23344 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0583.g23344 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23345 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0583.g23345 ⟨a23344, trivial, trivial⟩

theorem a23346 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0583.g23346 ⟨trivial, a23345, trivial⟩

theorem a23347 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0583.g23347 ⟨trivial, a23346, trivial⟩

theorem a23348 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0583.g23348 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23349 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0583.g23349 ⟨a23348, a23347, a23343, trivial⟩

theorem a23350 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0583.g23350 ⟨trivial, trivial, a23349, trivial⟩

theorem a23351 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0583.g23351 ⟨trivial, trivial, trivial, trivial⟩

theorem a23352 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0583.g23352 ⟨a23351, trivial⟩

theorem a23353 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0583.g23353 ⟨a23352, trivial⟩

theorem a23354 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0583.g23354 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23355 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0583.g23355 ⟨a23354, trivial, trivial⟩

theorem a23356 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0583.g23356 ⟨a23355, trivial⟩

theorem a23357 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0583.g23357 ⟨trivial, a23356, trivial⟩

theorem a23358 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0583.g23358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23359 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0583.g23359 ⟨a23358, a23357, a23353, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
