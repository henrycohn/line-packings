module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0580
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0581
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0582
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0583
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0142
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0143
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0144

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a23200 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0580.g23200 ⟨a23199, a23186, a23178, trivial⟩

theorem a23201 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0580.g23201 ⟨trivial, trivial, trivial, trivial⟩

theorem a23202 : GoodAt (mkPar 10 4) tab10 [1, 5, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23202 ⟨trivial, a23201, trivial⟩

theorem a23203 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0580.g23203 ⟨a23202, a23200, trivial⟩

theorem a23204 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0580.g23204 ⟨trivial, trivial, trivial⟩

theorem a23205 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0580.g23205 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23206 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0580.g23206 ⟨trivial, trivial, a23205, trivial⟩

theorem a23207 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23207 ⟨trivial, a23206, trivial⟩

theorem a23208 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0580.g23208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23209 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0580.g23209 ⟨a23208, a23207, a23204, trivial⟩

theorem a23210 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0580.g23210 ⟨trivial, trivial, trivial, trivial⟩

theorem a23211 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0580.g23211 ⟨trivial, trivial, trivial, trivial⟩

theorem a23212 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23212 ⟨trivial, a23211, trivial⟩

theorem a23213 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0580.g23213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23214 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0580.g23214 ⟨a23213, a23212, a23210, trivial⟩

theorem a23215 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23215 ⟨trivial, a23214, trivial⟩

theorem a23216 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0580.g23216 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23217 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0580.g23217 ⟨a23216, a23215, trivial, a23209, trivial⟩

theorem a23218 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0580.g23218 ⟨trivial, trivial, trivial, trivial⟩

theorem a23219 : GoodAt (mkPar 10 4) tab10 [1, 4, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0580.g23219 ⟨trivial, trivial, a23218, trivial⟩

theorem a23220 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0580.g23220 ⟨trivial, trivial, trivial, trivial⟩

theorem a23221 : GoodAt (mkPar 10 4) tab10 [2, 4, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23221 ⟨trivial, a23220, trivial⟩

theorem a23222 : GoodAt (mkPar 10 4) tab10 [4, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block0580.g23222 ⟨trivial, a23221, a23219, trivial, trivial⟩

theorem a23223 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0580.g23223 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23224 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0580.g23224 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23225 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23225 ⟨trivial, a23224, trivial⟩

theorem a23226 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0580.g23226 ⟨trivial, a23225, trivial, a23223, trivial⟩

theorem a23227 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0580.g23227 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23228 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23228 ⟨trivial, a23227, trivial⟩

theorem a23229 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0580.g23229 ⟨trivial, a23228, trivial, trivial, trivial⟩

theorem a23230 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0580.g23230 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23231 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23231 ⟨trivial, a23230, trivial⟩

theorem a23232 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0580.g23232 ⟨trivial, a23231, trivial, trivial, trivial⟩

theorem a23233 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23233 ⟨trivial, a23232, trivial⟩

theorem a23234 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0580.g23234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23235 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0580.g23235 ⟨a23234, a23233, trivial, a23229, trivial⟩

theorem a23236 : GoodAt (mkPar 10 4) tab10 [1, 5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23236 ⟨trivial, a23235, trivial⟩

theorem a23237 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0580.g23237 ⟨trivial, a23236, a23226, trivial⟩

theorem a23238 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 6, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0580.g23238 ⟨trivial, trivial, trivial, trivial⟩

theorem a23239 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0580.g23239 ⟨trivial, a23238, trivial⟩

theorem a23240 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0581.g23240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23241 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0581.g23241 ⟨a23240, a23239, trivial, trivial⟩

theorem a23242 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0581.g23242 ⟨trivial, trivial, trivial, trivial⟩

theorem a23243 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 6, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0581.g23243 ⟨trivial, trivial, trivial, trivial⟩

theorem a23244 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 6, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23244 ⟨trivial, a23243, trivial⟩

theorem a23245 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 6, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0581.g23245 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23246 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0581.g23246 ⟨a23245, a23244, a23242, trivial⟩

theorem a23247 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23247 ⟨trivial, a23246, trivial⟩

theorem a23248 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0581.g23248 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23249 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0581.g23249 ⟨a23248, a23247, trivial, a23241, trivial⟩

theorem a23250 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23250 ⟨trivial, a23249, trivial⟩

theorem a23251 : GoodAt (mkPar 10 4) tab10 [0, 7, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0581.g23251 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23252 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 7, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0581.g23252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23253 : GoodAt (mkPar 10 4) tab10 [1, 5, 7, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0581.g23253 ⟨a23252, trivial⟩

theorem a23254 : GoodAt (mkPar 10 4) tab10 [5, 7, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0581.g23254 ⟨a23253, trivial, trivial⟩

theorem a23255 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0581.g23255 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23256 : GoodAt (mkPar 10 4) tab10 [6, 7, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0581.g23256 ⟨a23255, trivial⟩

theorem a23257 : GoodAt (mkPar 10 4) tab10 [7, 6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0581.g23257 ⟨a23256, a23254, trivial, trivial, trivial, trivial, a23251, trivial⟩

theorem a23258 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block0581.g23258 ⟨a23257, a23250, a23237, a23222, trivial, trivial, trivial, a23217, trivial⟩

theorem a23259 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0581.g23259 ⟨a23258, a23203, a23165, a23113, trivial, trivial, a23105, trivial⟩

theorem a23260 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0581.g23260 ⟨a23259, a23064, a22936, a22864, trivial⟩

theorem a23261 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0581.g23261 ⟨trivial, trivial, trivial, trivial⟩

theorem a23262 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0581.g23262 ⟨a23261, trivial⟩

theorem a23263 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0581.g23263 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23264 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0581.g23264 ⟨a23263, a23262, trivial⟩

theorem a23265 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0581.g23265 ⟨trivial, trivial, trivial⟩

theorem a23266 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23266 ⟨trivial, a23265, trivial⟩

theorem a23267 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0581.g23267 ⟨trivial, a23266, trivial⟩

theorem a23268 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0581.g23268 ⟨trivial, a23267, trivial, trivial⟩

theorem a23269 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0581.g23269 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23270 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0581.g23270 ⟨a23269, trivial, trivial⟩

theorem a23271 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0581.g23271 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23272 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0581.g23272 ⟨a23271, a23270, trivial⟩

theorem a23273 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0581.g23273 ⟨a23272, trivial⟩

theorem a23274 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0581.g23274 ⟨trivial, trivial, trivial, trivial⟩

theorem a23275 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0581.g23275 ⟨trivial, trivial, trivial⟩

theorem a23276 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0581.g23276 ⟨trivial, a23275, trivial, trivial⟩

theorem a23277 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0581.g23277 ⟨trivial, trivial, trivial, trivial⟩

theorem a23278 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0581.g23278 ⟨a23277, trivial⟩

theorem a23279 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block0581.g23279 ⟨trivial, a23278, a23276, trivial, trivial, trivial, a23274, trivial⟩

theorem a23280 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0582.g23280 ⟨a23279, a23273, a23268, a23264, trivial⟩

theorem a23281 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0582.g23281 ⟨trivial, a23280, trivial⟩

theorem a23282 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0582.g23282 ⟨a23281, a23260, trivial⟩

theorem a23283 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0582.g23283 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23284 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0582.g23284 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23285 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0582.g23285 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23286 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0582.g23286 ⟨a23285, a23284, a23283, trivial⟩

theorem a23287 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0582.g23287 ⟨a23286, trivial⟩

theorem a23288 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0582.g23288 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23289 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0582.g23289 ⟨trivial, a23288, trivial⟩

theorem a23290 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0582.g23290 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23291 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block0582.g23291 ⟨trivial, trivial, trivial, a23290, trivial, trivial⟩

theorem a23292 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0582.g23292 ⟨trivial, trivial, trivial⟩

theorem a23293 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0582.g23293 ⟨trivial, a23292, trivial, trivial, trivial⟩

theorem a23294 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0582.g23294 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23295 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0582.g23295 ⟨trivial, a23294, trivial⟩

theorem a23296 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0582.g23296 ⟨trivial, a23295, trivial⟩

theorem a23297 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0582.g23297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23298 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0582.g23298 ⟨a23297, a23296, a23293, a23291, trivial, a23289, trivial⟩

theorem a23299 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0582.g23299 ⟨a23298, a23287, trivial⟩

theorem a23300 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0582.g23300 ⟨trivial, trivial, trivial⟩

theorem a23301 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0582.g23301 ⟨trivial, trivial, trivial⟩

theorem a23302 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 1, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0582.g23302 ⟨trivial, trivial, trivial⟩

theorem a23303 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 1, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0582.g23303 ⟨trivial, a23302, trivial⟩

theorem a23304 : GoodAt (mkPar 10 4) tab10 [2, 1, 1, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0582.g23304 ⟨trivial, a23303, trivial⟩

theorem a23305 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0582.g23305 ⟨trivial, a23304, trivial, a23301, trivial⟩

theorem a23306 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0582.g23306 ⟨trivial, trivial, trivial⟩

theorem a23307 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0582.g23307 ⟨trivial, a23306, trivial⟩

theorem a23308 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0582.g23308 ⟨trivial, a23307, trivial⟩

theorem a23309 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 20 Block0582.g23309 ⟨trivial, a23308, trivial, a23305, a23300, trivial⟩

theorem a23310 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0582.g23310 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23311 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0582.g23311 ⟨a23310, trivial, trivial⟩

theorem a23312 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0582.g23312 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23313 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0582.g23313 ⟨a23312, a23311, trivial⟩

theorem a23314 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0582.g23314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23315 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0582.g23315 ⟨a23314, trivial, trivial, trivial⟩

theorem a23316 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0582.g23316 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23317 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0582.g23317 ⟨a23316, a23315, trivial⟩

theorem a23318 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0582.g23318 ⟨trivial, trivial, trivial, trivial⟩

theorem a23319 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0582.g23319 ⟨trivial, trivial, trivial, trivial⟩

theorem a23320 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 54 Block0583.g23320 ⟨trivial, trivial, a23319, trivial, trivial, a23318, trivial⟩

theorem a23321 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0583.g23321 ⟨a23320, a23317, trivial⟩

theorem a23322 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0583.g23322 ⟨trivial, a23321, trivial⟩

theorem a23323 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0583.g23323 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23324 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0583.g23324 ⟨a23323, a23322, trivial, a23313, trivial⟩

theorem a23325 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0583.g23325 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23326 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0583.g23326 ⟨trivial, trivial, a23325, trivial⟩

theorem a23327 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0583.g23327 ⟨trivial, trivial, trivial, trivial⟩

theorem a23328 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0583.g23328 ⟨trivial, a23327, trivial⟩

theorem a23329 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0583.g23329 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23330 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0583.g23330 ⟨trivial, trivial, trivial, trivial⟩

theorem a23331 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0583.g23331 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23332 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0583.g23332 ⟨a23331, a23330, a23329, trivial, trivial⟩

theorem a23333 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0583.g23333 ⟨a23332, a23328, a23326, trivial⟩

theorem a23334 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0583.g23334 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23335 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0583.g23335 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23336 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0583.g23336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23337 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0583.g23337 ⟨a23336, a23335, trivial, trivial, a23334, trivial⟩

theorem a23338 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0583.g23338 ⟨a23337, a23333, trivial⟩

theorem a23339 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0583.g23339 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23340 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0583.g23340 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23341 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0583.g23341 ⟨a23340, trivial, a23339, trivial⟩

theorem a23342 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0583.g23342 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23343 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block0583.g23343 ⟨trivial, trivial, trivial, a23342, trivial, trivial⟩

theorem a23344 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 1, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0583.g23344 ⟨trivial, trivial, trivial⟩

theorem a23345 : GoodAt (mkPar 10 4) tab10 [2, 4, 1, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0583.g23345 ⟨trivial, a23344, trivial⟩

theorem a23346 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0583.g23346 ⟨trivial, a23345, trivial, trivial, trivial⟩

theorem a23347 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0583.g23347 ⟨trivial, trivial, trivial⟩

theorem a23348 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0583.g23348 ⟨trivial, a23347, trivial⟩

theorem a23349 : GoodAt (mkPar 10 4) tab10 [0, 6, 1, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0583.g23349 ⟨trivial, trivial, trivial, trivial⟩

theorem a23350 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block0583.g23350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a23349, trivial⟩

theorem a23351 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0583.g23351 ⟨a23350, a23348, a23346, a23343, trivial, trivial, a23341, trivial⟩

theorem a23352 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0583.g23352 ⟨a23351, a23338, trivial⟩

theorem a23353 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0583.g23353 ⟨trivial, trivial, trivial⟩

theorem a23354 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0583.g23354 ⟨trivial, a23353, trivial⟩

theorem a23355 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0583.g23355 ⟨a23354, a23352, trivial⟩

theorem a23356 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0583.g23356 ⟨trivial, trivial, trivial, trivial⟩

theorem a23357 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0583.g23357 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23358 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0583.g23358 ⟨a23357, a23356, trivial⟩

theorem a23359 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 0, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0583.g23359 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
