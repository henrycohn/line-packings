module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1280
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1281
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1282
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1283
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0319

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a51200 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1280.g51200 ⟨trivial, a51199, trivial, trivial, trivial⟩

theorem a51201 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1280.g51201 ⟨trivial, a51200, trivial⟩

theorem a51202 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1280.g51202 ⟨trivial, a51201, a51197, trivial⟩

theorem a51203 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1280.g51203 ⟨trivial, a51202, trivial⟩

theorem a51204 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1280.g51204 ⟨trivial, a51203, trivial⟩

theorem a51205 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1280.g51205 ⟨trivial, trivial, trivial, trivial⟩

theorem a51206 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1280.g51206 ⟨trivial, trivial, trivial, trivial⟩

theorem a51207 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1280.g51207 ⟨trivial, a51206, trivial⟩

theorem a51208 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1280.g51208 ⟨trivial, a51207, trivial, a51205, trivial⟩

theorem a51209 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1280.g51209 ⟨trivial, a51208, trivial⟩

theorem a51210 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 8, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1280.g51210 ⟨trivial, trivial, trivial, trivial⟩

theorem a51211 : GoodAt (mkPar 12 5) tab12 [0, 6, 8, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1280.g51211 ⟨a51210, trivial⟩

theorem a51212 : GoodAt (mkPar 12 5) tab12 [6, 8, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1280.g51212 ⟨a51211, trivial⟩

theorem a51213 : GoodAt (mkPar 12 5) tab12 [8, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1280.g51213 ⟨trivial, a51212, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51214 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 46 Block1280.g51214 ⟨a51213, a51209, a51204, trivial, a51193, trivial, trivial, trivial, a51188, trivial⟩

theorem a51215 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1280.g51215 ⟨a51214, a51187, a51179, trivial, trivial, trivial, a51166, trivial⟩

theorem a51216 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1280.g51216 ⟨a51215, a51156, trivial, trivial, a51132, trivial⟩

theorem a51217 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1280.g51217 ⟨a51216, a51102, trivial⟩

theorem a51218 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1280.g51218 ⟨trivial, trivial, trivial, trivial⟩

theorem a51219 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1280.g51219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51220 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1280.g51220 ⟨a51219, trivial, a51218, trivial⟩

theorem a51221 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1280.g51221 ⟨a51220, trivial⟩

theorem a51222 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1280.g51222 ⟨trivial, a51221, trivial⟩

theorem a51223 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1280.g51223 ⟨trivial, a51222, trivial, trivial⟩

theorem a51224 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1280.g51224 ⟨a51223, trivial⟩

theorem a51225 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1280.g51225 ⟨trivial, a51224, trivial⟩

theorem a51226 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1280.g51226 ⟨trivial, a51225, trivial⟩

theorem a51227 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1280.g51227 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51228 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1280.g51228 ⟨a51227, trivial, trivial, trivial, trivial, trivial⟩

theorem a51229 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1280.g51229 ⟨a51228, a51226, trivial⟩

theorem a51230 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1280.g51230 ⟨trivial, a51229, trivial⟩

theorem a51231 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1280.g51231 ⟨a51230, a51217, trivial⟩

theorem a51232 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1280.g51232 ⟨trivial, trivial, trivial, trivial⟩

theorem a51233 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1280.g51233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51234 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1280.g51234 ⟨a51233, trivial, a51232, trivial⟩

theorem a51235 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1280.g51235 ⟨a51234, trivial⟩

theorem a51236 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1280.g51236 ⟨trivial, trivial, trivial, trivial⟩

theorem a51237 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1280.g51237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51238 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1280.g51238 ⟨a51237, trivial, a51236, trivial⟩

theorem a51239 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1280.g51239 ⟨a51238, trivial⟩

theorem a51240 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1281.g51240 ⟨trivial, a51239, a51235, trivial⟩

theorem a51241 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1281.g51241 ⟨trivial, trivial, trivial⟩

theorem a51242 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1281.g51242 ⟨trivial, a51241, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51243 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1281.g51243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51244 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1281.g51244 ⟨trivial, a51243, trivial⟩

theorem a51245 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1281.g51245 ⟨trivial, a51244, trivial, trivial, a51242, trivial⟩

theorem a51246 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1281.g51246 ⟨trivial, trivial, trivial, a51245, trivial⟩

theorem a51247 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1281.g51247 ⟨a51246, trivial⟩

theorem a51248 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1281.g51248 ⟨trivial, a51247, trivial, trivial, trivial, trivial⟩

theorem a51249 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1281.g51249 ⟨a51248, a51240, trivial, trivial⟩

theorem a51250 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1281.g51250 ⟨a51249, trivial⟩

theorem a51251 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1281.g51251 ⟨trivial, trivial, trivial, trivial⟩

theorem a51252 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1281.g51252 ⟨trivial, a51251, trivial, trivial, trivial, trivial⟩

theorem a51253 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1281.g51253 ⟨a51252, trivial, trivial⟩

theorem a51254 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1281.g51254 ⟨a51253, a51250, trivial⟩

theorem a51255 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1281.g51255 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51256 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1281.g51256 ⟨a51255, trivial, trivial, trivial, trivial⟩

theorem a51257 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1281.g51257 ⟨a51256, a51254, trivial⟩

theorem a51258 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1281.g51258 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51259 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1281.g51259 ⟨a51258, trivial, trivial⟩

theorem a51260 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1281.g51260 ⟨trivial, a51259, trivial⟩

theorem a51261 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1281.g51261 ⟨trivial, trivial, a51260, trivial⟩

theorem a51262 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1281.g51262 ⟨trivial, trivial, trivial⟩

theorem a51263 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1281.g51263 ⟨trivial, a51262, trivial⟩

theorem a51264 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1281.g51264 ⟨trivial, a51263, trivial, trivial, trivial⟩

theorem a51265 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1281.g51265 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51266 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1281.g51266 ⟨trivial, a51265, trivial⟩

theorem a51267 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1281.g51267 ⟨trivial, a51266, trivial, trivial, trivial, trivial⟩

theorem a51268 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1281.g51268 ⟨a51267, trivial, trivial⟩

theorem a51269 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1281.g51269 ⟨trivial, a51268, trivial⟩

theorem a51270 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1281.g51270 ⟨trivial, trivial, trivial⟩

theorem a51271 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1281.g51271 ⟨trivial, a51270, trivial⟩

theorem a51272 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1281.g51272 ⟨trivial, a51271, trivial, trivial, trivial, trivial⟩

theorem a51273 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1281.g51273 ⟨a51272, a51269, trivial⟩

theorem a51274 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1281.g51274 ⟨trivial, a51273, trivial⟩

theorem a51275 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1281.g51275 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51276 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1281.g51276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51277 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 239 Block1281.g51277 ⟨a51276, trivial, trivial, trivial, a51275, trivial, trivial, trivial, trivial, trivial⟩

theorem a51278 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1281.g51278 ⟨a51277, a51274, a51264, trivial, trivial, a51261, trivial⟩

theorem a51279 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1281.g51279 ⟨a51278, a51257, trivial⟩

theorem a51280 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1282.g51280 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51281 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1282.g51281 ⟨a51280, trivial, trivial⟩

theorem a51282 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1282.g51282 ⟨a51281, trivial⟩

theorem a51283 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1282.g51283 ⟨trivial, a51282, trivial⟩

theorem a51284 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1282.g51284 ⟨trivial, a51283, trivial⟩

theorem a51285 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1282.g51285 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51286 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1282.g51286 ⟨a51285, a51284, trivial⟩

theorem a51287 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1282.g51287 ⟨trivial, trivial, a51286, trivial⟩

theorem a51288 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1282.g51288 ⟨trivial, trivial, trivial, trivial⟩

theorem a51289 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1282.g51289 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51290 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1282.g51290 ⟨a51289, trivial, a51288, trivial⟩

theorem a51291 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1282.g51291 ⟨a51290, trivial⟩

theorem a51292 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1282.g51292 ⟨trivial, trivial, trivial, trivial⟩

theorem a51293 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1282.g51293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51294 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1282.g51294 ⟨a51293, trivial, a51292, trivial⟩

theorem a51295 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1282.g51295 ⟨a51294, trivial⟩

theorem a51296 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1282.g51296 ⟨trivial, a51295, a51291, trivial⟩

theorem a51297 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1282.g51297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51298 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1282.g51298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51299 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1282.g51299 ⟨trivial, a51298, trivial⟩

theorem a51300 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1282.g51300 ⟨trivial, a51299, trivial, a51297, trivial⟩

theorem a51301 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1282.g51301 ⟨trivial, trivial, a51300, trivial⟩

theorem a51302 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1282.g51302 ⟨a51301, trivial⟩

theorem a51303 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1282.g51303 ⟨trivial, a51302, trivial, trivial, trivial, trivial⟩

theorem a51304 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1282.g51304 ⟨a51303, a51296, trivial, trivial⟩

theorem a51305 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1282.g51305 ⟨a51304, trivial⟩

theorem a51306 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1282.g51306 ⟨trivial, trivial, trivial, trivial⟩

theorem a51307 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1282.g51307 ⟨trivial, trivial, trivial, trivial⟩

theorem a51308 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1282.g51308 ⟨trivial, a51307, trivial⟩

theorem a51309 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1282.g51309 ⟨trivial, a51308, trivial, trivial⟩

theorem a51310 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1282.g51310 ⟨trivial, a51309, trivial⟩

theorem a51311 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block1282.g51311 ⟨trivial, a51310, a51306, trivial, trivial, trivial, trivial⟩

theorem a51312 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1282.g51312 ⟨a51311, trivial, trivial⟩

theorem a51313 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1282.g51313 ⟨a51312, a51305, trivial⟩

theorem a51314 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1282.g51314 ⟨trivial, trivial, trivial⟩

theorem a51315 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1282.g51315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51316 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1282.g51316 ⟨a51315, trivial, trivial, trivial, a51314, trivial⟩

theorem a51317 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1282.g51317 ⟨a51316, a51313, trivial⟩

theorem a51318 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1282.g51318 ⟨trivial, trivial, trivial, trivial⟩

theorem a51319 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1282.g51319 ⟨trivial, trivial, trivial, trivial⟩

theorem a51320 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1283.g51320 ⟨trivial, a51319, trivial⟩

theorem a51321 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1283.g51321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51322 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1283.g51322 ⟨a51321, a51320, trivial, a51318, trivial⟩

theorem a51323 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1283.g51323 ⟨a51322, trivial⟩

theorem a51324 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1283.g51324 ⟨trivial, a51323, trivial⟩

theorem a51325 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1283.g51325 ⟨trivial, a51324, trivial⟩

theorem a51326 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1283.g51326 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51327 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1283.g51327 ⟨a51326, trivial⟩

theorem a51328 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1283.g51328 ⟨trivial, a51327, trivial⟩

theorem a51329 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1283.g51329 ⟨trivial, trivial, trivial, trivial⟩

theorem a51330 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1283.g51330 ⟨trivial, a51329, trivial⟩

theorem a51331 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1283.g51331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51332 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 15 Block1283.g51332 ⟨a51331, a51330, a51328, trivial, trivial, trivial, trivial, trivial⟩

theorem a51333 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1283.g51333 ⟨a51332, a51325, trivial, trivial, trivial⟩

theorem a51334 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1283.g51334 ⟨a51333, trivial, trivial⟩

theorem a51335 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1283.g51335 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51336 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1283.g51336 ⟨trivial, a51335, trivial⟩

theorem a51337 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1283.g51337 ⟨trivial, a51336, trivial, trivial, trivial⟩

theorem a51338 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1283.g51338 ⟨a51337, trivial⟩

theorem a51339 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1283.g51339 ⟨trivial, a51338, trivial⟩

theorem a51340 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1283.g51340 ⟨trivial, a51339, trivial⟩

theorem a51341 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1283.g51341 ⟨trivial, trivial, a51340, trivial, trivial, trivial, trivial, trivial⟩

theorem a51342 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1283.g51342 ⟨a51341, trivial, trivial, trivial, trivial⟩

theorem a51343 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1283.g51343 ⟨a51342, a51334, trivial⟩

theorem a51344 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1283.g51344 ⟨trivial, trivial, trivial, trivial⟩

theorem a51345 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1283.g51345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51346 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1283.g51346 ⟨a51345, trivial, trivial, trivial, a51344, trivial⟩

theorem a51347 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1283.g51347 ⟨a51346, a51343, trivial⟩

theorem a51348 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1283.g51348 ⟨trivial, a51347, trivial⟩

theorem a51349 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1283.g51349 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51350 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1283.g51350 ⟨a51349, trivial, trivial⟩

theorem a51351 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1283.g51351 ⟨trivial, a51350, trivial⟩

theorem a51352 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1283.g51352 ⟨trivial, trivial, a51351, trivial⟩

theorem a51353 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1283.g51353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51354 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1283.g51354 ⟨a51353, trivial, trivial⟩

theorem a51355 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1283.g51355 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51356 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1283.g51356 ⟨a51355, a51354, trivial⟩

theorem a51357 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1283.g51357 ⟨trivial, trivial, trivial⟩

theorem a51358 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1283.g51358 ⟨trivial, a51357, trivial⟩

theorem a51359 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1283.g51359 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
