module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1080
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1081
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1082
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1083
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0269

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a43200 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1080.g43200 ⟨a43199, trivial, trivial⟩

theorem a43201 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1080.g43201 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43202 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1080.g43202 ⟨a43201, trivial, a43200, trivial⟩

theorem a43203 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1080.g43203 ⟨trivial, trivial, a43202, trivial⟩

theorem a43204 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1080.g43204 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43205 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1080.g43205 ⟨a43204, trivial, trivial, trivial⟩

theorem a43206 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1080.g43206 ⟨trivial, trivial, trivial⟩

theorem a43207 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1080.g43207 ⟨trivial, a43206, trivial⟩

theorem a43208 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1080.g43208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43209 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1080.g43209 ⟨a43208, a43207, trivial, trivial, trivial⟩

theorem a43210 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1080.g43210 ⟨a43209, a43205, trivial⟩

theorem a43211 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1080.g43211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43212 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1080.g43212 ⟨a43211, trivial, trivial, trivial, trivial⟩

theorem a43213 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1080.g43213 ⟨a43212, a43210, trivial⟩

theorem a43214 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1080.g43214 ⟨trivial, trivial, trivial, trivial⟩

theorem a43215 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1080.g43215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43216 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1080.g43216 ⟨a43215, trivial, trivial, trivial, a43214, trivial⟩

theorem a43217 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1080.g43217 ⟨a43216, a43213, trivial⟩

theorem a43218 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1080.g43218 ⟨trivial, a43217, trivial⟩

theorem a43219 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1080.g43219 ⟨trivial, trivial, trivial⟩

theorem a43220 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1080.g43220 ⟨trivial, a43219, trivial⟩

theorem a43221 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1080.g43221 ⟨trivial, trivial, trivial⟩

theorem a43222 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1080.g43222 ⟨trivial, a43221, trivial⟩

theorem a43223 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1080.g43223 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43224 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1080.g43224 ⟨a43223, trivial, a43222, trivial⟩

theorem a43225 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1080.g43225 ⟨trivial, a43224, trivial⟩

theorem a43226 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1080.g43226 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43227 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1080.g43227 ⟨trivial, a43226, trivial⟩

theorem a43228 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1080.g43228 ⟨trivial, a43227, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43229 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1080.g43229 ⟨a43228, a43225, trivial, trivial, trivial, a43220, trivial⟩

theorem a43230 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1080.g43230 ⟨a43229, a43218, trivial, trivial⟩

theorem a43231 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1080.g43231 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43232 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1080.g43232 ⟨a43231, trivial, trivial⟩

theorem a43233 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1080.g43233 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43234 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1080.g43234 ⟨a43233, a43232, trivial⟩

theorem a43235 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1080.g43235 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43236 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1080.g43236 ⟨a43235, a43234, trivial⟩

theorem a43237 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1080.g43237 ⟨trivial, a43236, trivial⟩

theorem a43238 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1080.g43238 ⟨trivial, trivial, trivial, trivial⟩

theorem a43239 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1080.g43239 ⟨trivial, a43238, trivial⟩

theorem a43240 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1081.g43240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43241 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1081.g43241 ⟨a43240, a43239, trivial, trivial, trivial, trivial, trivial⟩

theorem a43242 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1081.g43242 ⟨a43241, a43237, trivial, trivial⟩

theorem a43243 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1081.g43243 ⟨trivial, a43242, trivial⟩

theorem a43244 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1081.g43244 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43245 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1081.g43245 ⟨trivial, trivial, trivial⟩

theorem a43246 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1081.g43246 ⟨trivial, a43245, trivial⟩

theorem a43247 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1081.g43247 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43248 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1081.g43248 ⟨a43247, a43246, a43244, trivial, trivial⟩

theorem a43249 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1081.g43249 ⟨trivial, trivial, trivial⟩

theorem a43250 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1081.g43250 ⟨trivial, trivial, a43249, trivial⟩

theorem a43251 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1081.g43251 ⟨trivial, a43250, trivial⟩

theorem a43252 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1081.g43252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43253 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1081.g43253 ⟨a43252, a43251, trivial, trivial, trivial⟩

theorem a43254 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1081.g43254 ⟨trivial, a43253, trivial⟩

theorem a43255 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1081.g43255 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43256 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1081.g43256 ⟨a43255, a43254, trivial, trivial, trivial, trivial, a43248, trivial⟩

theorem a43257 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1081.g43257 ⟨a43256, a43243, trivial, a43230, trivial⟩

theorem a43258 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1081.g43258 ⟨trivial, trivial, trivial, trivial⟩

theorem a43259 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1081.g43259 ⟨trivial, trivial, trivial, a43258, trivial⟩

theorem a43260 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1081.g43260 ⟨trivial, a43259, trivial⟩

theorem a43261 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1081.g43261 ⟨a43260, a43257, trivial⟩

theorem a43262 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1081.g43262 ⟨trivial, trivial, trivial⟩

theorem a43263 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1081.g43263 ⟨trivial, a43262, trivial⟩

theorem a43264 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1081.g43264 ⟨trivial, a43263, trivial⟩

theorem a43265 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1081.g43265 ⟨trivial, a43264, trivial⟩

theorem a43266 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1081.g43266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43267 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1081.g43267 ⟨a43266, a43265, trivial, trivial⟩

theorem a43268 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1081.g43268 ⟨trivial, trivial, trivial, trivial⟩

theorem a43269 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1081.g43269 ⟨trivial, a43268, trivial⟩

theorem a43270 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1081.g43270 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43271 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1081.g43271 ⟨a43270, a43269, trivial, trivial, a43267, trivial⟩

theorem a43272 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1081.g43272 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43273 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1081.g43273 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43274 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1081.g43274 ⟨trivial, trivial, a43273, trivial⟩

theorem a43275 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1081.g43275 ⟨trivial, trivial, trivial⟩

theorem a43276 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1081.g43276 ⟨trivial, a43275, trivial⟩

theorem a43277 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1081.g43277 ⟨trivial, a43276, trivial⟩

theorem a43278 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1081.g43278 ⟨trivial, a43277, trivial⟩

theorem a43279 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1081.g43279 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43280 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1082.g43280 ⟨a43279, a43278, trivial, trivial, trivial⟩

theorem a43281 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1082.g43281 ⟨trivial, trivial, trivial, trivial⟩

theorem a43282 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1082.g43282 ⟨trivial, trivial, trivial⟩

theorem a43283 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1082.g43283 ⟨trivial, a43282, trivial⟩

theorem a43284 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1082.g43284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43285 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1082.g43285 ⟨a43284, a43283, a43281, trivial, trivial⟩

theorem a43286 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1082.g43286 ⟨trivial, a43285, trivial⟩

theorem a43287 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1082.g43287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43288 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1082.g43288 ⟨a43287, a43286, trivial, trivial, a43280, trivial⟩

theorem a43289 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1082.g43289 ⟨trivial, a43288, trivial⟩

theorem a43290 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1082.g43290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43291 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1082.g43291 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43292 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 8, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1082.g43292 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43293 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 8, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1082.g43293 ⟨trivial, a43292, trivial⟩

theorem a43294 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1082.g43294 ⟨trivial, a43293, trivial, trivial, trivial, a43291, trivial⟩

theorem a43295 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1082.g43295 ⟨trivial, a43294, trivial⟩

theorem a43296 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 10 766 Block1082.g43296 ⟨trivial, a43295, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a43290, trivial⟩

theorem a43297 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 46 Block1082.g43297 ⟨a43296, a43289, a43274, trivial, a43272, trivial, trivial, trivial, a43271, trivial⟩

theorem a43298 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1082.g43298 ⟨a43297, a43261, a43203, trivial, trivial, trivial, a43198, trivial⟩

theorem a43299 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1082.g43299 ⟨a43298, a43175, a43071, a43062, trivial⟩

theorem a43300 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1082.g43300 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43301 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1082.g43301 ⟨a43300, trivial, trivial⟩

theorem a43302 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1082.g43302 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43303 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1082.g43303 ⟨a43302, trivial, trivial⟩

theorem a43304 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1082.g43304 ⟨trivial, a43303, trivial⟩

theorem a43305 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1082.g43305 ⟨a43304, trivial⟩

theorem a43306 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1082.g43306 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43307 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1082.g43307 ⟨a43306, trivial, trivial⟩

theorem a43308 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1082.g43308 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43309 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1082.g43309 ⟨a43308, trivial, trivial⟩

theorem a43310 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1082.g43310 ⟨trivial, a43309, trivial⟩

theorem a43311 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1082.g43311 ⟨trivial, a43310, a43307, trivial⟩

theorem a43312 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1082.g43312 ⟨a43311, a43305, trivial⟩

theorem a43313 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1082.g43313 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43314 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1082.g43314 ⟨a43313, trivial, trivial, trivial⟩

theorem a43315 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1082.g43315 ⟨trivial, a43314, trivial⟩

theorem a43316 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1082.g43316 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43317 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1082.g43317 ⟨trivial, a43316, trivial⟩

theorem a43318 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1082.g43318 ⟨trivial, a43317, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43319 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1082.g43319 ⟨a43318, a43315, trivial, trivial, trivial, trivial⟩

theorem a43320 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1083.g43320 ⟨a43319, trivial, trivial⟩

theorem a43321 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1083.g43321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43322 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1083.g43322 ⟨a43321, trivial, trivial, trivial, trivial⟩

theorem a43323 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1083.g43323 ⟨a43322, a43320, trivial⟩

theorem a43324 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1083.g43324 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43325 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1083.g43325 ⟨a43324, trivial, trivial⟩

theorem a43326 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1083.g43326 ⟨trivial, trivial, a43325, trivial⟩

theorem a43327 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1083.g43327 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43328 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1083.g43328 ⟨a43327, trivial, trivial, trivial⟩

theorem a43329 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1083.g43329 ⟨trivial, a43328, trivial⟩

theorem a43330 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1083.g43330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43331 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1083.g43331 ⟨a43330, a43329, trivial, trivial⟩

theorem a43332 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1083.g43332 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43333 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1083.g43333 ⟨a43332, a43331, trivial⟩

theorem a43334 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1083.g43334 ⟨trivial, a43333, trivial⟩

theorem a43335 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1083.g43335 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43336 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1083.g43336 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43337 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1083.g43337 ⟨trivial, trivial, a43336, trivial⟩

theorem a43338 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1083.g43338 ⟨trivial, a43337, trivial⟩

theorem a43339 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1083.g43339 ⟨trivial, a43338, trivial, trivial, trivial, trivial, trivial, a43335, trivial⟩

theorem a43340 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1083.g43340 ⟨a43339, a43334, trivial, trivial, a43326, trivial⟩

theorem a43341 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1083.g43341 ⟨a43340, a43323, trivial⟩

theorem a43342 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1083.g43342 ⟨trivial, a43341, trivial⟩

theorem a43343 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1083.g43343 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43344 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1083.g43344 ⟨a43343, trivial, trivial⟩

theorem a43345 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1083.g43345 ⟨trivial, a43344, trivial⟩

theorem a43346 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1083.g43346 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43347 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1083.g43347 ⟨a43346, a43345, trivial⟩

theorem a43348 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1083.g43348 ⟨trivial, trivial, trivial, trivial⟩

theorem a43349 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1083.g43349 ⟨trivial, trivial, a43348, trivial⟩

theorem a43350 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1083.g43350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43351 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1083.g43351 ⟨a43350, trivial, trivial⟩

theorem a43352 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1083.g43352 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43353 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1083.g43353 ⟨a43352, a43351, trivial⟩

theorem a43354 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1083.g43354 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43355 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1083.g43355 ⟨a43354, trivial, trivial⟩

theorem a43356 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1083.g43356 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43357 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1083.g43357 ⟨a43356, a43355, trivial⟩

theorem a43358 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1083.g43358 ⟨trivial, a43357, trivial⟩

theorem a43359 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1083.g43359 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
