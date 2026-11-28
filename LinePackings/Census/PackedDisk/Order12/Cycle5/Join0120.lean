module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0480
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0481
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0482
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0483
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0119

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a19200 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0480.g19200 ⟨trivial, a19199, trivial⟩

theorem a19201 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0480.g19201 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19202 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0480.g19202 ⟨a19201, a19200, trivial⟩

theorem a19203 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0480.g19203 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19204 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0480.g19204 ⟨a19203, trivial, trivial, trivial⟩

theorem a19205 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0480.g19205 ⟨trivial, a19204, trivial⟩

theorem a19206 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0480.g19206 ⟨trivial, a19205, trivial⟩

theorem a19207 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0480.g19207 ⟨trivial, a19206, trivial⟩

theorem a19208 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0480.g19208 ⟨trivial, trivial, trivial, trivial⟩

theorem a19209 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0480.g19209 ⟨trivial, a19208, trivial⟩

theorem a19210 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0480.g19210 ⟨trivial, a19209, trivial⟩

theorem a19211 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0480.g19211 ⟨trivial, a19210, trivial⟩

theorem a19212 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0480.g19212 ⟨trivial, a19211, trivial⟩

theorem a19213 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0480.g19213 ⟨trivial, trivial, trivial, trivial⟩

theorem a19214 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0480.g19214 ⟨trivial, trivial, trivial, trivial, trivial, a19213, trivial⟩

theorem a19215 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0480.g19215 ⟨a19214, a19212, a19207, trivial⟩

theorem a19216 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0480.g19216 ⟨trivial, a19215, trivial⟩

theorem a19217 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0480.g19217 ⟨trivial, trivial, trivial, trivial⟩

theorem a19218 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0480.g19218 ⟨trivial, trivial, trivial, trivial⟩

theorem a19219 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0480.g19219 ⟨trivial, a19218, trivial⟩

theorem a19220 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0480.g19220 ⟨trivial, a19219, trivial, trivial, trivial⟩

theorem a19221 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0480.g19221 ⟨trivial, a19220, trivial⟩

theorem a19222 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0480.g19222 ⟨trivial, a19221, trivial, trivial, trivial, trivial, trivial, trivial, a19217, trivial⟩

theorem a19223 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0480.g19223 ⟨a19222, a19216, trivial, trivial, trivial, a19202, trivial⟩

theorem a19224 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0480.g19224 ⟨a19223, a19193, trivial, trivial⟩

theorem a19225 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0480.g19225 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19226 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0480.g19226 ⟨a19225, trivial, trivial⟩

theorem a19227 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0480.g19227 ⟨trivial, trivial, a19226, trivial⟩

theorem a19228 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0480.g19228 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19229 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0480.g19229 ⟨a19228, trivial⟩

theorem a19230 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0480.g19230 ⟨a19229, trivial, trivial, trivial⟩

theorem a19231 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0480.g19231 ⟨a19230, trivial, trivial⟩

theorem a19232 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0480.g19232 ⟨trivial, a19231, trivial⟩

theorem a19233 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0480.g19233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19234 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0480.g19234 ⟨a19233, trivial, trivial, trivial⟩

theorem a19235 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0480.g19235 ⟨a19234, a19232, trivial⟩

theorem a19236 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0480.g19236 ⟨trivial, a19235, trivial⟩

theorem a19237 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0480.g19237 ⟨trivial, trivial, trivial⟩

theorem a19238 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0480.g19238 ⟨trivial, trivial, a19237, trivial⟩

theorem a19239 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0480.g19239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19240 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0481.g19240 ⟨a19239, trivial, trivial, trivial, a19238, trivial⟩

theorem a19241 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0481.g19241 ⟨a19240, a19236, trivial⟩

theorem a19242 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0481.g19242 ⟨trivial, a19241, trivial⟩

theorem a19243 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0481.g19243 ⟨trivial, trivial, trivial⟩

theorem a19244 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0481.g19244 ⟨trivial, a19243, trivial⟩

theorem a19245 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0481.g19245 ⟨trivial, a19244, trivial, trivial⟩

theorem a19246 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0481.g19246 ⟨trivial, trivial, trivial⟩

theorem a19247 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0481.g19247 ⟨trivial, a19246, trivial⟩

theorem a19248 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0481.g19248 ⟨trivial, trivial, a19247, trivial⟩

theorem a19249 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0481.g19249 ⟨trivial, a19248, trivial⟩

theorem a19250 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0481.g19250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19251 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 7 Block0481.g19251 ⟨a19250, a19249, a19245, trivial, trivial, trivial, trivial⟩

theorem a19252 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0481.g19252 ⟨a19251, a19242, trivial, trivial⟩

theorem a19253 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0481.g19253 ⟨trivial, a19252, trivial⟩

theorem a19254 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0481.g19254 ⟨trivial, trivial, trivial⟩

theorem a19255 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0481.g19255 ⟨trivial, a19254, trivial⟩

theorem a19256 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0481.g19256 ⟨trivial, a19255, trivial, trivial, trivial⟩

theorem a19257 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0481.g19257 ⟨trivial, trivial, trivial, trivial⟩

theorem a19258 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0481.g19258 ⟨trivial, a19257, trivial⟩

theorem a19259 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0481.g19259 ⟨trivial, a19258, trivial⟩

theorem a19260 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0481.g19260 ⟨trivial, a19259, trivial⟩

theorem a19261 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0481.g19261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19262 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0481.g19262 ⟨a19261, a19260, trivial⟩

theorem a19263 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0481.g19263 ⟨trivial, a19262, trivial⟩

theorem a19264 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0481.g19264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19265 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0481.g19265 ⟨a19264, a19263, a19256, trivial, trivial⟩

theorem a19266 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0481.g19266 ⟨trivial, trivial, trivial⟩

theorem a19267 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0481.g19267 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19268 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0481.g19268 ⟨a19267, trivial, a19266, trivial⟩

theorem a19269 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0481.g19269 ⟨trivial, a19268, trivial⟩

theorem a19270 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0481.g19270 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19271 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0481.g19271 ⟨trivial, a19270, trivial⟩

theorem a19272 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0481.g19272 ⟨trivial, a19271, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19273 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0481.g19273 ⟨a19272, a19269, trivial, trivial, trivial⟩

theorem a19274 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0481.g19274 ⟨trivial, a19273, trivial⟩

theorem a19275 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0481.g19275 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19276 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0481.g19276 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19277 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0481.g19277 ⟨trivial, a19276, trivial⟩

theorem a19278 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0481.g19278 ⟨trivial, a19277, trivial, trivial, trivial, trivial, trivial, trivial, a19275, trivial⟩

theorem a19279 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0481.g19279 ⟨a19278, a19274, trivial, trivial, trivial, trivial, a19265, trivial⟩

theorem a19280 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0482.g19280 ⟨a19279, a19253, a19227, a19224, trivial⟩

theorem a19281 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0482.g19281 ⟨trivial, trivial, trivial⟩

theorem a19282 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0482.g19282 ⟨trivial, trivial, trivial⟩

theorem a19283 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0482.g19283 ⟨trivial, trivial, trivial⟩

theorem a19284 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0482.g19284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19285 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0482.g19285 ⟨a19284, a19283, trivial, trivial, a19282, trivial⟩

theorem a19286 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0482.g19286 ⟨a19285, a19281, trivial⟩

theorem a19287 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0482.g19287 ⟨trivial, trivial, trivial⟩

theorem a19288 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0482.g19288 ⟨trivial, trivial, trivial⟩

theorem a19289 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0482.g19289 ⟨trivial, a19288, trivial⟩

theorem a19290 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0482.g19290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19291 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0482.g19291 ⟨a19290, a19289, a19287, trivial⟩

theorem a19292 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0482.g19292 ⟨trivial, trivial, trivial, trivial⟩

theorem a19293 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0482.g19293 ⟨trivial, a19292, trivial⟩

theorem a19294 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0482.g19294 ⟨trivial, a19293, trivial⟩

theorem a19295 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0482.g19295 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19296 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0482.g19296 ⟨a19295, trivial, trivial⟩

theorem a19297 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0482.g19297 ⟨trivial, a19296, trivial⟩

theorem a19298 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0482.g19298 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19299 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0482.g19299 ⟨trivial, trivial, trivial⟩

theorem a19300 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 222 Block0482.g19300 ⟨trivial, trivial, a19299, trivial, trivial, trivial, trivial, a19298, trivial⟩

theorem a19301 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0482.g19301 ⟨a19300, a19297, a19294, trivial, trivial, a19291, trivial⟩

theorem a19302 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0482.g19302 ⟨a19301, a19286, trivial⟩

theorem a19303 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0482.g19303 ⟨trivial, a19302, trivial⟩

theorem a19304 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0482.g19304 ⟨trivial, trivial, trivial⟩

theorem a19305 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0482.g19305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19306 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0482.g19306 ⟨a19305, a19304, trivial⟩

theorem a19307 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0482.g19307 ⟨trivial, trivial, trivial⟩

theorem a19308 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0482.g19308 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19309 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0482.g19309 ⟨a19308, trivial, trivial⟩

theorem a19310 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0482.g19310 ⟨trivial, a19309, trivial⟩

theorem a19311 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0482.g19311 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19312 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0482.g19312 ⟨a19311, a19310, a19307, trivial⟩

theorem a19313 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0482.g19313 ⟨trivial, a19312, trivial⟩

theorem a19314 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0482.g19314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19315 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0482.g19315 ⟨trivial, a19314, trivial⟩

theorem a19316 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0482.g19316 ⟨trivial, a19315, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19317 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0482.g19317 ⟨a19316, a19313, trivial, trivial, trivial, a19306, trivial⟩

theorem a19318 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0482.g19318 ⟨a19317, a19303, trivial, trivial⟩

theorem a19319 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0482.g19319 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19320 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0483.g19320 ⟨a19319, trivial, trivial⟩

theorem a19321 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0483.g19321 ⟨trivial, a19320, trivial⟩

theorem a19322 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0483.g19322 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19323 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0483.g19323 ⟨a19322, a19321, trivial, trivial, trivial⟩

theorem a19324 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0483.g19324 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19325 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0483.g19325 ⟨a19324, trivial, trivial, trivial⟩

theorem a19326 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0483.g19326 ⟨trivial, a19325, trivial⟩

theorem a19327 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0483.g19327 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19328 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0483.g19328 ⟨a19327, a19326, trivial, trivial, trivial⟩

theorem a19329 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0483.g19329 ⟨trivial, a19328, trivial⟩

theorem a19330 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0483.g19330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19331 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0483.g19331 ⟨a19330, a19329, trivial, trivial, a19323, trivial⟩

theorem a19332 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0483.g19332 ⟨a19331, a19318, trivial⟩

theorem a19333 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0483.g19333 ⟨trivial, trivial, trivial, trivial⟩

theorem a19334 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0483.g19334 ⟨trivial, a19333, trivial⟩

theorem a19335 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0483.g19335 ⟨trivial, a19334, trivial⟩

theorem a19336 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0483.g19336 ⟨a19335, a19332, trivial⟩

theorem a19337 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0483.g19337 ⟨trivial, trivial, trivial, trivial⟩

theorem a19338 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0483.g19338 ⟨trivial, a19337, trivial⟩

theorem a19339 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0483.g19339 ⟨trivial, trivial, trivial, trivial⟩

theorem a19340 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0483.g19340 ⟨trivial, a19339, trivial⟩

theorem a19341 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0483.g19341 ⟨trivial, a19340, trivial⟩

theorem a19342 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0483.g19342 ⟨trivial, a19341, a19338, trivial⟩

theorem a19343 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0483.g19343 ⟨a19342, a19336, trivial⟩

theorem a19344 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0483.g19344 ⟨trivial, trivial, trivial, trivial⟩

theorem a19345 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0483.g19345 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19346 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0483.g19346 ⟨a19345, a19344, trivial⟩

theorem a19347 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0483.g19347 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19348 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0483.g19348 ⟨a19347, trivial, trivial, trivial⟩

theorem a19349 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0483.g19349 ⟨a19348, a19346, trivial⟩

theorem a19350 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0483.g19350 ⟨trivial, trivial, trivial⟩

theorem a19351 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0483.g19351 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19352 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0483.g19352 ⟨a19351, trivial, trivial, a19350, trivial⟩

theorem a19353 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0483.g19353 ⟨a19352, a19349, trivial⟩

theorem a19354 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0483.g19354 ⟨trivial, trivial, trivial⟩

theorem a19355 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0483.g19355 ⟨trivial, a19354, trivial⟩

theorem a19356 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0483.g19356 ⟨trivial, trivial, trivial⟩

theorem a19357 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0483.g19357 ⟨trivial, a19356, trivial⟩

theorem a19358 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0483.g19358 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19359 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0483.g19359 ⟨a19358, a19357, a19355, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
