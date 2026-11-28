module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0880
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0881
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0882
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0883
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0219

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a35200 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0880.g35200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35201 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0880.g35201 ⟨a35200, a35199, trivial, trivial, trivial, trivial, trivial⟩

theorem a35202 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35202 ⟨trivial, a35201, trivial⟩

theorem a35203 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0880.g35203 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35204 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0880.g35204 ⟨a35203, a35202, trivial, trivial, trivial, trivial, trivial, a35196, trivial⟩

theorem a35205 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0880.g35205 ⟨a35204, a35191, trivial, trivial, trivial, a35178, trivial⟩

theorem a35206 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0880.g35206 ⟨a35205, a35152, trivial⟩

theorem a35207 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0880.g35207 ⟨a35206, trivial⟩

theorem a35208 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0880.g35208 ⟨trivial, trivial, trivial, trivial⟩

theorem a35209 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35209 ⟨trivial, a35208, trivial⟩

theorem a35210 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35210 ⟨trivial, a35209, trivial⟩

theorem a35211 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0880.g35211 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35212 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block0880.g35212 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a35211, trivial⟩

theorem a35213 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0880.g35213 ⟨a35212, a35210, trivial, trivial, trivial, trivial⟩

theorem a35214 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 1, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0880.g35214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35215 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0880.g35215 ⟨a35214, trivial, trivial, trivial, trivial, trivial⟩

theorem a35216 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35216 ⟨trivial, a35215, trivial⟩

theorem a35217 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35217 ⟨trivial, a35216, trivial⟩

theorem a35218 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0880.g35218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35219 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0880.g35219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35220 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35220 ⟨trivial, a35219, trivial⟩

theorem a35221 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0880.g35221 ⟨trivial, a35220, trivial, trivial, trivial, trivial, trivial, a35218, trivial⟩

theorem a35222 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0880.g35222 ⟨a35221, a35217, a35213, trivial⟩

theorem a35223 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35223 ⟨trivial, a35222, trivial⟩

theorem a35224 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0880.g35224 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35225 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0880.g35225 ⟨trivial, trivial, a35224, trivial⟩

theorem a35226 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0880.g35226 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35227 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0880.g35227 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35228 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35228 ⟨trivial, a35227, trivial⟩

theorem a35229 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0880.g35229 ⟨trivial, a35228, trivial, a35226, trivial⟩

theorem a35230 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35230 ⟨trivial, a35229, trivial⟩

theorem a35231 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0880.g35231 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35232 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0880.g35232 ⟨a35231, a35230, trivial, trivial, trivial, trivial, a35225, trivial⟩

theorem a35233 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0880.g35233 ⟨a35232, a35223, trivial, trivial, trivial⟩

theorem a35234 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0880.g35234 ⟨trivial, trivial, trivial, trivial⟩

theorem a35235 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35235 ⟨trivial, a35234, trivial⟩

theorem a35236 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0880.g35236 ⟨trivial, a35235, trivial, trivial, trivial, trivial⟩

theorem a35237 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0880.g35237 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35238 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35238 ⟨trivial, a35237, trivial⟩

theorem a35239 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0880.g35239 ⟨trivial, a35238, trivial, trivial, trivial, trivial⟩

theorem a35240 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35240 ⟨trivial, a35239, trivial⟩

theorem a35241 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0881.g35241 ⟨trivial, a35240, trivial, trivial, trivial, a35236, trivial⟩

theorem a35242 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0881.g35242 ⟨a35241, a35233, trivial⟩

theorem a35243 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0881.g35243 ⟨a35242, trivial⟩

theorem a35244 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0881.g35244 ⟨a35243, a35207, trivial, trivial⟩

theorem a35245 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0881.g35245 ⟨a35244, trivial⟩

theorem a35246 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0881.g35246 ⟨a35245, trivial⟩

theorem a35247 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0881.g35247 ⟨trivial, trivial, trivial⟩

theorem a35248 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35248 ⟨trivial, a35247, trivial⟩

theorem a35249 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0881.g35249 ⟨trivial, a35248, trivial, trivial, trivial⟩

theorem a35250 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35250 ⟨trivial, a35249, trivial⟩

theorem a35251 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35251 ⟨trivial, a35250, trivial⟩

theorem a35252 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0881.g35252 ⟨trivial, a35251, trivial, trivial, trivial⟩

theorem a35253 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0881.g35253 ⟨a35252, trivial, trivial⟩

theorem a35254 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0881.g35254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35255 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0881.g35255 ⟨a35254, trivial, trivial, trivial⟩

theorem a35256 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35256 ⟨trivial, a35255, trivial⟩

theorem a35257 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35257 ⟨trivial, a35256, trivial⟩

theorem a35258 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0881.g35258 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35259 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0881.g35259 ⟨a35258, a35257, trivial, trivial⟩

theorem a35260 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0881.g35260 ⟨trivial, trivial, trivial, trivial⟩

theorem a35261 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0881.g35261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35262 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0881.g35262 ⟨a35261, trivial, trivial, trivial⟩

theorem a35263 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35263 ⟨trivial, a35262, trivial⟩

theorem a35264 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0881.g35264 ⟨trivial, a35263, a35260, trivial⟩

theorem a35265 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0881.g35265 ⟨trivial, trivial, trivial, trivial⟩

theorem a35266 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0881.g35266 ⟨trivial, trivial, trivial, trivial⟩

theorem a35267 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 110 Block0881.g35267 ⟨trivial, trivial, a35266, trivial, trivial, trivial, a35265, trivial⟩

theorem a35268 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0881.g35268 ⟨a35267, a35264, trivial, trivial, trivial⟩

theorem a35269 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0881.g35269 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35270 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0881.g35270 ⟨trivial, trivial, trivial, trivial⟩

theorem a35271 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 110 Block0881.g35271 ⟨trivial, trivial, a35270, trivial, trivial, trivial, a35269, trivial⟩

theorem a35272 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0881.g35272 ⟨a35271, trivial, a35268, trivial⟩

theorem a35273 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35273 ⟨trivial, a35272, trivial⟩

theorem a35274 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0881.g35274 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35275 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0881.g35275 ⟨trivial, trivial, trivial, a35274, trivial⟩

theorem a35276 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35276 ⟨trivial, a35275, trivial⟩

theorem a35277 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0881.g35277 ⟨trivial, a35276, trivial, trivial, trivial, trivial, trivial⟩

theorem a35278 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0881.g35278 ⟨a35277, a35273, trivial, trivial, trivial⟩

theorem a35279 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0881.g35279 ⟨a35278, trivial⟩

theorem a35280 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0882.g35280 ⟨trivial, trivial, trivial, trivial⟩

theorem a35281 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0882.g35281 ⟨trivial, a35280, trivial, trivial, trivial⟩

theorem a35282 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0882.g35282 ⟨trivial, trivial, a35281, trivial⟩

theorem a35283 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35283 ⟨trivial, a35282, trivial⟩

theorem a35284 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0882.g35284 ⟨trivial, a35283, trivial, trivial, trivial⟩

theorem a35285 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0882.g35285 ⟨a35284, trivial⟩

theorem a35286 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0882.g35286 ⟨a35285, a35279, trivial, trivial, a35259, trivial⟩

theorem a35287 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0882.g35287 ⟨a35286, trivial, a35253, trivial⟩

theorem a35288 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0882.g35288 ⟨a35287, trivial, trivial⟩

theorem a35289 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0882.g35289 ⟨a35288, a35246, trivial⟩

theorem a35290 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0882.g35290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35291 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0882.g35291 ⟨a35290, trivial, trivial, trivial, trivial⟩

theorem a35292 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0882.g35292 ⟨a35291, trivial, trivial, trivial⟩

theorem a35293 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0882.g35293 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35294 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0882.g35294 ⟨a35293, a35292, trivial⟩

theorem a35295 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0882.g35295 ⟨trivial, trivial, trivial, trivial⟩

theorem a35296 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0882.g35296 ⟨trivial, trivial, a35295, trivial⟩

theorem a35297 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0882.g35297 ⟨trivial, trivial, trivial⟩

theorem a35298 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0882.g35298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35299 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0882.g35299 ⟨a35298, trivial, trivial, a35297, trivial⟩

theorem a35300 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35300 ⟨trivial, a35299, trivial⟩

theorem a35301 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35301 ⟨trivial, a35300, trivial⟩

theorem a35302 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0882.g35302 ⟨trivial, trivial, trivial, trivial⟩

theorem a35303 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35303 ⟨trivial, a35302, trivial⟩

theorem a35304 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0882.g35304 ⟨trivial, a35303, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35305 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0882.g35305 ⟨a35304, a35301, trivial, trivial, trivial⟩

theorem a35306 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0882.g35306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35307 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0882.g35307 ⟨a35306, a35305, trivial⟩

theorem a35308 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35308 ⟨trivial, a35307, trivial⟩

theorem a35309 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0882.g35309 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35310 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35310 ⟨trivial, a35309, trivial⟩

theorem a35311 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35311 ⟨trivial, a35310, trivial⟩

theorem a35312 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0882.g35312 ⟨trivial, a35311, trivial, trivial, trivial, trivial⟩

theorem a35313 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0882.g35313 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35314 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35314 ⟨trivial, a35313, trivial⟩

theorem a35315 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0882.g35315 ⟨trivial, a35314, a35312, trivial⟩

theorem a35316 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35316 ⟨trivial, a35315, trivial⟩

theorem a35317 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0882.g35317 ⟨trivial, trivial, trivial, trivial⟩

theorem a35318 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0882.g35318 ⟨a35317, trivial⟩

theorem a35319 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block0882.g35319 ⟨a35318, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35320 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 63 Block0883.g35320 ⟨a35319, a35316, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35321 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0883.g35321 ⟨a35320, a35308, trivial, trivial, trivial, trivial, a35296, trivial⟩

theorem a35322 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0883.g35322 ⟨a35321, trivial, trivial, a35294, trivial⟩

theorem a35323 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0883.g35323 ⟨a35322, trivial, trivial⟩

theorem a35324 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0883.g35324 ⟨trivial, trivial, trivial, trivial⟩

theorem a35325 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35325 ⟨trivial, a35324, trivial⟩

theorem a35326 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35326 ⟨trivial, a35325, trivial⟩

theorem a35327 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0883.g35327 ⟨trivial, trivial, trivial, trivial⟩

theorem a35328 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35328 ⟨trivial, a35327, trivial⟩

theorem a35329 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0883.g35329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35330 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0883.g35330 ⟨a35329, a35328, trivial, trivial, trivial⟩

theorem a35331 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0883.g35331 ⟨a35330, a35326, trivial, trivial⟩

theorem a35332 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0883.g35332 ⟨trivial, trivial, trivial⟩

theorem a35333 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35333 ⟨trivial, a35332, trivial⟩

theorem a35334 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0883.g35334 ⟨trivial, a35333, trivial, trivial, trivial⟩

theorem a35335 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35335 ⟨trivial, a35334, trivial⟩

theorem a35336 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35336 ⟨trivial, a35335, trivial⟩

theorem a35337 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0883.g35337 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35338 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0883.g35338 ⟨a35337, a35336, trivial, trivial, trivial⟩

theorem a35339 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0883.g35339 ⟨a35338, trivial, trivial⟩

theorem a35340 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35340 ⟨trivial, a35339, trivial⟩

theorem a35341 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0883.g35341 ⟨trivial, trivial, trivial⟩

theorem a35342 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35342 ⟨trivial, a35341, trivial⟩

theorem a35343 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0883.g35343 ⟨trivial, a35342, trivial, trivial⟩

theorem a35344 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35344 ⟨trivial, a35343, trivial⟩

theorem a35345 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0883.g35345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35346 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block0883.g35346 ⟨a35345, a35344, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35347 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0883.g35347 ⟨a35346, a35340, trivial, trivial, a35331, trivial⟩

theorem a35348 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0883.g35348 ⟨a35347, a35323, trivial⟩

theorem a35349 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0883.g35349 ⟨trivial, trivial, trivial, trivial⟩

theorem a35350 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35350 ⟨trivial, a35349, trivial⟩

theorem a35351 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0883.g35351 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35352 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0883.g35352 ⟨a35351, trivial, trivial, trivial⟩

theorem a35353 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0883.g35353 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35354 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0883.g35354 ⟨a35353, a35352, trivial⟩

theorem a35355 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35355 ⟨trivial, a35354, trivial⟩

theorem a35356 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0883.g35356 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35357 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0883.g35357 ⟨trivial, trivial, a35356, trivial⟩

theorem a35358 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35358 ⟨trivial, a35357, trivial⟩

theorem a35359 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0883.g35359 ⟨trivial, a35358, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
