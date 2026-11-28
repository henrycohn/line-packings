module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0880
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0881
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0882
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0883
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0219

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a35200 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0880.g35200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35201 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0880.g35201 ⟨a35200, a35199, trivial, trivial⟩

theorem a35202 : GoodAt (mkPar 11 4) tab11 [2, 2, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35202 ⟨trivial, a35201, trivial⟩

theorem a35203 : GoodAt (mkPar 11 4) tab11 [3, 2, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0880.g35203 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35204 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0880.g35204 ⟨a35203, a35202, a35197, a35193, trivial⟩

theorem a35205 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0880.g35205 ⟨trivial, trivial, trivial, trivial⟩

theorem a35206 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0880.g35206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35207 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0880.g35207 ⟨a35206, a35205, trivial⟩

theorem a35208 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0880.g35208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35209 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0880.g35209 ⟨a35208, trivial, trivial, trivial, trivial⟩

theorem a35210 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 1, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0880.g35210 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35211 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0880.g35211 ⟨a35210, trivial, trivial, trivial, trivial⟩

theorem a35212 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35212 ⟨trivial, a35211, trivial⟩

theorem a35213 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0880.g35213 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35214 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 1, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0880.g35214 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35215 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 1, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35215 ⟨trivial, a35214, trivial⟩

theorem a35216 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 1, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0880.g35216 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35217 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0880.g35217 ⟨a35216, a35215, trivial, trivial, trivial, trivial, a35213, trivial⟩

theorem a35218 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0880.g35218 ⟨a35217, a35212, trivial, a35209, trivial⟩

theorem a35219 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35219 ⟨trivial, a35218, trivial⟩

theorem a35220 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0880.g35220 ⟨trivial, trivial, trivial, trivial⟩

theorem a35221 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0880.g35221 ⟨a35220, a35219, a35207, trivial⟩

theorem a35222 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0880.g35222 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35223 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0880.g35223 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35224 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0880.g35224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35225 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 4 Block0880.g35225 ⟨a35224, trivial, a35223, a35222, trivial⟩

theorem a35226 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0880.g35226 ⟨trivial, trivial, trivial, trivial⟩

theorem a35227 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0880.g35227 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35228 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0880.g35228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35229 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 30 Block0880.g35229 ⟨a35228, trivial, trivial, trivial, trivial, a35227, trivial⟩

theorem a35230 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0880.g35230 ⟨a35229, a35226, a35225, trivial⟩

theorem a35231 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35231 ⟨trivial, a35230, trivial⟩

theorem a35232 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0880.g35232 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35233 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0880.g35233 ⟨trivial, trivial, a35232, trivial, trivial⟩

theorem a35234 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0880.g35234 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35235 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0880.g35235 ⟨trivial, a35234, trivial⟩

theorem a35236 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0880.g35236 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35237 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0880.g35237 ⟨a35236, a35235, trivial, a35233, trivial⟩

theorem a35238 : GoodAt (mkPar 11 4) tab11 [2, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0880.g35238 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35239 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0880.g35239 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35240 : GoodAt (mkPar 11 4) tab11 [1, 3, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0881.g35240 ⟨trivial, trivial, a35239, trivial⟩

theorem a35241 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0881.g35241 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35242 : GoodAt (mkPar 11 4) tab11 [2, 3, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35242 ⟨trivial, a35241, trivial⟩

theorem a35243 : GoodAt (mkPar 11 4) tab11 [3, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0881.g35243 ⟨trivial, a35242, a35240, trivial, trivial⟩

theorem a35244 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0881.g35244 ⟨trivial, trivial, trivial, trivial⟩

theorem a35245 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 4, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0881.g35245 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35246 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35246 ⟨trivial, a35245, trivial⟩

theorem a35247 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0881.g35247 ⟨trivial, a35246, trivial, trivial, trivial, trivial⟩

theorem a35248 : GoodAt (mkPar 11 4) tab11 [1, 4, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35248 ⟨trivial, a35247, trivial⟩

theorem a35249 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0881.g35249 ⟨trivial, a35248, a35244, trivial⟩

theorem a35250 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0881.g35250 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35251 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0881.g35251 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35252 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35252 ⟨trivial, a35251, trivial⟩

theorem a35253 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0881.g35253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35254 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0881.g35254 ⟨a35253, a35252, trivial, a35250, trivial⟩

theorem a35255 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35255 ⟨trivial, a35254, trivial⟩

theorem a35256 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0881.g35256 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35257 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0881.g35257 ⟨trivial, trivial, trivial, trivial, trivial, a35256, trivial⟩

theorem a35258 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0881.g35258 ⟨a35257, a35255, a35249, a35243, a35238, trivial, a35237, trivial⟩

theorem a35259 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 1 Block0881.g35259 ⟨a35258, a35231, a35221, a35204, a35192, trivial, trivial⟩

theorem a35260 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0881.g35260 ⟨a35259, a35189, a35147, trivial, trivial⟩

theorem a35261 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0881.g35261 ⟨trivial, trivial, trivial, trivial⟩

theorem a35262 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35262 ⟨trivial, a35261, trivial⟩

theorem a35263 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35263 ⟨trivial, a35262, trivial⟩

theorem a35264 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0881.g35264 ⟨trivial, trivial, trivial⟩

theorem a35265 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0881.g35265 ⟨a35264, trivial⟩

theorem a35266 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0881.g35266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35267 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 7 Block0881.g35267 ⟨a35266, a35265, a35263, trivial, trivial, trivial, trivial⟩

theorem a35268 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0881.g35268 ⟨a35267, trivial, trivial⟩

theorem a35269 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0881.g35269 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35270 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0881.g35270 ⟨a35269, trivial, trivial, trivial, trivial⟩

theorem a35271 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0881.g35271 ⟨a35270, trivial, trivial, trivial⟩

theorem a35272 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0881.g35272 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35273 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0881.g35273 ⟨a35272, trivial, trivial, trivial⟩

theorem a35274 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0881.g35274 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35275 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35275 ⟨trivial, a35274, trivial⟩

theorem a35276 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0881.g35276 ⟨trivial, a35275, trivial⟩

theorem a35277 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0881.g35277 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35278 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0881.g35278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a35277, trivial⟩

theorem a35279 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0881.g35279 ⟨a35278, a35276, trivial, trivial, a35273, trivial⟩

theorem a35280 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0882.g35280 ⟨a35279, a35271, trivial⟩

theorem a35281 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35281 ⟨trivial, a35280, trivial⟩

theorem a35282 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0882.g35282 ⟨trivial, trivial, trivial, trivial⟩

theorem a35283 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0882.g35283 ⟨trivial, trivial, trivial, trivial⟩

theorem a35284 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0882.g35284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a35283, trivial⟩

theorem a35285 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0882.g35285 ⟨a35284, trivial, a35282, trivial⟩

theorem a35286 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0882.g35286 ⟨trivial, trivial, trivial, trivial⟩

theorem a35287 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35287 ⟨trivial, a35286, trivial⟩

theorem a35288 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0882.g35288 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35289 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0882.g35289 ⟨a35288, a35287, trivial, trivial, trivial⟩

theorem a35290 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35290 ⟨trivial, a35289, trivial⟩

theorem a35291 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35291 ⟨trivial, a35290, trivial⟩

theorem a35292 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0882.g35292 ⟨trivial, trivial, trivial, trivial⟩

theorem a35293 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0882.g35293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35294 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0882.g35294 ⟨a35293, trivial, trivial, trivial⟩

theorem a35295 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35295 ⟨trivial, a35294, trivial⟩

theorem a35296 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0882.g35296 ⟨trivial, trivial, trivial, trivial⟩

theorem a35297 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0882.g35297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a35296, trivial⟩

theorem a35298 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0882.g35298 ⟨a35297, a35295, trivial, a35292, trivial⟩

theorem a35299 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35299 ⟨trivial, a35298, trivial⟩

theorem a35300 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0882.g35300 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35301 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0882.g35301 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35302 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35302 ⟨trivial, a35301, trivial⟩

theorem a35303 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35303 ⟨trivial, a35302, trivial⟩

theorem a35304 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0882.g35304 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35305 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35305 ⟨trivial, a35304, trivial⟩

theorem a35306 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 78 Block0882.g35306 ⟨trivial, a35305, a35303, trivial, trivial, trivial, a35300, trivial⟩

theorem a35307 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0882.g35307 ⟨a35306, a35299, a35291, trivial, trivial, a35285, trivial⟩

theorem a35308 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0882.g35308 ⟨a35307, a35281, trivial, trivial⟩

theorem a35309 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0882.g35309 ⟨trivial, trivial, trivial, trivial⟩

theorem a35310 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35310 ⟨trivial, a35309, trivial⟩

theorem a35311 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0882.g35311 ⟨a35310, a35308, trivial⟩

theorem a35312 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0882.g35312 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35313 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0882.g35313 ⟨a35312, trivial, trivial, trivial⟩

theorem a35314 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0882.g35314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35315 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0882.g35315 ⟨a35314, trivial, trivial, trivial⟩

theorem a35316 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0882.g35316 ⟨trivial, a35315, trivial⟩

theorem a35317 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0882.g35317 ⟨trivial, a35316, a35313, trivial⟩

theorem a35318 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0882.g35318 ⟨a35317, a35311, a35268, trivial⟩

theorem a35319 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0882.g35319 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35320 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0883.g35320 ⟨trivial, trivial, a35319, trivial⟩

theorem a35321 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0883.g35321 ⟨trivial, trivial, trivial⟩

theorem a35322 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35322 ⟨trivial, a35321, trivial⟩

theorem a35323 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0883.g35323 ⟨trivial, a35322, trivial, trivial⟩

theorem a35324 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0883.g35324 ⟨trivial, trivial, trivial⟩

theorem a35325 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35325 ⟨trivial, a35324, trivial⟩

theorem a35326 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0883.g35326 ⟨trivial, a35325, a35323, trivial, trivial⟩

theorem a35327 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0883.g35327 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35328 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0883.g35328 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35329 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0883.g35329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35330 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0883.g35330 ⟨a35329, a35328, a35327, trivial⟩

theorem a35331 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0883.g35331 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35332 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0883.g35332 ⟨trivial, trivial, trivial, trivial, a35331, trivial⟩

theorem a35333 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0883.g35333 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35334 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0883.g35334 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35335 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0883.g35335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35336 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0883.g35336 ⟨a35335, trivial, trivial, a35334, trivial⟩

theorem a35337 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35337 ⟨trivial, a35336, trivial⟩

theorem a35338 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0883.g35338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35339 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 38 Block0883.g35339 ⟨a35338, a35337, trivial, a35333, a35332, trivial, trivial, a35330, trivial⟩

theorem a35340 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0883.g35340 ⟨a35339, a35326, a35320, trivial, trivial⟩

theorem a35341 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0883.g35341 ⟨trivial, trivial, trivial⟩

theorem a35342 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35342 ⟨trivial, a35341, trivial⟩

theorem a35343 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0883.g35343 ⟨trivial, a35342, trivial, trivial⟩

theorem a35344 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0883.g35344 ⟨trivial, trivial, a35343, trivial⟩

theorem a35345 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0883.g35345 ⟨trivial, trivial, trivial⟩

theorem a35346 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35346 ⟨trivial, a35345, trivial⟩

theorem a35347 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0883.g35347 ⟨trivial, a35346, trivial, trivial⟩

theorem a35348 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35348 ⟨trivial, a35347, trivial⟩

theorem a35349 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0883.g35349 ⟨trivial, a35348, a35344, trivial⟩

theorem a35350 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0883.g35350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35351 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0883.g35351 ⟨a35350, trivial, trivial⟩

theorem a35352 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0883.g35352 ⟨trivial, a35351, trivial⟩

theorem a35353 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0883.g35353 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35354 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0883.g35354 ⟨a35353, a35352, trivial, trivial, trivial⟩

theorem a35355 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 1, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0883.g35355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35356 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0883.g35356 ⟨a35355, trivial, trivial, trivial, trivial⟩

theorem a35357 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 1, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0883.g35357 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35358 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 1, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0883.g35358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35359 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 1, 3, 2, 0, 3, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0883.g35359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a35358, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
