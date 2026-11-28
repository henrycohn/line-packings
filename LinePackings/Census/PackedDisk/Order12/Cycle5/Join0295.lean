module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1180
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1181
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1182
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1183
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0294

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a47200 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1180.g47200 ⟨trivial, a47199, trivial, a47195, trivial⟩

theorem a47201 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1180.g47201 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47202 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1180.g47202 ⟨a47201, trivial, trivial⟩

theorem a47203 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1180.g47203 ⟨trivial, a47202, trivial⟩

theorem a47204 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1180.g47204 ⟨trivial, a47203, a47200, trivial⟩

theorem a47205 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1180.g47205 ⟨trivial, trivial, trivial, trivial⟩

theorem a47206 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1180.g47206 ⟨a47205, trivial, trivial⟩

theorem a47207 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1180.g47207 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47208 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1180.g47208 ⟨a47207, a47206, trivial⟩

theorem a47209 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1180.g47209 ⟨trivial, trivial, trivial⟩

theorem a47210 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1180.g47210 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47211 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1180.g47211 ⟨a47210, a47209, trivial⟩

theorem a47212 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1180.g47212 ⟨trivial, a47211, trivial⟩

theorem a47213 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1180.g47213 ⟨trivial, trivial, trivial, trivial⟩

theorem a47214 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1180.g47214 ⟨trivial, trivial, trivial, trivial⟩

theorem a47215 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1180.g47215 ⟨trivial, trivial, a47214, trivial⟩

theorem a47216 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1180.g47216 ⟨trivial, a47215, trivial⟩

theorem a47217 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1180.g47217 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47218 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1180.g47218 ⟨a47217, a47216, trivial, trivial, trivial, a47213, trivial⟩

theorem a47219 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1180.g47219 ⟨a47218, a47212, a47208, trivial⟩

theorem a47220 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1180.g47220 ⟨trivial, trivial, trivial, trivial⟩

theorem a47221 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1180.g47221 ⟨a47220, trivial⟩

theorem a47222 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1180.g47222 ⟨a47221, trivial⟩

theorem a47223 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1180.g47223 ⟨trivial, a47222, trivial⟩

theorem a47224 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1180.g47224 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47225 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1180.g47225 ⟨a47224, trivial, trivial⟩

theorem a47226 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1180.g47226 ⟨a47225, trivial⟩

theorem a47227 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1180.g47227 ⟨trivial, trivial, trivial, trivial⟩

theorem a47228 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1180.g47228 ⟨a47227, a47226, trivial⟩

theorem a47229 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1180.g47229 ⟨trivial, trivial, trivial, trivial⟩

theorem a47230 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1180.g47230 ⟨trivial, a47229, trivial⟩

theorem a47231 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1180.g47231 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47232 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1180.g47232 ⟨a47231, a47230, trivial, trivial, trivial, trivial⟩

theorem a47233 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1180.g47233 ⟨a47232, a47228, trivial⟩

theorem a47234 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1180.g47234 ⟨trivial, trivial, trivial⟩

theorem a47235 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1180.g47235 ⟨trivial, a47234, trivial⟩

theorem a47236 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1180.g47236 ⟨trivial, a47235, trivial⟩

theorem a47237 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1180.g47237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47238 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1180.g47238 ⟨a47237, a47236, trivial, trivial⟩

theorem a47239 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1180.g47239 ⟨a47238, trivial, trivial⟩

theorem a47240 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1181.g47240 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47241 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1181.g47241 ⟨a47240, a47239, trivial⟩

theorem a47242 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1181.g47242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47243 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1181.g47243 ⟨a47242, trivial, trivial, trivial, trivial, trivial⟩

theorem a47244 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1181.g47244 ⟨a47243, a47241, trivial⟩

theorem a47245 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1181.g47245 ⟨trivial, a47244, trivial⟩

theorem a47246 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1181.g47246 ⟨trivial, trivial, trivial⟩

theorem a47247 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1181.g47247 ⟨trivial, trivial, a47246, trivial⟩

theorem a47248 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1181.g47248 ⟨trivial, trivial, trivial, trivial⟩

theorem a47249 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1181.g47249 ⟨trivial, trivial, trivial, trivial⟩

theorem a47250 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1181.g47250 ⟨trivial, a47249, trivial⟩

theorem a47251 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1181.g47251 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47252 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1181.g47252 ⟨a47251, a47250, a47248, trivial⟩

theorem a47253 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1181.g47253 ⟨trivial, a47252, trivial⟩

theorem a47254 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1181.g47254 ⟨trivial, trivial, trivial⟩

theorem a47255 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1181.g47255 ⟨trivial, a47254, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47256 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1181.g47256 ⟨a47255, a47253, trivial, trivial, trivial, a47247, trivial⟩

theorem a47257 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1181.g47257 ⟨a47256, a47245, a47233, trivial⟩

theorem a47258 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1181.g47258 ⟨trivial, trivial, trivial, trivial⟩

theorem a47259 : GoodAt (mkPar 12 5) tab12 [1, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1181.g47259 ⟨trivial, a47258, trivial⟩

theorem a47260 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1181.g47260 ⟨a47259, a47257, trivial⟩

theorem a47261 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1181.g47261 ⟨trivial, trivial, trivial, trivial⟩

theorem a47262 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1181.g47262 ⟨trivial, trivial, trivial, trivial⟩

theorem a47263 : GoodAt (mkPar 12 5) tab12 [2, 3, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1181.g47263 ⟨trivial, a47262, trivial⟩

theorem a47264 : GoodAt (mkPar 12 5) tab12 [3, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1181.g47264 ⟨trivial, a47263, trivial, a47261, trivial⟩

theorem a47265 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1181.g47265 ⟨a47264, a47260, a47223, a47219, trivial⟩

theorem a47266 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1181.g47266 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47267 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1181.g47267 ⟨trivial, a47266, trivial⟩

theorem a47268 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1181.g47268 ⟨trivial, a47267, trivial, trivial, trivial⟩

theorem a47269 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1181.g47269 ⟨trivial, a47268, trivial⟩

theorem a47270 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1181.g47270 ⟨a47269, trivial⟩

theorem a47271 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1181.g47271 ⟨trivial, a47270, trivial, trivial, trivial⟩

theorem a47272 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1181.g47272 ⟨a47271, trivial⟩

theorem a47273 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1181.g47273 ⟨a47272, trivial⟩

theorem a47274 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1181.g47274 ⟨trivial, trivial, trivial⟩

theorem a47275 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1181.g47275 ⟨trivial, a47274, trivial⟩

theorem a47276 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1181.g47276 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47277 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1181.g47277 ⟨a47276, a47275, trivial, trivial⟩

theorem a47278 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1181.g47278 ⟨a47277, a47273, trivial⟩

theorem a47279 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1181.g47279 ⟨trivial, trivial, trivial, trivial⟩

theorem a47280 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1182.g47280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47281 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1182.g47281 ⟨a47280, trivial, trivial, trivial, a47279, trivial⟩

theorem a47282 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1182.g47282 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47283 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1182.g47283 ⟨a47282, a47281, trivial⟩

theorem a47284 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1182.g47284 ⟨a47283, trivial⟩

theorem a47285 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1182.g47285 ⟨trivial, a47284, trivial⟩

theorem a47286 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1182.g47286 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47287 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1182.g47287 ⟨trivial, a47286, trivial⟩

theorem a47288 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1182.g47288 ⟨a47287, trivial⟩

theorem a47289 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1182.g47289 ⟨trivial, a47288, trivial, trivial, trivial, trivial⟩

theorem a47290 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1182.g47290 ⟨a47289, a47285, trivial, trivial, trivial⟩

theorem a47291 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1182.g47291 ⟨a47290, trivial, trivial⟩

theorem a47292 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1182.g47292 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47293 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1182.g47293 ⟨a47292, trivial⟩

theorem a47294 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1182.g47294 ⟨trivial, a47293, trivial⟩

theorem a47295 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1182.g47295 ⟨trivial, a47294, trivial, trivial, trivial, trivial, trivial⟩

theorem a47296 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1182.g47296 ⟨a47295, trivial, trivial, trivial⟩

theorem a47297 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1182.g47297 ⟨a47296, a47291, trivial⟩

theorem a47298 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1182.g47298 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47299 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1182.g47299 ⟨trivial, a47298, trivial⟩

theorem a47300 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1182.g47300 ⟨trivial, a47299, trivial, trivial⟩

theorem a47301 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1182.g47301 ⟨trivial, a47300, trivial⟩

theorem a47302 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1182.g47302 ⟨trivial, a47301, trivial⟩

theorem a47303 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1182.g47303 ⟨trivial, trivial, a47302, trivial, trivial, trivial, trivial, trivial⟩

theorem a47304 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1182.g47304 ⟨a47303, trivial, trivial, trivial, trivial⟩

theorem a47305 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1182.g47305 ⟨a47304, a47297, trivial⟩

theorem a47306 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1182.g47306 ⟨trivial, trivial, trivial, trivial⟩

theorem a47307 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1182.g47307 ⟨trivial, trivial, trivial, trivial⟩

theorem a47308 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1182.g47308 ⟨trivial, a47307, trivial⟩

theorem a47309 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1182.g47309 ⟨trivial, a47308, trivial⟩

theorem a47310 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1182.g47310 ⟨trivial, trivial, a47309, trivial, trivial, trivial, trivial, trivial⟩

theorem a47311 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1182.g47311 ⟨a47310, trivial, trivial, trivial, a47306, trivial⟩

theorem a47312 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1182.g47312 ⟨a47311, a47305, trivial⟩

theorem a47313 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1182.g47313 ⟨trivial, a47312, trivial⟩

theorem a47314 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1182.g47314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47315 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1182.g47315 ⟨a47314, trivial, trivial⟩

theorem a47316 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1182.g47316 ⟨trivial, a47315, trivial⟩

theorem a47317 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1182.g47317 ⟨trivial, a47316, trivial⟩

theorem a47318 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1182.g47318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47319 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1182.g47319 ⟨a47318, a47317, trivial⟩

theorem a47320 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1183.g47320 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47321 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1183.g47321 ⟨a47320, trivial, trivial⟩

theorem a47322 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1183.g47322 ⟨trivial, a47321, trivial⟩

theorem a47323 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1183.g47323 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47324 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1183.g47324 ⟨a47323, a47322, trivial⟩

theorem a47325 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1183.g47325 ⟨trivial, trivial, trivial, trivial⟩

theorem a47326 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1183.g47326 ⟨trivial, a47325, trivial⟩

theorem a47327 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1183.g47327 ⟨trivial, a47326, trivial⟩

theorem a47328 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1183.g47328 ⟨trivial, a47327, trivial⟩

theorem a47329 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1183.g47329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47330 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1183.g47330 ⟨a47329, a47328, a47324, trivial⟩

theorem a47331 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1183.g47331 ⟨trivial, a47330, trivial⟩

theorem a47332 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1183.g47332 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47333 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1183.g47333 ⟨trivial, a47332, trivial⟩

theorem a47334 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1183.g47334 ⟨trivial, a47333, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47335 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1183.g47335 ⟨a47334, a47331, trivial, trivial, trivial, a47319, trivial⟩

theorem a47336 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1183.g47336 ⟨a47335, a47313, a47278, trivial⟩

theorem a47337 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1183.g47337 ⟨trivial, trivial, trivial⟩

theorem a47338 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1183.g47338 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47339 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1183.g47339 ⟨a47338, a47337, trivial⟩

theorem a47340 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1183.g47340 ⟨trivial, trivial, a47339, trivial⟩

theorem a47341 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1183.g47341 ⟨trivial, trivial, trivial, trivial⟩

theorem a47342 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1183.g47342 ⟨a47341, trivial⟩

theorem a47343 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1183.g47343 ⟨trivial, a47342, trivial, trivial, trivial⟩

theorem a47344 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1183.g47344 ⟨a47343, trivial, trivial⟩

theorem a47345 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1183.g47345 ⟨a47344, trivial⟩

theorem a47346 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1183.g47346 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47347 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1183.g47347 ⟨trivial, a47346, trivial⟩

theorem a47348 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1183.g47348 ⟨trivial, a47347, trivial, trivial⟩

theorem a47349 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1183.g47349 ⟨a47348, trivial⟩

theorem a47350 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1183.g47350 ⟨trivial, a47349, trivial, trivial⟩

theorem a47351 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1183.g47351 ⟨trivial, trivial, a47350, trivial, trivial, trivial, trivial⟩

theorem a47352 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1183.g47352 ⟨a47351, trivial, trivial⟩

theorem a47353 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1183.g47353 ⟨a47352, a47345, trivial⟩

theorem a47354 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1183.g47354 ⟨trivial, trivial, trivial, trivial⟩

theorem a47355 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1183.g47355 ⟨trivial, trivial, a47354, trivial, trivial, trivial, trivial⟩

theorem a47356 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1183.g47356 ⟨a47355, trivial, trivial, trivial, trivial, trivial⟩

theorem a47357 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1183.g47357 ⟨a47356, a47353, trivial⟩

theorem a47358 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1183.g47358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47359 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1183.g47359 ⟨a47358, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
