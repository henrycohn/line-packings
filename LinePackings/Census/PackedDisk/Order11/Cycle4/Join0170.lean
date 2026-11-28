module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0680
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0681
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0682
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0683
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0169

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a27200 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0680.g27200 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27201 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0680.g27201 ⟨a27200, a27199, a27198, trivial⟩

theorem a27202 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0680.g27202 ⟨trivial, trivial, trivial, trivial⟩

theorem a27203 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0680.g27203 ⟨trivial, a27202, trivial⟩

theorem a27204 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0680.g27204 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27205 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0680.g27205 ⟨a27204, a27203, a27201, trivial⟩

theorem a27206 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0680.g27206 ⟨trivial, a27205, trivial⟩

theorem a27207 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0680.g27207 ⟨trivial, trivial, trivial, trivial⟩

theorem a27208 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0680.g27208 ⟨trivial, trivial, a27207, trivial⟩

theorem a27209 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 7, 6, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0680.g27209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27210 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 7, 6, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0680.g27210 ⟨trivial, a27209, trivial⟩

theorem a27211 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0680.g27211 ⟨trivial, trivial, a27210, trivial⟩

theorem a27212 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0680.g27212 ⟨trivial, trivial, trivial, a27211, trivial⟩

theorem a27213 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0680.g27213 ⟨trivial, a27212, trivial⟩

theorem a27214 : GoodAt (mkPar 11 4) tab11 [8, 6, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0680.g27214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27215 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 9 126 Block0680.g27215 ⟨a27214, a27213, trivial, trivial, trivial, trivial, trivial, trivial, a27208, trivial⟩

theorem a27216 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 18 Block0680.g27216 ⟨a27215, a27206, trivial, a27195, a27192, trivial, a27191, trivial⟩

theorem a27217 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0680.g27217 ⟨a27216, a27182, trivial, trivial⟩

theorem a27218 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0680.g27218 ⟨trivial, trivial, trivial⟩

theorem a27219 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0680.g27219 ⟨trivial, a27218, trivial⟩

theorem a27220 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0680.g27220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27221 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0680.g27221 ⟨a27220, a27219, trivial, trivial⟩

theorem a27222 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0680.g27222 ⟨trivial, a27221, trivial⟩

theorem a27223 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0680.g27223 ⟨a27222, a27217, trivial⟩

theorem a27224 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0680.g27224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27225 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0680.g27225 ⟨a27224, trivial, trivial, trivial⟩

theorem a27226 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0680.g27226 ⟨trivial, a27225, trivial⟩

theorem a27227 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0680.g27227 ⟨trivial, trivial, trivial⟩

theorem a27228 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0680.g27228 ⟨trivial, a27227, a27226, trivial⟩

theorem a27229 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0680.g27229 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27230 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0680.g27230 ⟨a27229, a27228, trivial⟩

theorem a27231 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0680.g27231 ⟨trivial, a27230, trivial⟩

theorem a27232 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0680.g27232 ⟨trivial, trivial, trivial, trivial⟩

theorem a27233 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0680.g27233 ⟨trivial, a27232, trivial⟩

theorem a27234 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0680.g27234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27235 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0680.g27235 ⟨trivial, trivial, trivial, trivial⟩

theorem a27236 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0680.g27236 ⟨trivial, trivial, a27235, trivial⟩

theorem a27237 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0680.g27237 ⟨trivial, a27236, trivial⟩

theorem a27238 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 10 1023 Block0680.g27238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27239 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 54 Block0680.g27239 ⟨a27238, a27237, trivial, trivial, a27234, trivial, trivial, a27233, trivial⟩

theorem a27240 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0681.g27240 ⟨a27239, a27231, trivial, trivial⟩

theorem a27241 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0681.g27241 ⟨trivial, trivial, trivial, trivial⟩

theorem a27242 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0681.g27242 ⟨trivial, trivial, trivial, trivial⟩

theorem a27243 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0681.g27243 ⟨trivial, a27242, trivial⟩

theorem a27244 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0681.g27244 ⟨trivial, a27243, trivial, a27241, trivial⟩

theorem a27245 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0681.g27245 ⟨trivial, trivial, a27244, trivial⟩

theorem a27246 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0681.g27246 ⟨trivial, trivial, trivial⟩

theorem a27247 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0681.g27247 ⟨trivial, a27246, trivial⟩

theorem a27248 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0681.g27248 ⟨trivial, a27247, trivial, trivial, trivial⟩

theorem a27249 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0681.g27249 ⟨trivial, trivial, trivial⟩

theorem a27250 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 4, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0681.g27250 ⟨trivial, trivial, trivial⟩

theorem a27251 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 4, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0681.g27251 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27252 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 4, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0681.g27252 ⟨a27251, a27250, trivial⟩

theorem a27253 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 4, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0681.g27253 ⟨trivial, a27252, trivial⟩

theorem a27254 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 4, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0681.g27254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27255 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0681.g27255 ⟨a27254, a27253, trivial, trivial, trivial⟩

theorem a27256 : GoodAt (mkPar 11 4) tab11 [2, 4, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0681.g27256 ⟨trivial, a27255, trivial⟩

theorem a27257 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 8 Block0681.g27257 ⟨trivial, a27256, a27249, a27248, trivial⟩

theorem a27258 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0681.g27258 ⟨trivial, trivial, trivial⟩

theorem a27259 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0681.g27259 ⟨trivial, trivial, a27258, trivial⟩

theorem a27260 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0681.g27260 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27261 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0681.g27261 ⟨a27260, trivial, trivial, trivial, trivial⟩

theorem a27262 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0681.g27262 ⟨trivial, a27261, trivial⟩

theorem a27263 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0681.g27263 ⟨trivial, trivial, trivial, trivial⟩

theorem a27264 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0681.g27264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27265 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0681.g27265 ⟨a27264, trivial, a27263, trivial⟩

theorem a27266 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0681.g27266 ⟨trivial, trivial, trivial, trivial⟩

theorem a27267 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0681.g27267 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27268 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 23 Block0681.g27268 ⟨a27267, trivial, a27266, trivial, trivial, trivial, trivial⟩

theorem a27269 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0681.g27269 ⟨a27268, a27265, a27262, trivial⟩

theorem a27270 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0681.g27270 ⟨trivial, trivial, trivial, trivial⟩

theorem a27271 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0681.g27271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27272 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0681.g27272 ⟨trivial, a27271, trivial⟩

theorem a27273 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0681.g27273 ⟨trivial, a27272, trivial, trivial, trivial, a27270, trivial⟩

theorem a27274 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0681.g27274 ⟨a27273, a27269, trivial⟩

theorem a27275 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0681.g27275 ⟨trivial, a27274, trivial⟩

theorem a27276 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0681.g27276 ⟨trivial, trivial, trivial, trivial⟩

theorem a27277 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0681.g27277 ⟨trivial, a27276, trivial⟩

theorem a27278 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0681.g27278 ⟨trivial, trivial, trivial, trivial⟩

theorem a27279 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0681.g27279 ⟨trivial, trivial, a27278, trivial⟩

theorem a27280 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0682.g27280 ⟨trivial, a27279, trivial⟩

theorem a27281 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0682.g27281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27282 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0682.g27282 ⟨a27281, a27280, trivial, trivial, trivial, trivial, trivial, a27277, trivial⟩

theorem a27283 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0682.g27283 ⟨a27282, a27275, a27259, trivial, trivial⟩

theorem a27284 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0682.g27284 ⟨trivial, a27283, trivial⟩

theorem a27285 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0682.g27285 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27286 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0682.g27286 ⟨trivial, a27285, trivial⟩

theorem a27287 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0682.g27287 ⟨trivial, trivial, a27286, trivial⟩

theorem a27288 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0682.g27288 ⟨trivial, trivial, a27287, trivial⟩

theorem a27289 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0682.g27289 ⟨trivial, a27288, trivial⟩

theorem a27290 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0682.g27290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27291 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0682.g27291 ⟨a27290, a27289, trivial, trivial, trivial⟩

theorem a27292 : GoodAt (mkPar 11 4) tab11 [0, 3, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0682.g27292 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27293 : GoodAt (mkPar 11 4) tab11 [3, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0682.g27293 ⟨trivial, trivial, a27292, trivial⟩

theorem a27294 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0682.g27294 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27295 : GoodAt (mkPar 11 4) tab11 [2, 4, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0682.g27295 ⟨trivial, a27294, trivial⟩

theorem a27296 : GoodAt (mkPar 11 4) tab11 [4, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0682.g27296 ⟨trivial, a27295, trivial, trivial, trivial⟩

theorem a27297 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 6, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0682.g27297 ⟨trivial, trivial, trivial, trivial⟩

theorem a27298 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0682.g27298 ⟨trivial, trivial, trivial, a27297, trivial⟩

theorem a27299 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0682.g27299 ⟨trivial, trivial, a27298, trivial⟩

theorem a27300 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0682.g27300 ⟨trivial, a27299, trivial⟩

theorem a27301 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0682.g27301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27302 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0682.g27302 ⟨a27301, a27300, trivial, trivial, trivial, trivial⟩

theorem a27303 : GoodAt (mkPar 11 4) tab11 [6, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0682.g27303 ⟨trivial, a27302, trivial⟩

theorem a27304 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0682.g27304 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27305 : GoodAt (mkPar 11 4) tab11 [6, 7, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0682.g27305 ⟨a27304, trivial⟩

theorem a27306 : GoodAt (mkPar 11 4) tab11 [7, 7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 63 Block0682.g27306 ⟨a27305, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27307 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 38 Block0682.g27307 ⟨a27306, a27303, trivial, a27296, a27293, trivial, trivial, a27291, trivial⟩

theorem a27308 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 38 Block0682.g27308 ⟨a27307, a27284, trivial, a27257, a27245, trivial, trivial, a27240, trivial⟩

theorem a27309 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0682.g27309 ⟨a27308, a27223, a27145, trivial, a27130, trivial⟩

theorem a27310 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0682.g27310 ⟨a27309, a27080, trivial⟩

theorem a27311 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 0, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0682.g27311 ⟨trivial, trivial, trivial⟩

theorem a27312 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0682.g27312 ⟨trivial, a27311, trivial, trivial, trivial⟩

theorem a27313 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0682.g27313 ⟨a27312, trivial, trivial⟩

theorem a27314 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0682.g27314 ⟨trivial, a27313, trivial⟩

theorem a27315 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0682.g27315 ⟨trivial, a27314, trivial⟩

theorem a27316 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0682.g27316 ⟨a27315, trivial⟩

theorem a27317 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0682.g27317 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27318 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0682.g27318 ⟨a27317, trivial, trivial⟩

theorem a27319 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0682.g27319 ⟨trivial, a27318, trivial⟩

theorem a27320 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 1, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0683.g27320 ⟨trivial, trivial, trivial, trivial⟩

theorem a27321 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 1, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0683.g27321 ⟨trivial, a27320, trivial⟩

theorem a27322 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0683.g27322 ⟨trivial, a27321, trivial, trivial, trivial⟩

theorem a27323 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0683.g27323 ⟨a27322, trivial, trivial⟩

theorem a27324 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0683.g27324 ⟨trivial, a27323, trivial⟩

theorem a27325 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0683.g27325 ⟨trivial, a27324, trivial⟩

theorem a27326 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0683.g27326 ⟨trivial, a27325, a27319, trivial⟩

theorem a27327 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0683.g27327 ⟨a27326, a27316, trivial⟩

theorem a27328 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0683.g27328 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27329 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0683.g27329 ⟨a27328, trivial, trivial, trivial⟩

theorem a27330 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0683.g27330 ⟨trivial, trivial, trivial, trivial⟩

theorem a27331 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0683.g27331 ⟨a27330, trivial, a27329, trivial⟩

theorem a27332 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0683.g27332 ⟨trivial, trivial, trivial⟩

theorem a27333 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0683.g27333 ⟨trivial, a27332, trivial⟩

theorem a27334 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0683.g27334 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27335 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0683.g27335 ⟨a27334, a27333, trivial, trivial⟩

theorem a27336 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0683.g27336 ⟨trivial, a27335, trivial⟩

theorem a27337 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0683.g27337 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27338 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0683.g27338 ⟨a27337, a27336, a27331, trivial⟩

theorem a27339 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0683.g27339 ⟨trivial, trivial, trivial⟩

theorem a27340 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0683.g27340 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27341 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0683.g27341 ⟨a27340, trivial, trivial, trivial, trivial⟩

theorem a27342 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0683.g27342 ⟨a27341, a27339, trivial⟩

theorem a27343 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0683.g27343 ⟨trivial, trivial, trivial, trivial⟩

theorem a27344 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0683.g27344 ⟨a27343, trivial, a27342, trivial⟩

theorem a27345 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0683.g27345 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27346 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0683.g27346 ⟨a27345, trivial, trivial, trivial⟩

theorem a27347 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0683.g27347 ⟨trivial, a27346, trivial⟩

theorem a27348 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0683.g27348 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27349 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0683.g27349 ⟨trivial, trivial, trivial⟩

theorem a27350 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0683.g27350 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27351 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0683.g27351 ⟨a27350, a27349, trivial, trivial, a27348, trivial⟩

theorem a27352 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0683.g27352 ⟨a27351, a27347, trivial, trivial, trivial⟩

theorem a27353 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0683.g27353 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27354 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0683.g27354 ⟨a27353, trivial, trivial, trivial, trivial⟩

theorem a27355 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0683.g27355 ⟨trivial, a27354, trivial⟩

theorem a27356 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0683.g27356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27357 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0683.g27357 ⟨a27356, a27355, trivial, trivial, trivial, trivial⟩

theorem a27358 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0683.g27358 ⟨a27357, a27352, trivial⟩

theorem a27359 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0683.g27359 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
