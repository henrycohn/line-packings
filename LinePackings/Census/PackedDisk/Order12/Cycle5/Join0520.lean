module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2080
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2081
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2082
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2083
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0519

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a83200 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2080.g83200 ⟨trivial, a83199, trivial⟩

theorem a83201 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2080.g83201 ⟨trivial, a83200, trivial, trivial, trivial⟩

theorem a83202 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2080.g83202 ⟨a83201, trivial⟩

theorem a83203 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2080.g83203 ⟨trivial, a83202, trivial, trivial, trivial, trivial⟩

theorem a83204 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2080.g83204 ⟨a83203, trivial, trivial, trivial⟩

theorem a83205 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2080.g83205 ⟨a83204, a83198, trivial⟩

theorem a83206 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2080.g83206 ⟨trivial, a83205, trivial⟩

theorem a83207 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2080.g83207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83208 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2080.g83208 ⟨a83207, trivial, trivial, trivial, trivial⟩

theorem a83209 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2080.g83209 ⟨a83208, a83206, trivial⟩

theorem a83210 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2080.g83210 ⟨trivial, trivial, trivial, trivial⟩

theorem a83211 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2080.g83211 ⟨trivial, a83210, trivial⟩

theorem a83212 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2080.g83212 ⟨trivial, a83211, trivial, trivial, trivial, trivial⟩

theorem a83213 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2080.g83213 ⟨a83212, trivial, trivial⟩

theorem a83214 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2080.g83214 ⟨trivial, a83213, trivial⟩

theorem a83215 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2080.g83215 ⟨trivial, a83214, trivial⟩

theorem a83216 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2080.g83216 ⟨trivial, trivial, a83215, trivial⟩

theorem a83217 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2080.g83217 ⟨trivial, trivial, trivial⟩

theorem a83218 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2080.g83218 ⟨trivial, a83217, trivial⟩

theorem a83219 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2080.g83219 ⟨trivial, a83218, trivial⟩

theorem a83220 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2080.g83220 ⟨trivial, a83219, trivial⟩

theorem a83221 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2080.g83221 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83222 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2080.g83222 ⟨a83221, a83220, trivial, trivial, a83216, trivial⟩

theorem a83223 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2080.g83223 ⟨a83222, a83209, trivial⟩

theorem a83224 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2080.g83224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83225 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2080.g83225 ⟨a83224, trivial, trivial, trivial, trivial⟩

theorem a83226 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2080.g83226 ⟨a83225, trivial⟩

theorem a83227 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2080.g83227 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83228 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2080.g83228 ⟨a83227, trivial⟩

theorem a83229 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2080.g83229 ⟨a83228, a83226, trivial, trivial, trivial⟩

theorem a83230 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2080.g83230 ⟨a83229, trivial, trivial⟩

theorem a83231 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2080.g83231 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83232 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2080.g83232 ⟨a83231, trivial⟩

theorem a83233 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2080.g83233 ⟨trivial, a83232, trivial, trivial, trivial, trivial⟩

theorem a83234 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2080.g83234 ⟨a83233, trivial, trivial, trivial⟩

theorem a83235 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2080.g83235 ⟨a83234, a83230, trivial⟩

theorem a83236 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2080.g83236 ⟨trivial, trivial, trivial, trivial⟩

theorem a83237 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2080.g83237 ⟨trivial, a83236, trivial⟩

theorem a83238 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2080.g83238 ⟨trivial, a83237, trivial, trivial, trivial, trivial, trivial⟩

theorem a83239 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2080.g83239 ⟨a83238, trivial, trivial, trivial⟩

theorem a83240 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2081.g83240 ⟨a83239, a83235, trivial⟩

theorem a83241 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2081.g83241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83242 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2081.g83242 ⟨a83241, trivial, trivial, trivial, trivial⟩

theorem a83243 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2081.g83243 ⟨a83242, a83240, trivial⟩

theorem a83244 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2081.g83244 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83245 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2081.g83245 ⟨a83244, trivial, trivial⟩

theorem a83246 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2081.g83246 ⟨trivial, a83245, trivial⟩

theorem a83247 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2081.g83247 ⟨trivial, a83246, trivial⟩

theorem a83248 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2081.g83248 ⟨trivial, trivial, a83247, trivial⟩

theorem a83249 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2081.g83249 ⟨trivial, trivial, trivial⟩

theorem a83250 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2081.g83250 ⟨trivial, a83249, trivial⟩

theorem a83251 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2081.g83251 ⟨trivial, a83250, trivial⟩

theorem a83252 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2081.g83252 ⟨trivial, trivial, trivial, trivial⟩

theorem a83253 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2081.g83253 ⟨trivial, a83252, trivial⟩

theorem a83254 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2081.g83254 ⟨trivial, a83253, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83255 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2081.g83255 ⟨a83254, a83251, trivial, trivial, a83248, trivial⟩

theorem a83256 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2081.g83256 ⟨a83255, a83243, trivial⟩

theorem a83257 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2081.g83257 ⟨trivial, a83256, trivial⟩

theorem a83258 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2081.g83258 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83259 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2081.g83259 ⟨a83258, trivial⟩

theorem a83260 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2081.g83260 ⟨trivial, a83259, trivial, trivial, trivial, trivial⟩

theorem a83261 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2081.g83261 ⟨a83260, trivial, trivial⟩

theorem a83262 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2081.g83262 ⟨trivial, a83261, trivial⟩

theorem a83263 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2081.g83263 ⟨trivial, a83262, trivial⟩

theorem a83264 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2081.g83264 ⟨trivial, a83263, trivial⟩

theorem a83265 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2081.g83265 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83266 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2081.g83266 ⟨a83265, trivial, trivial⟩

theorem a83267 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2081.g83267 ⟨trivial, a83266, trivial⟩

theorem a83268 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2081.g83268 ⟨trivial, a83267, trivial⟩

theorem a83269 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2081.g83269 ⟨trivial, a83268, trivial⟩

theorem a83270 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2081.g83270 ⟨trivial, a83269, trivial⟩

theorem a83271 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2081.g83271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83272 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2081.g83272 ⟨a83271, a83270, a83264, trivial⟩

theorem a83273 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2081.g83273 ⟨trivial, trivial, trivial, trivial⟩

theorem a83274 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2081.g83274 ⟨trivial, trivial, trivial, trivial⟩

theorem a83275 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2081.g83275 ⟨trivial, a83274, trivial⟩

theorem a83276 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2081.g83276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83277 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2081.g83277 ⟨a83276, a83275, a83273, trivial⟩

theorem a83278 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2081.g83278 ⟨a83277, trivial⟩

theorem a83279 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2081.g83279 ⟨trivial, a83278, trivial, trivial⟩

theorem a83280 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2082.g83280 ⟨trivial, a83279, trivial⟩

theorem a83281 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2082.g83281 ⟨trivial, trivial, trivial⟩

theorem a83282 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2082.g83282 ⟨trivial, a83281, trivial⟩

theorem a83283 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2082.g83283 ⟨trivial, a83282, trivial, trivial⟩

theorem a83284 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2082.g83284 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83285 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2082.g83285 ⟨a83284, trivial, trivial, trivial⟩

theorem a83286 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2082.g83286 ⟨trivial, a83285, trivial⟩

theorem a83287 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2082.g83287 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83288 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2082.g83288 ⟨a83287, a83286, trivial⟩

theorem a83289 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2082.g83289 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83290 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2082.g83290 ⟨a83289, a83288, trivial⟩

theorem a83291 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2082.g83291 ⟨trivial, trivial, trivial, trivial⟩

theorem a83292 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2082.g83292 ⟨trivial, a83291, trivial⟩

theorem a83293 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2082.g83293 ⟨trivial, a83292, trivial⟩

theorem a83294 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2082.g83294 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83295 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2082.g83295 ⟨a83294, a83293, trivial⟩

theorem a83296 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2082.g83296 ⟨trivial, a83295, trivial⟩

theorem a83297 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2082.g83297 ⟨trivial, trivial, trivial, trivial⟩

theorem a83298 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2082.g83298 ⟨trivial, trivial, trivial, trivial⟩

theorem a83299 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2082.g83299 ⟨trivial, a83298, trivial⟩

theorem a83300 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2082.g83300 ⟨trivial, a83299, trivial, trivial, trivial, a83297, trivial⟩

theorem a83301 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2082.g83301 ⟨a83300, a83296, a83290, trivial⟩

theorem a83302 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2082.g83302 ⟨trivial, a83301, trivial⟩

theorem a83303 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2082.g83303 ⟨trivial, trivial, trivial, trivial⟩

theorem a83304 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2082.g83304 ⟨trivial, a83303, trivial⟩

theorem a83305 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2082.g83305 ⟨trivial, a83304, trivial, trivial, trivial⟩

theorem a83306 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 7, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2082.g83306 ⟨trivial, trivial, trivial, trivial⟩

theorem a83307 : GoodAt (mkPar 12 5) tab12 [1, 4, 7, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2082.g83307 ⟨a83306, trivial⟩

theorem a83308 : GoodAt (mkPar 12 5) tab12 [4, 7, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2082.g83308 ⟨trivial, a83307, trivial, trivial⟩

theorem a83309 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2082.g83309 ⟨trivial, trivial, trivial, trivial⟩

theorem a83310 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2082.g83310 ⟨trivial, trivial, trivial, trivial⟩

theorem a83311 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2082.g83311 ⟨trivial, a83310, trivial⟩

theorem a83312 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2082.g83312 ⟨trivial, a83311, trivial, a83309, trivial⟩

theorem a83313 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2082.g83313 ⟨trivial, a83312, trivial⟩

theorem a83314 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2082.g83314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83315 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2082.g83315 ⟨a83314, a83313, trivial, a83308, trivial, trivial, trivial, a83305, trivial⟩

theorem a83316 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2082.g83316 ⟨a83315, a83302, trivial, a83283, a83280, trivial, trivial, a83272, trivial⟩

theorem a83317 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2082.g83317 ⟨a83316, a83257, trivial, trivial, a83223, trivial⟩

theorem a83318 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2082.g83318 ⟨a83317, trivial, trivial⟩

theorem a83319 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2082.g83319 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83320 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2083.g83320 ⟨a83319, trivial, trivial, trivial⟩

theorem a83321 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2083.g83321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83322 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2083.g83322 ⟨a83321, trivial, trivial, trivial⟩

theorem a83323 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2083.g83323 ⟨a83322, trivial, trivial⟩

theorem a83324 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2083.g83324 ⟨trivial, a83323, trivial⟩

theorem a83325 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2083.g83325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83326 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2083.g83326 ⟨a83325, trivial, trivial, trivial, trivial, trivial⟩

theorem a83327 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2083.g83327 ⟨a83326, a83324, trivial⟩

theorem a83328 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2083.g83328 ⟨trivial, a83327, trivial⟩

theorem a83329 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2083.g83329 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83330 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2083.g83330 ⟨trivial, trivial, trivial, trivial⟩

theorem a83331 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2083.g83331 ⟨trivial, a83330, trivial⟩

theorem a83332 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2083.g83332 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83333 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block2083.g83333 ⟨a83332, a83331, trivial, trivial, trivial, trivial, trivial, trivial, a83329, trivial⟩

theorem a83334 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2083.g83334 ⟨a83333, a83328, trivial, trivial, a83320, trivial⟩

theorem a83335 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2083.g83335 ⟨a83334, trivial, trivial⟩

theorem a83336 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2083.g83336 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83337 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2083.g83337 ⟨a83336, trivial, trivial⟩

theorem a83338 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2083.g83338 ⟨trivial, a83337, trivial⟩

theorem a83339 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2083.g83339 ⟨a83338, a83335, trivial⟩

theorem a83340 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2083.g83340 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83341 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2083.g83341 ⟨a83340, trivial⟩

theorem a83342 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2083.g83342 ⟨a83341, trivial, trivial, trivial⟩

theorem a83343 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2083.g83343 ⟨a83342, trivial, trivial⟩

theorem a83344 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2083.g83344 ⟨trivial, a83343, trivial⟩

theorem a83345 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2083.g83345 ⟨trivial, a83344, trivial⟩

theorem a83346 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2083.g83346 ⟨trivial, a83345, trivial⟩

theorem a83347 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2083.g83347 ⟨trivial, trivial, trivial⟩

theorem a83348 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2083.g83348 ⟨trivial, a83347, trivial⟩

theorem a83349 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2083.g83349 ⟨trivial, trivial, a83348, trivial⟩

theorem a83350 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2083.g83350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83351 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2083.g83351 ⟨a83350, trivial, trivial, trivial, a83349, trivial⟩

theorem a83352 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2083.g83352 ⟨a83351, a83346, trivial⟩

theorem a83353 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2083.g83353 ⟨trivial, a83352, trivial⟩

theorem a83354 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2083.g83354 ⟨trivial, trivial, trivial, trivial⟩

theorem a83355 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2083.g83355 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83356 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2083.g83356 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83357 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2083.g83357 ⟨a83356, trivial, trivial⟩

theorem a83358 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2083.g83358 ⟨trivial, a83357, trivial⟩

theorem a83359 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2083.g83359 ⟨trivial, a83358, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
