module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1204
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1205
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1206
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1207
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0300

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a48160 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1204.g48160 ⟨trivial, a48159, trivial⟩

theorem a48161 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1204.g48161 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48162 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1204.g48162 ⟨trivial, a48161, trivial⟩

theorem a48163 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1204.g48163 ⟨trivial, a48162, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48164 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1204.g48164 ⟨a48163, a48160, trivial, trivial, trivial⟩

theorem a48165 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1204.g48165 ⟨a48164, trivial, trivial⟩

theorem a48166 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1204.g48166 ⟨trivial, a48165, trivial⟩

theorem a48167 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1204.g48167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48168 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1204.g48168 ⟨a48167, trivial, trivial⟩

theorem a48169 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1204.g48169 ⟨trivial, trivial, a48168, trivial⟩

theorem a48170 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1204.g48170 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48171 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1204.g48171 ⟨a48170, trivial, trivial, trivial⟩

theorem a48172 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1204.g48172 ⟨trivial, a48171, trivial⟩

theorem a48173 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1204.g48173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48174 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1204.g48174 ⟨a48173, a48172, trivial, trivial⟩

theorem a48175 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1204.g48175 ⟨trivial, a48174, trivial⟩

theorem a48176 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1204.g48176 ⟨trivial, a48175, trivial⟩

theorem a48177 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1204.g48177 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48178 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1204.g48178 ⟨trivial, trivial, a48177, trivial⟩

theorem a48179 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1204.g48179 ⟨trivial, a48178, trivial⟩

theorem a48180 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1204.g48180 ⟨trivial, a48179, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48181 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1204.g48181 ⟨a48180, a48176, trivial, trivial, a48169, trivial⟩

theorem a48182 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1204.g48182 ⟨a48181, a48166, trivial⟩

theorem a48183 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1204.g48183 ⟨trivial, a48182, trivial⟩

theorem a48184 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1204.g48184 ⟨trivial, trivial, trivial, trivial⟩

theorem a48185 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1204.g48185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48186 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1204.g48186 ⟨a48185, trivial, trivial⟩

theorem a48187 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1204.g48187 ⟨trivial, trivial, a48186, trivial⟩

theorem a48188 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1204.g48188 ⟨trivial, a48187, trivial⟩

theorem a48189 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1204.g48189 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48190 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1204.g48190 ⟨trivial, a48189, trivial⟩

theorem a48191 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1204.g48191 ⟨trivial, a48190, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48192 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1204.g48192 ⟨a48191, a48188, trivial, a48184, trivial⟩

theorem a48193 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1204.g48193 ⟨trivial, trivial, trivial, trivial⟩

theorem a48194 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1204.g48194 ⟨trivial, a48193, trivial⟩

theorem a48195 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1204.g48195 ⟨trivial, a48194, trivial, trivial⟩

theorem a48196 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1204.g48196 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48197 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1204.g48197 ⟨a48196, trivial, trivial⟩

theorem a48198 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1204.g48198 ⟨trivial, a48197, trivial⟩

theorem a48199 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1204.g48199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48200 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1205.g48200 ⟨a48199, trivial, trivial⟩

theorem a48201 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1205.g48201 ⟨trivial, a48200, trivial⟩

theorem a48202 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1205.g48202 ⟨trivial, a48201, trivial⟩

theorem a48203 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1205.g48203 ⟨trivial, trivial, trivial, trivial⟩

theorem a48204 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1205.g48204 ⟨trivial, trivial, a48203, trivial⟩

theorem a48205 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1205.g48205 ⟨trivial, a48204, trivial⟩

theorem a48206 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1205.g48206 ⟨trivial, a48205, trivial, trivial, trivial, trivial, trivial⟩

theorem a48207 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1205.g48207 ⟨a48206, a48202, a48198, trivial⟩

theorem a48208 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1205.g48208 ⟨trivial, a48207, trivial⟩

theorem a48209 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1205.g48209 ⟨trivial, trivial, trivial, trivial⟩

theorem a48210 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1205.g48210 ⟨a48209, trivial⟩

theorem a48211 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1205.g48211 ⟨trivial, a48210, trivial, trivial⟩

theorem a48212 : GoodAt (mkPar 12 5) tab12 [4, 7, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1205.g48212 ⟨trivial, trivial, a48211, trivial⟩

theorem a48213 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1205.g48213 ⟨trivial, trivial, trivial, trivial⟩

theorem a48214 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1205.g48214 ⟨trivial, trivial, a48213, trivial⟩

theorem a48215 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1205.g48215 ⟨trivial, a48214, trivial⟩

theorem a48216 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1205.g48216 ⟨trivial, a48215, trivial, trivial, trivial⟩

theorem a48217 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1205.g48217 ⟨trivial, a48216, trivial⟩

theorem a48218 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 367 Block1205.g48218 ⟨trivial, a48217, trivial, trivial, a48212, trivial, trivial, trivial, trivial, trivial⟩

theorem a48219 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1205.g48219 ⟨a48218, a48208, trivial, a48195, trivial, trivial, trivial, a48192, trivial⟩

theorem a48220 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1205.g48220 ⟨a48219, a48183, trivial, trivial, a48156, trivial⟩

theorem a48221 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1205.g48221 ⟨a48220, a48133, trivial⟩

theorem a48222 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1205.g48222 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48223 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1205.g48223 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48224 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1205.g48224 ⟨trivial, a48223, trivial⟩

theorem a48225 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1205.g48225 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48226 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1205.g48226 ⟨trivial, trivial, trivial, trivial, trivial, a48225, trivial⟩

theorem a48227 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1205.g48227 ⟨a48226, a48224, a48222, trivial⟩

theorem a48228 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1205.g48228 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48229 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1205.g48229 ⟨trivial, trivial, trivial, trivial, a48228, trivial⟩

theorem a48230 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1205.g48230 ⟨a48229, a48227, trivial⟩

theorem a48231 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1205.g48231 ⟨a48230, trivial⟩

theorem a48232 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1205.g48232 ⟨trivial, trivial, trivial, trivial⟩

theorem a48233 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1205.g48233 ⟨trivial, a48232, trivial⟩

theorem a48234 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1205.g48234 ⟨a48233, trivial⟩

theorem a48235 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1205.g48235 ⟨a48234, a48231, trivial, trivial, trivial⟩

theorem a48236 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1205.g48236 ⟨a48235, trivial, trivial⟩

theorem a48237 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1205.g48237 ⟨a48236, trivial⟩

theorem a48238 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1205.g48238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48239 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1205.g48239 ⟨a48238, trivial, trivial⟩

theorem a48240 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1206.g48240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48241 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1206.g48241 ⟨a48240, trivial, trivial⟩

theorem a48242 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1206.g48242 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48243 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1206.g48243 ⟨a48242, a48241, trivial⟩

theorem a48244 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1206.g48244 ⟨trivial, a48243, trivial⟩

theorem a48245 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1206.g48245 ⟨trivial, trivial, trivial, trivial⟩

theorem a48246 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1206.g48246 ⟨trivial, a48245, trivial⟩

theorem a48247 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1206.g48247 ⟨trivial, a48246, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48248 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1206.g48248 ⟨a48247, a48244, trivial, trivial⟩

theorem a48249 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1206.g48249 ⟨trivial, a48248, trivial⟩

theorem a48250 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1206.g48250 ⟨trivial, trivial, trivial, trivial⟩

theorem a48251 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1206.g48251 ⟨trivial, trivial, a48250, trivial⟩

theorem a48252 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1206.g48252 ⟨trivial, a48251, trivial⟩

theorem a48253 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1206.g48253 ⟨trivial, a48252, trivial, trivial, trivial⟩

theorem a48254 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1206.g48254 ⟨a48253, trivial⟩

theorem a48255 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1206.g48255 ⟨trivial, a48254, trivial, trivial, trivial, trivial, trivial⟩

theorem a48256 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1206.g48256 ⟨a48255, a48249, trivial, trivial, a48239, trivial⟩

theorem a48257 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1206.g48257 ⟨a48256, trivial, trivial⟩

theorem a48258 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1206.g48258 ⟨a48257, a48237, trivial⟩

theorem a48259 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1206.g48259 ⟨trivial, trivial, trivial, trivial⟩

theorem a48260 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1206.g48260 ⟨trivial, a48259, trivial⟩

theorem a48261 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1206.g48261 ⟨trivial, a48260, trivial⟩

theorem a48262 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1206.g48262 ⟨trivial, a48261, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48263 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1206.g48263 ⟨a48262, trivial, trivial, trivial, trivial, trivial⟩

theorem a48264 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1206.g48264 ⟨a48263, trivial, trivial⟩

theorem a48265 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1206.g48265 ⟨trivial, trivial, trivial, trivial⟩

theorem a48266 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1206.g48266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48267 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1206.g48267 ⟨a48266, trivial, trivial, trivial, a48265, trivial⟩

theorem a48268 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1206.g48268 ⟨a48267, a48264, trivial⟩

theorem a48269 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1206.g48269 ⟨trivial, trivial, trivial⟩

theorem a48270 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1206.g48270 ⟨trivial, trivial, trivial⟩

theorem a48271 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1206.g48271 ⟨trivial, a48270, trivial⟩

theorem a48272 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1206.g48272 ⟨trivial, trivial, trivial, trivial⟩

theorem a48273 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1206.g48273 ⟨trivial, a48272, trivial⟩

theorem a48274 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1206.g48274 ⟨trivial, a48273, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48275 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1206.g48275 ⟨a48274, a48271, trivial, trivial, trivial, a48269, trivial⟩

theorem a48276 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1206.g48276 ⟨a48275, trivial, trivial⟩

theorem a48277 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1206.g48277 ⟨trivial, trivial, trivial⟩

theorem a48278 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1206.g48278 ⟨trivial, a48277, trivial⟩

theorem a48279 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1206.g48279 ⟨trivial, a48278, trivial, trivial⟩

theorem a48280 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1207.g48280 ⟨trivial, trivial, trivial⟩

theorem a48281 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1207.g48281 ⟨trivial, a48280, trivial⟩

theorem a48282 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1207.g48282 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48283 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1207.g48283 ⟨a48282, a48281, trivial, trivial⟩

theorem a48284 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1207.g48284 ⟨trivial, a48283, trivial⟩

theorem a48285 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1207.g48285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48286 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1207.g48286 ⟨a48285, a48284, trivial, trivial, a48279, trivial⟩

theorem a48287 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1207.g48287 ⟨a48286, a48276, trivial⟩

theorem a48288 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1207.g48288 ⟨trivial, a48287, trivial⟩

theorem a48289 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1207.g48289 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48290 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1207.g48290 ⟨a48289, trivial, trivial⟩

theorem a48291 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1207.g48291 ⟨trivial, trivial, a48290, trivial⟩

theorem a48292 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1207.g48292 ⟨trivial, trivial, trivial⟩

theorem a48293 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1207.g48293 ⟨trivial, a48292, trivial⟩

theorem a48294 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1207.g48294 ⟨trivial, a48293, trivial⟩

theorem a48295 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1207.g48295 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48296 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1207.g48296 ⟨a48295, a48294, trivial, trivial⟩

theorem a48297 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1207.g48297 ⟨trivial, trivial, trivial⟩

theorem a48298 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1207.g48298 ⟨trivial, a48297, trivial⟩

theorem a48299 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1207.g48299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48300 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1207.g48300 ⟨a48299, a48298, trivial, trivial⟩

theorem a48301 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1207.g48301 ⟨trivial, a48300, trivial⟩

theorem a48302 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1207.g48302 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48303 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1207.g48303 ⟨a48302, a48301, a48296, trivial⟩

theorem a48304 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1207.g48304 ⟨trivial, a48303, trivial⟩

theorem a48305 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1207.g48305 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48306 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1207.g48306 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48307 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1207.g48307 ⟨trivial, a48306, trivial⟩

theorem a48308 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1207.g48308 ⟨trivial, a48307, trivial, a48305, trivial⟩

theorem a48309 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1207.g48309 ⟨trivial, a48308, trivial⟩

theorem a48310 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1207.g48310 ⟨trivial, a48309, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48311 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1207.g48311 ⟨a48310, a48304, trivial, trivial, trivial, a48291, trivial⟩

theorem a48312 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1207.g48312 ⟨a48311, a48288, trivial, trivial, a48268, trivial⟩

theorem a48313 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1207.g48313 ⟨a48312, a48258, trivial⟩

theorem a48314 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1207.g48314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48315 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1207.g48315 ⟨a48314, trivial, trivial, trivial⟩

theorem a48316 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1207.g48316 ⟨a48315, trivial, trivial⟩

theorem a48317 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1207.g48317 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48318 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1207.g48318 ⟨a48317, a48316, trivial⟩

theorem a48319 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1207.g48319 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
