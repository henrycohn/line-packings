module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1004
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1005
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1006
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1007
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0250

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a40160 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1004.g40160 ⟨trivial, a40159, trivial⟩

theorem a40161 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 38 Block1004.g40161 ⟨trivial, a40160, a40156, trivial, trivial, a40153, trivial⟩

theorem a40162 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1004.g40162 ⟨a40161, a40149, a40138, trivial⟩

theorem a40163 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1004.g40163 ⟨trivial, a40162, trivial⟩

theorem a40164 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1004.g40164 ⟨trivial, trivial, trivial, trivial⟩

theorem a40165 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1004.g40165 ⟨trivial, a40164, trivial⟩

theorem a40166 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1004.g40166 ⟨trivial, a40165, trivial, trivial⟩

theorem a40167 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1004.g40167 ⟨a40166, a40163, a40125, trivial⟩

theorem a40168 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1004.g40168 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40169 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1004.g40169 ⟨a40168, trivial, trivial, trivial⟩

theorem a40170 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1004.g40170 ⟨trivial, trivial, a40169, trivial⟩

theorem a40171 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1004.g40171 ⟨trivial, a40170, trivial⟩

theorem a40172 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1004.g40172 ⟨trivial, trivial, trivial, trivial⟩

theorem a40173 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1004.g40173 ⟨trivial, trivial, trivial, trivial⟩

theorem a40174 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1004.g40174 ⟨trivial, trivial, a40173, trivial⟩

theorem a40175 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1004.g40175 ⟨trivial, trivial, trivial, trivial⟩

theorem a40176 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1004.g40176 ⟨trivial, a40175, trivial⟩

theorem a40177 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1004.g40177 ⟨trivial, a40176, trivial, trivial⟩

theorem a40178 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1004.g40178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40179 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1004.g40179 ⟨a40178, a40177, a40174, trivial, trivial, trivial, a40172, trivial⟩

theorem a40180 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1004.g40180 ⟨a40179, a40171, trivial, trivial⟩

theorem a40181 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1004.g40181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40182 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1004.g40182 ⟨a40181, trivial, trivial, trivial⟩

theorem a40183 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1004.g40183 ⟨trivial, a40182, trivial⟩

theorem a40184 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1004.g40184 ⟨trivial, a40183, trivial⟩

theorem a40185 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1004.g40185 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40186 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1004.g40186 ⟨trivial, trivial, trivial⟩

theorem a40187 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 110 Block1004.g40187 ⟨trivial, trivial, a40186, trivial, trivial, trivial, a40185, trivial⟩

theorem a40188 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1004.g40188 ⟨a40187, a40184, trivial, trivial⟩

theorem a40189 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1004.g40189 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40190 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1004.g40190 ⟨a40189, trivial, trivial, trivial⟩

theorem a40191 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1004.g40191 ⟨trivial, a40190, trivial⟩

theorem a40192 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1004.g40192 ⟨trivial, a40191, trivial⟩

theorem a40193 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1004.g40193 ⟨trivial, trivial, trivial⟩

theorem a40194 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1004.g40194 ⟨trivial, trivial, a40193, trivial, trivial, trivial, trivial, trivial⟩

theorem a40195 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1004.g40195 ⟨a40194, a40192, trivial, trivial⟩

theorem a40196 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1004.g40196 ⟨trivial, a40195, trivial⟩

theorem a40197 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1004.g40197 ⟨trivial, a40196, a40188, trivial⟩

theorem a40198 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1004.g40198 ⟨trivial, trivial, trivial, trivial⟩

theorem a40199 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1004.g40199 ⟨trivial, a40198, trivial⟩

theorem a40200 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1005.g40200 ⟨trivial, a40199, trivial, trivial, trivial⟩

theorem a40201 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1005.g40201 ⟨trivial, trivial, trivial, trivial⟩

theorem a40202 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1005.g40202 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40203 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1005.g40203 ⟨trivial, trivial, trivial, trivial⟩

theorem a40204 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1005.g40204 ⟨trivial, a40203, trivial⟩

theorem a40205 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1005.g40205 ⟨trivial, a40204, trivial, trivial, trivial⟩

theorem a40206 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1005.g40206 ⟨trivial, a40205, trivial⟩

theorem a40207 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1005.g40207 ⟨trivial, a40206, a40202, trivial⟩

theorem a40208 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1005.g40208 ⟨trivial, trivial, trivial, trivial⟩

theorem a40209 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1005.g40209 ⟨a40208, trivial⟩

theorem a40210 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1005.g40210 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40211 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1005.g40211 ⟨a40210, a40209, a40207, a40201, trivial, trivial, a40200, trivial⟩

theorem a40212 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1005.g40212 ⟨a40211, a40197, a40180, trivial⟩

theorem a40213 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1005.g40213 ⟨trivial, trivial, trivial, trivial⟩

theorem a40214 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1005.g40214 ⟨trivial, a40213, trivial⟩

theorem a40215 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1005.g40215 ⟨a40214, a40212, trivial⟩

theorem a40216 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1005.g40216 ⟨trivial, trivial, trivial, trivial⟩

theorem a40217 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1005.g40217 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40218 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1005.g40218 ⟨a40217, a40216, trivial, trivial⟩

theorem a40219 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1005.g40219 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40220 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1005.g40220 ⟨trivial, trivial, trivial, trivial⟩

theorem a40221 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1005.g40221 ⟨trivial, a40220, trivial⟩

theorem a40222 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1005.g40222 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40223 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1005.g40223 ⟨a40222, a40221, a40219, a40218, trivial⟩

theorem a40224 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1005.g40224 ⟨trivial, trivial, trivial, trivial⟩

theorem a40225 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1005.g40225 ⟨trivial, trivial, a40224, trivial⟩

theorem a40226 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1005.g40226 ⟨trivial, trivial, a40225, trivial, trivial⟩

theorem a40227 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1005.g40227 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40228 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1005.g40228 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40229 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1005.g40229 ⟨trivial, a40228, trivial⟩

theorem a40230 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1005.g40230 ⟨trivial, a40229, trivial, a40227, trivial⟩

theorem a40231 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1005.g40231 ⟨trivial, trivial, trivial, trivial⟩

theorem a40232 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1005.g40232 ⟨trivial, a40231, trivial⟩

theorem a40233 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1005.g40233 ⟨trivial, a40232, trivial, trivial, trivial⟩

theorem a40234 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1005.g40234 ⟨trivial, trivial, trivial, trivial⟩

theorem a40235 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1005.g40235 ⟨trivial, trivial, trivial, trivial⟩

theorem a40236 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1005.g40236 ⟨trivial, a40235, trivial⟩

theorem a40237 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block1005.g40237 ⟨trivial, a40236, a40234, trivial, trivial⟩

theorem a40238 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1005.g40238 ⟨trivial, a40237, trivial⟩

theorem a40239 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1005.g40239 ⟨trivial, a40238, trivial, a40233, trivial⟩

theorem a40240 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1006.g40240 ⟨trivial, a40239, trivial⟩

theorem a40241 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1006.g40241 ⟨trivial, a40240, a40230, trivial⟩

theorem a40242 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1006.g40242 ⟨trivial, trivial, trivial, trivial⟩

theorem a40243 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1006.g40243 ⟨trivial, a40242, trivial, trivial⟩

theorem a40244 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1006.g40244 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40245 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1006.g40245 ⟨trivial, trivial, trivial, trivial⟩

theorem a40246 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1006.g40246 ⟨trivial, a40245, trivial⟩

theorem a40247 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1006.g40247 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40248 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1006.g40248 ⟨a40247, a40246, a40244, a40243, trivial⟩

theorem a40249 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1006.g40249 ⟨trivial, a40248, trivial⟩

theorem a40250 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1006.g40250 ⟨trivial, trivial, trivial⟩

theorem a40251 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1006.g40251 ⟨trivial, a40250, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40252 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1006.g40252 ⟨a40251, a40249, a40241, a40226, trivial, trivial, a40223, trivial⟩

theorem a40253 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1006.g40253 ⟨a40252, a40215, a40167, a40111, trivial⟩

theorem a40254 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1006.g40254 ⟨trivial, trivial, trivial, trivial⟩

theorem a40255 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1006.g40255 ⟨trivial, trivial, trivial, trivial⟩

theorem a40256 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1006.g40256 ⟨trivial, trivial, trivial, trivial⟩

theorem a40257 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1006.g40257 ⟨a40256, trivial⟩

theorem a40258 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 8 Block1006.g40258 ⟨trivial, a40257, a40255, a40254, trivial⟩

theorem a40259 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1006.g40259 ⟨trivial, a40258, trivial⟩

theorem a40260 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1006.g40260 ⟨a40259, a40253, trivial⟩

theorem a40261 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1006.g40261 ⟨trivial, trivial, trivial, trivial⟩

theorem a40262 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1006.g40262 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40263 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1006.g40263 ⟨trivial, trivial, a40262, trivial, trivial⟩

theorem a40264 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1006.g40264 ⟨trivial, a40263, a40261, trivial⟩

theorem a40265 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1006.g40265 ⟨trivial, trivial, trivial, trivial⟩

theorem a40266 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1006.g40266 ⟨trivial, a40265, trivial⟩

theorem a40267 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1006.g40267 ⟨trivial, a40266, trivial, trivial, trivial⟩

theorem a40268 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1006.g40268 ⟨trivial, trivial, trivial, trivial⟩

theorem a40269 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1006.g40269 ⟨trivial, a40268, trivial⟩

theorem a40270 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 21 Block1006.g40270 ⟨trivial, a40269, trivial, a40267, trivial, trivial⟩

theorem a40271 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1006.g40271 ⟨trivial, trivial, trivial, trivial⟩

theorem a40272 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1006.g40272 ⟨trivial, trivial, trivial, trivial⟩

theorem a40273 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1006.g40273 ⟨trivial, a40272, trivial, trivial⟩

theorem a40274 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1006.g40274 ⟨trivial, a40273, trivial⟩

theorem a40275 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1006.g40275 ⟨trivial, a40274, trivial, a40271, trivial⟩

theorem a40276 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1006.g40276 ⟨trivial, trivial, trivial, trivial⟩

theorem a40277 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1006.g40277 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40278 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1006.g40278 ⟨trivial, trivial, a40277, trivial, trivial⟩

theorem a40279 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1006.g40279 ⟨trivial, a40278, a40276, trivial⟩

theorem a40280 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1007.g40280 ⟨trivial, a40279, trivial⟩

theorem a40281 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1007.g40281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40282 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1007.g40282 ⟨a40281, a40280, a40275, a40270, a40264, trivial⟩

theorem a40283 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1007.g40283 ⟨trivial, trivial, trivial, trivial⟩

theorem a40284 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1007.g40284 ⟨trivial, trivial, trivial, trivial⟩

theorem a40285 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1007.g40285 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40286 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1007.g40286 ⟨trivial, trivial, trivial, trivial⟩

theorem a40287 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1007.g40287 ⟨trivial, a40286, trivial⟩

theorem a40288 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 8 Block1007.g40288 ⟨trivial, a40287, a40285, a40284, trivial⟩

theorem a40289 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1007.g40289 ⟨trivial, trivial, trivial⟩

theorem a40290 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1007.g40290 ⟨trivial, a40289, trivial, trivial, trivial⟩

theorem a40291 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1007.g40291 ⟨trivial, trivial, trivial, trivial⟩

theorem a40292 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1007.g40292 ⟨trivial, trivial, a40291, trivial⟩

theorem a40293 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1007.g40293 ⟨trivial, trivial, trivial, trivial⟩

theorem a40294 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1007.g40294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40295 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1007.g40295 ⟨a40294, a40293, trivial, trivial⟩

theorem a40296 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1007.g40296 ⟨trivial, trivial, trivial, trivial⟩

theorem a40297 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1007.g40297 ⟨trivial, trivial, a40296, trivial, trivial⟩

theorem a40298 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1007.g40298 ⟨trivial, trivial, trivial, trivial⟩

theorem a40299 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1007.g40299 ⟨trivial, a40298, trivial⟩

theorem a40300 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1007.g40300 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40301 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1007.g40301 ⟨a40300, a40299, a40297, a40295, trivial⟩

theorem a40302 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1007.g40302 ⟨trivial, a40301, trivial⟩

theorem a40303 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1007.g40303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40304 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1007.g40304 ⟨a40303, a40302, a40292, a40290, a40288, trivial⟩

theorem a40305 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1007.g40305 ⟨trivial, a40304, trivial⟩

theorem a40306 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1007.g40306 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40307 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1007.g40307 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40308 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1007.g40308 ⟨a40307, trivial⟩

theorem a40309 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 254 Block1007.g40309 ⟨a40308, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a40306, trivial⟩

theorem a40310 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block1007.g40310 ⟨a40309, a40305, a40283, trivial, trivial, trivial, trivial, a40282, trivial⟩

theorem a40311 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1007.g40311 ⟨a40310, a40260, a40064, a40054, a40053, trivial⟩

theorem a40312 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1007.g40312 ⟨a40311, trivial⟩

theorem a40313 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1007.g40313 ⟨trivial, trivial, trivial, trivial⟩

theorem a40314 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1007.g40314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40315 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1007.g40315 ⟨a40314, a40313, trivial, trivial⟩

theorem a40316 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1007.g40316 ⟨trivial, trivial, trivial, trivial⟩

theorem a40317 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1007.g40317 ⟨trivial, a40316, trivial⟩

theorem a40318 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1007.g40318 ⟨trivial, a40317, trivial⟩

theorem a40319 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1007.g40319 ⟨trivial, a40318, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
