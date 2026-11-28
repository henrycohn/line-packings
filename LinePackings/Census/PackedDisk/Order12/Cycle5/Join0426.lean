module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1704
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1705
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1706
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1707
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0420
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0421
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0422
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0423
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0424
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0425

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a68160 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1704.g68160 ⟨trivial, a68159, trivial⟩

theorem a68161 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1704.g68161 ⟨trivial, a68160, trivial⟩

theorem a68162 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1704.g68162 ⟨trivial, a68161, trivial, trivial⟩

theorem a68163 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1704.g68163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68164 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1704.g68164 ⟨a68163, a68162, trivial, trivial⟩

theorem a68165 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1704.g68165 ⟨trivial, trivial, trivial⟩

theorem a68166 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1704.g68166 ⟨trivial, a68165, trivial⟩

theorem a68167 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1704.g68167 ⟨trivial, a68166, trivial⟩

theorem a68168 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1704.g68168 ⟨trivial, a68167, trivial⟩

theorem a68169 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1704.g68169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68170 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1704.g68170 ⟨a68169, a68168, trivial, trivial⟩

theorem a68171 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1704.g68171 ⟨trivial, a68170, trivial⟩

theorem a68172 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1704.g68172 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68173 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1704.g68173 ⟨a68172, a68171, a68164, trivial⟩

theorem a68174 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1704.g68174 ⟨trivial, a68173, trivial⟩

theorem a68175 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1704.g68175 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68176 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1704.g68176 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68177 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1704.g68177 ⟨trivial, a68176, trivial⟩

theorem a68178 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1704.g68178 ⟨trivial, a68177, trivial, trivial, trivial⟩

theorem a68179 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1704.g68179 ⟨trivial, a68178, trivial⟩

theorem a68180 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1704.g68180 ⟨trivial, a68179, trivial, trivial, trivial, trivial, a68175, trivial⟩

theorem a68181 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1704.g68181 ⟨a68180, a68174, trivial, a68158, trivial⟩

theorem a68182 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1704.g68182 ⟨trivial, trivial, trivial⟩

theorem a68183 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1704.g68183 ⟨a68182, a68181, trivial⟩

theorem a68184 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1704.g68184 ⟨trivial, trivial, trivial, trivial⟩

theorem a68185 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1704.g68185 ⟨trivial, a68184, trivial, trivial⟩

theorem a68186 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1704.g68186 ⟨trivial, a68185, trivial⟩

theorem a68187 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1704.g68187 ⟨trivial, a68186, trivial, trivial, trivial, trivial⟩

theorem a68188 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1704.g68188 ⟨trivial, trivial, trivial, trivial⟩

theorem a68189 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1704.g68189 ⟨trivial, a68188, trivial⟩

theorem a68190 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1704.g68190 ⟨trivial, a68189, trivial, trivial, trivial, trivial⟩

theorem a68191 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1704.g68191 ⟨trivial, a68190, trivial⟩

theorem a68192 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1704.g68192 ⟨trivial, a68191, trivial, trivial, trivial, a68187, trivial⟩

theorem a68193 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 3, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1704.g68193 ⟨trivial, trivial, trivial, trivial⟩

theorem a68194 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 3, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1704.g68194 ⟨trivial, a68193, trivial⟩

theorem a68195 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1704.g68195 ⟨trivial, a68194, trivial, trivial⟩

theorem a68196 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1704.g68196 ⟨trivial, a68195, trivial, trivial, trivial, trivial⟩

theorem a68197 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1704.g68197 ⟨trivial, a68196, trivial⟩

theorem a68198 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1704.g68198 ⟨trivial, a68197, trivial, trivial, trivial, trivial⟩

theorem a68199 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1704.g68199 ⟨trivial, trivial, trivial, trivial⟩

theorem a68200 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1705.g68200 ⟨trivial, a68199, trivial, trivial, trivial, trivial⟩

theorem a68201 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1705.g68201 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68202 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1705.g68202 ⟨trivial, a68201, trivial⟩

theorem a68203 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1705.g68203 ⟨trivial, a68202, trivial, trivial⟩

theorem a68204 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1705.g68204 ⟨trivial, trivial, trivial, trivial⟩

theorem a68205 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1705.g68205 ⟨trivial, a68204, trivial, trivial, trivial, trivial⟩

theorem a68206 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1705.g68206 ⟨trivial, a68205, trivial⟩

theorem a68207 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 18 Block1705.g68207 ⟨trivial, a68206, a68203, trivial, a68200, trivial⟩

theorem a68208 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1705.g68208 ⟨trivial, a68207, trivial⟩

theorem a68209 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1705.g68209 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68210 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1705.g68210 ⟨a68209, a68208, trivial, a68198, trivial⟩

theorem a68211 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1705.g68211 ⟨a68210, trivial⟩

theorem a68212 : GoodAt (mkPar 12 5) tab12 [5, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1705.g68212 ⟨trivial, a68211, trivial⟩

theorem a68213 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1705.g68213 ⟨trivial, trivial, trivial, trivial⟩

theorem a68214 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1705.g68214 ⟨trivial, a68213, trivial, trivial, trivial⟩

theorem a68215 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1705.g68215 ⟨trivial, a68214, trivial⟩

theorem a68216 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1705.g68216 ⟨trivial, a68215, trivial, trivial, trivial⟩

theorem a68217 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1705.g68217 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68218 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1705.g68218 ⟨trivial, trivial, trivial, trivial⟩

theorem a68219 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1705.g68219 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68220 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1705.g68220 ⟨trivial, a68219, trivial⟩

theorem a68221 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block1705.g68221 ⟨trivial, a68220, a68218, a68217, trivial⟩

theorem a68222 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1705.g68222 ⟨trivial, a68221, trivial⟩

theorem a68223 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1705.g68223 ⟨trivial, a68222, trivial, trivial, a68216, trivial⟩

theorem a68224 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1705.g68224 ⟨trivial, a68223, trivial⟩

theorem a68225 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1705.g68225 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68226 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1705.g68226 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68227 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1705.g68227 ⟨a68226, trivial⟩

theorem a68228 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block1705.g68228 ⟨a68227, trivial, trivial, trivial, trivial, trivial, a68225, trivial⟩

theorem a68229 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1705.g68229 ⟨a68228, a68224, a68212, trivial, trivial, trivial, trivial, a68192, trivial⟩

theorem a68230 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1705.g68230 ⟨a68229, a68183, a68144, trivial, trivial, trivial, trivial, a68080, trivial⟩

theorem a68231 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1705.g68231 ⟨a68230, a68049, a67968, a67858, trivial, trivial, a67851, trivial⟩

theorem a68232 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block1705.g68232 ⟨a68231, a67715, a67523, trivial, a67517, trivial⟩

theorem a68233 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1705.g68233 ⟨a68232, a67211, trivial⟩

theorem a68234 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1705.g68234 ⟨trivial, trivial, trivial⟩

theorem a68235 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1705.g68235 ⟨trivial, a68234, trivial⟩

theorem a68236 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1705.g68236 ⟨trivial, trivial, trivial⟩

theorem a68237 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1705.g68237 ⟨trivial, trivial, trivial, trivial, a68236, trivial⟩

theorem a68238 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1705.g68238 ⟨a68237, a68235, trivial, trivial⟩

theorem a68239 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1705.g68239 ⟨trivial, trivial, trivial⟩

theorem a68240 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1706.g68240 ⟨trivial, a68239, trivial⟩

theorem a68241 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1706.g68241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68242 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1706.g68242 ⟨a68241, a68240, trivial, trivial, trivial⟩

theorem a68243 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1706.g68243 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68244 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1706.g68244 ⟨trivial, a68243, trivial⟩

theorem a68245 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1706.g68245 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68246 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1706.g68246 ⟨a68245, a68244, trivial, trivial, a68242, trivial⟩

theorem a68247 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1706.g68247 ⟨a68246, a68238, trivial⟩

theorem a68248 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1706.g68248 ⟨a68247, trivial⟩

theorem a68249 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1706.g68249 ⟨trivial, a68248, trivial⟩

theorem a68250 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1706.g68250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68251 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1706.g68251 ⟨a68250, trivial, trivial, trivial⟩

theorem a68252 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1706.g68252 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68253 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1706.g68253 ⟨a68252, a68251, trivial⟩

theorem a68254 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1706.g68254 ⟨a68253, trivial⟩

theorem a68255 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1706.g68255 ⟨trivial, trivial, trivial⟩

theorem a68256 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1706.g68256 ⟨a68255, trivial⟩

theorem a68257 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1706.g68257 ⟨a68256, a68254, trivial, trivial⟩

theorem a68258 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1706.g68258 ⟨a68257, a68249, trivial⟩

theorem a68259 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1706.g68259 ⟨a68258, trivial⟩

theorem a68260 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1706.g68260 ⟨trivial, trivial, trivial, trivial⟩

theorem a68261 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1706.g68261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68262 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1706.g68262 ⟨a68261, trivial, a68260, trivial⟩

theorem a68263 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1706.g68263 ⟨trivial, a68262, trivial⟩

theorem a68264 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1706.g68264 ⟨trivial, a68263, trivial, trivial, trivial⟩

theorem a68265 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1706.g68265 ⟨a68264, trivial⟩

theorem a68266 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1706.g68266 ⟨trivial, a68265, trivial⟩

theorem a68267 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1706.g68267 ⟨trivial, a68266, trivial, trivial, trivial⟩

theorem a68268 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1706.g68268 ⟨a68267, trivial, trivial⟩

theorem a68269 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1706.g68269 ⟨a68268, a68259, trivial⟩

theorem a68270 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1706.g68270 ⟨trivial, trivial, trivial⟩

theorem a68271 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1706.g68271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68272 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1706.g68272 ⟨a68271, trivial⟩

theorem a68273 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1706.g68273 ⟨trivial, a68272, trivial⟩

theorem a68274 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block1706.g68274 ⟨trivial, trivial, a68273, trivial, trivial, trivial, trivial⟩

theorem a68275 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1706.g68275 ⟨a68274, trivial, trivial, trivial, trivial, trivial⟩

theorem a68276 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1706.g68276 ⟨a68275, trivial, trivial, a68270, trivial⟩

theorem a68277 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1706.g68277 ⟨a68276, a68269, trivial⟩

theorem a68278 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1706.g68278 ⟨trivial, trivial, trivial, trivial⟩

theorem a68279 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1706.g68279 ⟨a68278, trivial, trivial⟩

theorem a68280 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1707.g68280 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68281 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1707.g68281 ⟨a68280, a68279, trivial⟩

theorem a68282 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1707.g68282 ⟨trivial, trivial, trivial⟩

theorem a68283 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1707.g68283 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68284 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1707.g68284 ⟨a68283, a68282, a68281, trivial⟩

theorem a68285 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1707.g68285 ⟨trivial, trivial, trivial⟩

theorem a68286 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1707.g68286 ⟨trivial, a68285, trivial, trivial, trivial⟩

theorem a68287 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1707.g68287 ⟨a68286, trivial, trivial⟩

theorem a68288 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1707.g68288 ⟨trivial, a68287, trivial⟩

theorem a68289 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1707.g68289 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68290 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1707.g68290 ⟨a68289, a68288, trivial⟩

theorem a68291 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1707.g68291 ⟨a68290, trivial⟩

theorem a68292 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1707.g68292 ⟨trivial, trivial, trivial, trivial⟩

theorem a68293 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1707.g68293 ⟨trivial, trivial, trivial, a68292, trivial⟩

theorem a68294 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1707.g68294 ⟨trivial, trivial, trivial, trivial⟩

theorem a68295 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1707.g68295 ⟨trivial, a68294, trivial⟩

theorem a68296 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1707.g68296 ⟨trivial, a68295, trivial⟩

theorem a68297 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1707.g68297 ⟨trivial, a68296, trivial⟩

theorem a68298 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1707.g68298 ⟨trivial, trivial, trivial, trivial⟩

theorem a68299 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1707.g68299 ⟨a68298, trivial⟩

theorem a68300 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1707.g68300 ⟨trivial, trivial, trivial, trivial⟩

theorem a68301 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1707.g68301 ⟨trivial, a68300, trivial⟩

theorem a68302 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1707.g68302 ⟨trivial, a68301, trivial⟩

theorem a68303 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block1707.g68303 ⟨trivial, trivial, a68302, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68304 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1707.g68304 ⟨a68303, a68299, a68297, trivial, trivial, trivial, a68293, trivial⟩

theorem a68305 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1707.g68305 ⟨a68304, a68291, trivial, trivial, a68284, trivial⟩

theorem a68306 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1707.g68306 ⟨a68305, a68277, trivial⟩

theorem a68307 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1707.g68307 ⟨trivial, trivial, trivial⟩

theorem a68308 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1707.g68308 ⟨a68307, trivial⟩

theorem a68309 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1707.g68309 ⟨trivial, a68308, trivial⟩

theorem a68310 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1707.g68310 ⟨trivial, a68309, trivial⟩

theorem a68311 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1707.g68311 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68312 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1707.g68312 ⟨a68311, a68310, trivial⟩

theorem a68313 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1707.g68313 ⟨trivial, a68312, trivial⟩

theorem a68314 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1707.g68314 ⟨a68313, a68306, trivial⟩

theorem a68315 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1707.g68315 ⟨a68314, a68233, trivial⟩

theorem a68316 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1707.g68316 ⟨trivial, trivial, trivial⟩

theorem a68317 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1707.g68317 ⟨trivial, a68316, trivial⟩

theorem a68318 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1707.g68318 ⟨trivial, trivial, trivial⟩

theorem a68319 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1707.g68319 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
