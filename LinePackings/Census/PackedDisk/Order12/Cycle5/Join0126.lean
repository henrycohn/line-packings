module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0504
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0505
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0506
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0507
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0125

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a20160 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0504.g20160 ⟨a20159, a20157, trivial⟩

theorem a20161 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0504.g20161 ⟨trivial, a20160, trivial⟩

theorem a20162 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0504.g20162 ⟨trivial, trivial, trivial, trivial⟩

theorem a20163 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0504.g20163 ⟨trivial, a20162, trivial⟩

theorem a20164 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0504.g20164 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20165 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0504.g20165 ⟨a20164, trivial⟩

theorem a20166 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0504.g20166 ⟨trivial, a20165, trivial, trivial, trivial, trivial⟩

theorem a20167 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0504.g20167 ⟨a20166, a20163, trivial, trivial, trivial, trivial⟩

theorem a20168 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0504.g20168 ⟨a20167, a20161, trivial, trivial⟩

theorem a20169 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0504.g20169 ⟨a20168, trivial, trivial⟩

theorem a20170 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0504.g20170 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20171 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0504.g20171 ⟨a20170, trivial, trivial⟩

theorem a20172 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0504.g20172 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20173 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0504.g20173 ⟨trivial, a20172, trivial⟩

theorem a20174 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0504.g20174 ⟨trivial, a20173, trivial, trivial, trivial, trivial⟩

theorem a20175 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0504.g20175 ⟨a20174, trivial, trivial, a20171, trivial⟩

theorem a20176 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0504.g20176 ⟨a20175, a20169, trivial⟩

theorem a20177 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0504.g20177 ⟨trivial, trivial, trivial⟩

theorem a20178 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0504.g20178 ⟨trivial, a20177, trivial⟩

theorem a20179 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0504.g20179 ⟨trivial, trivial, trivial⟩

theorem a20180 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0504.g20180 ⟨trivial, a20179, trivial⟩

theorem a20181 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0504.g20181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20182 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0504.g20182 ⟨a20181, a20180, trivial, trivial, trivial, a20178, trivial⟩

theorem a20183 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0504.g20183 ⟨a20182, trivial, trivial⟩

theorem a20184 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0504.g20184 ⟨trivial, trivial, trivial, trivial⟩

theorem a20185 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0504.g20185 ⟨trivial, trivial, trivial, trivial, trivial, a20184, trivial⟩

theorem a20186 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0504.g20186 ⟨a20185, trivial, a20183, trivial⟩

theorem a20187 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0504.g20187 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20188 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0504.g20188 ⟨a20187, trivial, trivial⟩

theorem a20189 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0504.g20189 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20190 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0504.g20190 ⟨a20189, a20188, trivial⟩

theorem a20191 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0504.g20191 ⟨trivial, a20190, trivial⟩

theorem a20192 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0504.g20192 ⟨trivial, trivial, trivial⟩

theorem a20193 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0504.g20193 ⟨trivial, trivial, trivial, trivial⟩

theorem a20194 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0504.g20194 ⟨trivial, a20193, trivial⟩

theorem a20195 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0504.g20195 ⟨trivial, a20194, trivial, trivial, trivial, a20192, trivial⟩

theorem a20196 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0504.g20196 ⟨a20195, a20191, trivial, trivial⟩

theorem a20197 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0504.g20197 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20198 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0504.g20198 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20199 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0504.g20199 ⟨trivial, a20198, trivial⟩

theorem a20200 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0505.g20200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20201 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0505.g20201 ⟨a20200, a20199, trivial, trivial, a20197, trivial⟩

theorem a20202 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0505.g20202 ⟨a20201, a20196, trivial⟩

theorem a20203 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0505.g20203 ⟨trivial, a20202, trivial⟩

theorem a20204 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0505.g20204 ⟨trivial, trivial, trivial⟩

theorem a20205 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0505.g20205 ⟨trivial, a20204, trivial⟩

theorem a20206 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0505.g20206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20207 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0505.g20207 ⟨a20206, a20205, trivial, trivial⟩

theorem a20208 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0505.g20208 ⟨trivial, trivial, trivial⟩

theorem a20209 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0505.g20209 ⟨trivial, a20208, trivial, a20207, trivial⟩

theorem a20210 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0505.g20210 ⟨trivial, trivial, trivial⟩

theorem a20211 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0505.g20211 ⟨trivial, a20210, trivial⟩

theorem a20212 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0505.g20212 ⟨trivial, a20211, trivial, trivial, trivial⟩

theorem a20213 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0505.g20213 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20214 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0505.g20214 ⟨trivial, a20213, trivial⟩

theorem a20215 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0505.g20215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20216 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0505.g20216 ⟨a20215, a20214, a20212, trivial⟩

theorem a20217 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0505.g20217 ⟨trivial, a20216, trivial⟩

theorem a20218 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0505.g20218 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20219 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0505.g20219 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20220 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0505.g20220 ⟨trivial, a20219, trivial⟩

theorem a20221 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0505.g20221 ⟨trivial, a20220, trivial, trivial, trivial, trivial, trivial, a20218, trivial⟩

theorem a20222 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0505.g20222 ⟨a20221, a20217, trivial, trivial, trivial, trivial, a20209, trivial⟩

theorem a20223 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0505.g20223 ⟨a20222, a20203, trivial, trivial, a20186, trivial⟩

theorem a20224 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0505.g20224 ⟨a20223, a20176, trivial⟩

theorem a20225 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0505.g20225 ⟨trivial, trivial, trivial⟩

theorem a20226 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0505.g20226 ⟨trivial, a20225, trivial⟩

theorem a20227 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0505.g20227 ⟨trivial, a20226, trivial, trivial, trivial, trivial⟩

theorem a20228 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0505.g20228 ⟨a20227, trivial, trivial⟩

theorem a20229 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0505.g20229 ⟨trivial, a20228, trivial⟩

theorem a20230 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0505.g20230 ⟨a20229, trivial⟩

theorem a20231 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0505.g20231 ⟨trivial, trivial, trivial⟩

theorem a20232 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0505.g20232 ⟨trivial, a20231, trivial⟩

theorem a20233 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0505.g20233 ⟨trivial, a20232, trivial, trivial, trivial, trivial⟩

theorem a20234 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0505.g20234 ⟨a20233, trivial, trivial⟩

theorem a20235 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 2, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0505.g20235 ⟨trivial, trivial, trivial⟩

theorem a20236 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0505.g20236 ⟨trivial, a20235, trivial⟩

theorem a20237 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0505.g20237 ⟨trivial, a20236, trivial, trivial, trivial, trivial⟩

theorem a20238 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0505.g20238 ⟨a20237, trivial, trivial⟩

theorem a20239 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0505.g20239 ⟨trivial, a20238, trivial⟩

theorem a20240 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0506.g20240 ⟨trivial, a20239, a20234, trivial⟩

theorem a20241 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0506.g20241 ⟨a20240, a20230, a20224, trivial⟩

theorem a20242 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0506.g20242 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20243 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0506.g20243 ⟨a20242, trivial, trivial⟩

theorem a20244 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0506.g20244 ⟨trivial, trivial, trivial, trivial⟩

theorem a20245 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0506.g20245 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20246 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0506.g20246 ⟨a20245, trivial, trivial, trivial, a20244, trivial⟩

theorem a20247 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0506.g20247 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20248 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0506.g20248 ⟨a20247, trivial, a20246, trivial⟩

theorem a20249 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0506.g20249 ⟨trivial, a20248, trivial⟩

theorem a20250 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0506.g20250 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20251 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0506.g20251 ⟨trivial, trivial, a20250, trivial⟩

theorem a20252 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0506.g20252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20253 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0506.g20253 ⟨trivial, trivial, trivial, a20252, trivial⟩

theorem a20254 : GoodAt (mkPar 12 5) tab12 [5, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0506.g20254 ⟨trivial, a20253, trivial⟩

theorem a20255 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0506.g20255 ⟨trivial, a20254, trivial, trivial, trivial, trivial, a20251, trivial⟩

theorem a20256 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0506.g20256 ⟨a20255, a20249, trivial, trivial, trivial, trivial⟩

theorem a20257 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0506.g20257 ⟨a20256, a20243, trivial, trivial⟩

theorem a20258 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0506.g20258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0506.g20259 ⟨a20258, trivial, trivial, trivial⟩

theorem a20260 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0506.g20260 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20261 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0506.g20261 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20262 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0506.g20262 ⟨trivial, a20261, trivial⟩

theorem a20263 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0506.g20263 ⟨trivial, a20262, trivial, trivial, trivial, trivial, a20260, trivial⟩

theorem a20264 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0506.g20264 ⟨a20263, trivial, trivial, trivial, a20259, trivial⟩

theorem a20265 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0506.g20265 ⟨a20264, a20257, trivial⟩

theorem a20266 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0506.g20266 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20267 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0506.g20267 ⟨trivial, trivial, a20266, trivial⟩

theorem a20268 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0506.g20268 ⟨trivial, a20267, trivial⟩

theorem a20269 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0506.g20269 ⟨trivial, a20268, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20270 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0506.g20270 ⟨a20269, trivial, trivial, trivial⟩

theorem a20271 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0506.g20271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20272 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0506.g20272 ⟨a20271, trivial, trivial, trivial⟩

theorem a20273 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0506.g20273 ⟨trivial, a20272, trivial⟩

theorem a20274 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0506.g20274 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20275 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0506.g20275 ⟨trivial, a20274, trivial⟩

theorem a20276 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0506.g20276 ⟨trivial, a20275, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20277 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0506.g20277 ⟨a20276, a20273, a20270, trivial⟩

theorem a20278 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0506.g20278 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20279 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0506.g20279 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20280 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0507.g20280 ⟨a20279, trivial, a20278, trivial⟩

theorem a20281 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0507.g20281 ⟨trivial, a20280, trivial⟩

theorem a20282 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0507.g20282 ⟨trivial, trivial, trivial⟩

theorem a20283 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0507.g20283 ⟨trivial, a20282, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20284 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0507.g20284 ⟨a20283, a20281, trivial, trivial, trivial⟩

theorem a20285 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0507.g20285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20286 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0507.g20286 ⟨a20285, a20284, trivial⟩

theorem a20287 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0507.g20287 ⟨trivial, a20286, trivial⟩

theorem a20288 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0507.g20288 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20289 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0507.g20289 ⟨trivial, trivial, trivial, a20288, trivial⟩

theorem a20290 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0507.g20290 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20291 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0507.g20291 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20292 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0507.g20292 ⟨trivial, a20291, trivial⟩

theorem a20293 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0507.g20293 ⟨trivial, a20292, a20290, trivial⟩

theorem a20294 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0507.g20294 ⟨trivial, a20293, trivial⟩

theorem a20295 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0507.g20295 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20296 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0507.g20296 ⟨a20295, a20294, trivial, trivial, trivial, trivial, trivial, a20289, trivial⟩

theorem a20297 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0507.g20297 ⟨a20296, a20287, trivial, trivial, a20277, trivial⟩

theorem a20298 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0507.g20298 ⟨a20297, a20265, trivial⟩

theorem a20299 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0507.g20299 ⟨trivial, trivial, trivial⟩

theorem a20300 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0507.g20300 ⟨trivial, a20299, trivial⟩

theorem a20301 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0507.g20301 ⟨a20300, a20298, trivial⟩

theorem a20302 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0507.g20302 ⟨trivial, trivial, trivial⟩

theorem a20303 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0507.g20303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20304 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0507.g20304 ⟨trivial, trivial, a20303, trivial⟩

theorem a20305 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0507.g20305 ⟨trivial, a20304, trivial⟩

theorem a20306 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0507.g20306 ⟨trivial, a20305, trivial, trivial, trivial, trivial⟩

theorem a20307 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0507.g20307 ⟨a20306, a20302, trivial, trivial⟩

theorem a20308 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0507.g20308 ⟨trivial, a20307, trivial⟩

theorem a20309 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0507.g20309 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20310 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0507.g20310 ⟨trivial, a20309, trivial⟩

theorem a20311 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0507.g20311 ⟨trivial, a20310, trivial⟩

theorem a20312 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0507.g20312 ⟨trivial, a20311, trivial, trivial, trivial, trivial⟩

theorem a20313 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0507.g20313 ⟨a20312, a20308, trivial⟩

theorem a20314 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0507.g20314 ⟨trivial, trivial, trivial, trivial⟩

theorem a20315 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0507.g20315 ⟨trivial, trivial, trivial, trivial⟩

theorem a20316 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0507.g20316 ⟨trivial, a20315, trivial⟩

theorem a20317 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0507.g20317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20318 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0507.g20318 ⟨a20317, a20316, a20314, trivial⟩

theorem a20319 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0507.g20319 ⟨a20318, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
