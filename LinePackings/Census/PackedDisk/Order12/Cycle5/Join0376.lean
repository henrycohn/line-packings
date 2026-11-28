module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1504
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1505
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1506
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1507
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0375

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a60160 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1504.g60160 ⟨a60159, a60150, trivial⟩

theorem a60161 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1504.g60161 ⟨trivial, a60160, trivial⟩

theorem a60162 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1504.g60162 ⟨trivial, trivial, trivial, trivial⟩

theorem a60163 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1504.g60163 ⟨a60162, trivial⟩

theorem a60164 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1504.g60164 ⟨trivial, a60163, trivial, trivial, trivial, trivial⟩

theorem a60165 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1504.g60165 ⟨a60164, trivial, trivial⟩

theorem a60166 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1504.g60166 ⟨trivial, a60165, trivial⟩

theorem a60167 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1504.g60167 ⟨trivial, a60166, trivial⟩

theorem a60168 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1504.g60168 ⟨trivial, a60167, trivial⟩

theorem a60169 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1504.g60169 ⟨trivial, trivial, a60168, trivial⟩

theorem a60170 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1504.g60170 ⟨trivial, trivial, trivial, trivial⟩

theorem a60171 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1504.g60171 ⟨trivial, a60170, trivial⟩

theorem a60172 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1504.g60172 ⟨a60171, trivial⟩

theorem a60173 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1504.g60173 ⟨trivial, trivial, trivial, trivial⟩

theorem a60174 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1504.g60174 ⟨a60173, trivial⟩

theorem a60175 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1504.g60175 ⟨a60174, trivial⟩

theorem a60176 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1504.g60176 ⟨trivial, a60175, a60172, trivial⟩

theorem a60177 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1504.g60177 ⟨trivial, trivial, a60176, trivial⟩

theorem a60178 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1504.g60178 ⟨trivial, trivial, trivial, trivial⟩

theorem a60179 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1504.g60179 ⟨trivial, trivial, trivial⟩

theorem a60180 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1504.g60180 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60181 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1504.g60181 ⟨a60180, a60179, trivial⟩

theorem a60182 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1504.g60182 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60183 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1504.g60183 ⟨trivial, a60182, trivial⟩

theorem a60184 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1504.g60184 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60185 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1504.g60185 ⟨a60184, a60183, trivial⟩

theorem a60186 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1504.g60186 ⟨trivial, a60185, trivial⟩

theorem a60187 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1504.g60187 ⟨trivial, trivial, trivial⟩

theorem a60188 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1504.g60188 ⟨trivial, trivial, trivial, trivial⟩

theorem a60189 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1504.g60189 ⟨trivial, a60188, trivial⟩

theorem a60190 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1504.g60190 ⟨trivial, a60189, trivial, trivial, trivial, a60187, trivial⟩

theorem a60191 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1504.g60191 ⟨a60190, a60186, a60181, trivial⟩

theorem a60192 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1504.g60192 ⟨trivial, trivial, trivial⟩

theorem a60193 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1504.g60193 ⟨trivial, a60192, trivial⟩

theorem a60194 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1504.g60194 ⟨trivial, a60193, trivial, trivial⟩

theorem a60195 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1504.g60195 ⟨trivial, a60194, trivial⟩

theorem a60196 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1504.g60196 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60197 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1504.g60197 ⟨trivial, trivial, trivial, trivial, trivial, a60196, trivial⟩

theorem a60198 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1504.g60198 ⟨a60197, a60195, a60191, trivial⟩

theorem a60199 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1504.g60199 ⟨trivial, a60198, trivial⟩

theorem a60200 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1505.g60200 ⟨trivial, trivial, trivial, trivial⟩

theorem a60201 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1505.g60201 ⟨trivial, trivial, trivial, a60200, trivial⟩

theorem a60202 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1505.g60202 ⟨trivial, trivial, trivial⟩

theorem a60203 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1505.g60203 ⟨trivial, a60202, trivial⟩

theorem a60204 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1505.g60204 ⟨trivial, a60203, trivial, trivial, trivial⟩

theorem a60205 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1505.g60205 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60206 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1505.g60206 ⟨trivial, a60205, trivial⟩

theorem a60207 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1505.g60207 ⟨trivial, a60206, trivial, a60204, trivial⟩

theorem a60208 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1505.g60208 ⟨trivial, a60207, trivial⟩

theorem a60209 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1505.g60209 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60210 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1505.g60210 ⟨a60209, a60208, trivial, trivial, trivial, trivial, trivial, a60201, trivial⟩

theorem a60211 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1505.g60211 ⟨a60210, a60199, a60178, a60177, trivial, trivial, a60169, trivial⟩

theorem a60212 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1505.g60212 ⟨a60211, a60161, trivial, trivial, a60126, trivial⟩

theorem a60213 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1505.g60213 ⟨a60212, trivial, trivial⟩

theorem a60214 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1505.g60214 ⟨trivial, trivial, trivial⟩

theorem a60215 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1505.g60215 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60216 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1505.g60216 ⟨a60215, a60214, trivial⟩

theorem a60217 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1505.g60217 ⟨trivial, trivial, a60216, trivial⟩

theorem a60218 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1505.g60218 ⟨trivial, trivial, trivial⟩

theorem a60219 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1505.g60219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60220 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1505.g60220 ⟨a60219, trivial, trivial, trivial⟩

theorem a60221 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1505.g60221 ⟨a60220, a60218, trivial⟩

theorem a60222 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1505.g60222 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60223 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1505.g60223 ⟨a60222, a60221, trivial⟩

theorem a60224 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1505.g60224 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60225 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1505.g60225 ⟨a60224, a60223, trivial⟩

theorem a60226 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1505.g60226 ⟨trivial, a60225, trivial⟩

theorem a60227 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1505.g60227 ⟨trivial, trivial, trivial, trivial⟩

theorem a60228 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1505.g60228 ⟨trivial, trivial, trivial, a60227, trivial⟩

theorem a60229 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1505.g60229 ⟨trivial, trivial, trivial, trivial⟩

theorem a60230 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1505.g60230 ⟨trivial, a60229, trivial⟩

theorem a60231 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1505.g60231 ⟨a60230, trivial⟩

theorem a60232 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1505.g60232 ⟨trivial, a60231, trivial⟩

theorem a60233 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1505.g60233 ⟨trivial, a60232, trivial⟩

theorem a60234 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1505.g60234 ⟨trivial, a60233, trivial⟩

theorem a60235 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1505.g60235 ⟨trivial, trivial, trivial⟩

theorem a60236 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1505.g60236 ⟨trivial, a60235, trivial⟩

theorem a60237 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1505.g60237 ⟨trivial, a60236, trivial⟩

theorem a60238 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1505.g60238 ⟨trivial, a60237, trivial⟩

theorem a60239 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1505.g60239 ⟨trivial, trivial, trivial, trivial⟩

theorem a60240 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1506.g60240 ⟨trivial, trivial, a60239, trivial⟩

theorem a60241 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1506.g60241 ⟨trivial, a60240, trivial⟩

theorem a60242 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1506.g60242 ⟨trivial, trivial, trivial, trivial⟩

theorem a60243 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1506.g60243 ⟨trivial, trivial, a60242, trivial⟩

theorem a60244 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1506.g60244 ⟨trivial, a60243, trivial⟩

theorem a60245 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1506.g60245 ⟨trivial, a60244, trivial⟩

theorem a60246 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 447 Block1506.g60246 ⟨trivial, trivial, a60245, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60247 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 14 Block1506.g60247 ⟨a60246, a60241, a60238, a60234, trivial, trivial, trivial, a60228, trivial⟩

theorem a60248 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1506.g60248 ⟨a60247, a60226, trivial, trivial, a60217, trivial⟩

theorem a60249 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1506.g60249 ⟨a60248, trivial, trivial⟩

theorem a60250 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1506.g60250 ⟨trivial, trivial, trivial⟩

theorem a60251 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1506.g60251 ⟨a60250, a60249, trivial⟩

theorem a60252 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1506.g60252 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60253 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1506.g60253 ⟨trivial, trivial, a60252, trivial⟩

theorem a60254 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1506.g60254 ⟨a60253, trivial⟩

theorem a60255 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1506.g60255 ⟨a60254, trivial, trivial, trivial⟩

theorem a60256 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1506.g60256 ⟨a60255, trivial, trivial⟩

theorem a60257 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1506.g60257 ⟨trivial, a60256, trivial⟩

theorem a60258 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1506.g60258 ⟨trivial, a60257, trivial⟩

theorem a60259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1506.g60259 ⟨trivial, trivial, trivial⟩

theorem a60260 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1506.g60260 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60261 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1506.g60261 ⟨a60260, trivial, trivial, a60259, trivial⟩

theorem a60262 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1506.g60262 ⟨a60261, a60258, trivial⟩

theorem a60263 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1506.g60263 ⟨trivial, trivial, trivial, trivial⟩

theorem a60264 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1506.g60264 ⟨trivial, trivial, trivial, trivial, a60263, trivial⟩

theorem a60265 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1506.g60265 ⟨a60264, a60262, trivial⟩

theorem a60266 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1506.g60266 ⟨trivial, a60265, trivial⟩

theorem a60267 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1506.g60267 ⟨trivial, trivial, trivial, trivial⟩

theorem a60268 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1506.g60268 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60269 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1506.g60269 ⟨trivial, trivial, trivial⟩

theorem a60270 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1506.g60270 ⟨trivial, a60269, trivial⟩

theorem a60271 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1506.g60271 ⟨trivial, a60270, trivial⟩

theorem a60272 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1506.g60272 ⟨trivial, trivial, a60271, trivial⟩

theorem a60273 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1506.g60273 ⟨trivial, a60272, trivial⟩

theorem a60274 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1506.g60274 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60275 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1506.g60275 ⟨trivial, a60274, trivial⟩

theorem a60276 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 767 Block1506.g60276 ⟨trivial, a60275, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60277 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 22 Block1506.g60277 ⟨a60276, a60273, trivial, a60268, trivial, trivial, a60267, trivial⟩

theorem a60278 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1506.g60278 ⟨a60277, a60266, trivial, trivial⟩

theorem a60279 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1506.g60279 ⟨trivial, trivial, trivial, trivial⟩

theorem a60280 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1507.g60280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60281 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1507.g60281 ⟨a60280, trivial, trivial, trivial⟩

theorem a60282 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1507.g60282 ⟨a60281, trivial, trivial⟩

theorem a60283 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1507.g60283 ⟨trivial, trivial, trivial⟩

theorem a60284 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1507.g60284 ⟨trivial, a60283, trivial⟩

theorem a60285 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1507.g60285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60286 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1507.g60286 ⟨a60285, trivial, trivial, trivial, a60284, trivial⟩

theorem a60287 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1507.g60287 ⟨a60286, a60282, trivial⟩

theorem a60288 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1507.g60288 ⟨trivial, trivial, trivial, trivial⟩

theorem a60289 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1507.g60289 ⟨trivial, trivial, trivial, trivial, a60288, trivial⟩

theorem a60290 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1507.g60290 ⟨a60289, a60287, trivial⟩

theorem a60291 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1507.g60291 ⟨trivial, a60290, trivial⟩

theorem a60292 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1507.g60292 ⟨trivial, trivial, trivial, trivial⟩

theorem a60293 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1507.g60293 ⟨trivial, trivial, trivial⟩

theorem a60294 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1507.g60294 ⟨trivial, a60293, trivial⟩

theorem a60295 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1507.g60295 ⟨trivial, a60294, trivial, trivial⟩

theorem a60296 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1507.g60296 ⟨trivial, trivial, a60295, trivial⟩

theorem a60297 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1507.g60297 ⟨trivial, a60296, trivial⟩

theorem a60298 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1507.g60298 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60299 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1507.g60299 ⟨trivial, a60298, trivial⟩

theorem a60300 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1507.g60300 ⟨trivial, a60299, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60301 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1507.g60301 ⟨a60300, a60297, trivial, trivial, trivial, a60292, trivial⟩

theorem a60302 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1507.g60302 ⟨a60301, a60291, trivial, trivial⟩

theorem a60303 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1507.g60303 ⟨trivial, a60302, trivial⟩

theorem a60304 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1507.g60304 ⟨trivial, trivial, trivial⟩

theorem a60305 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1507.g60305 ⟨trivial, trivial, a60304, trivial⟩

theorem a60306 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1507.g60306 ⟨trivial, a60305, trivial⟩

theorem a60307 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1507.g60307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60308 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1507.g60308 ⟨a60307, a60306, trivial, trivial, trivial⟩

theorem a60309 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1507.g60309 ⟨trivial, trivial, trivial⟩

theorem a60310 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1507.g60310 ⟨trivial, trivial, a60309, trivial⟩

theorem a60311 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1507.g60311 ⟨trivial, a60310, trivial⟩

theorem a60312 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1507.g60312 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60313 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1507.g60313 ⟨a60312, a60311, trivial, trivial, trivial⟩

theorem a60314 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1507.g60314 ⟨trivial, a60313, trivial⟩

theorem a60315 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1507.g60315 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60316 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1507.g60316 ⟨trivial, a60315, trivial⟩

theorem a60317 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1507.g60317 ⟨trivial, a60316, trivial, trivial, trivial, trivial⟩

theorem a60318 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1507.g60318 ⟨trivial, a60317, trivial⟩

theorem a60319 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1507.g60319 ⟨trivial, a60318, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
