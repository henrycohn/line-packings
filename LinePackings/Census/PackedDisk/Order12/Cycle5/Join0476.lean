module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1904
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1905
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1906
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1907
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0475

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a76160 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1904.g76160 ⟨a76159, a76148, trivial⟩

theorem a76161 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1904.g76161 ⟨trivial, trivial, trivial⟩

theorem a76162 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1904.g76162 ⟨a76161, trivial⟩

theorem a76163 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1904.g76163 ⟨trivial, trivial, a76162, trivial⟩

theorem a76164 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1904.g76164 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76165 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1904.g76165 ⟨trivial, trivial, trivial, trivial, a76164, trivial⟩

theorem a76166 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1904.g76166 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76167 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block1904.g76167 ⟨trivial, trivial, a76166, a76165, trivial⟩

theorem a76168 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1904.g76168 ⟨a76167, trivial⟩

theorem a76169 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1904.g76169 ⟨trivial, a76168, trivial, trivial, trivial, trivial⟩

theorem a76170 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1904.g76170 ⟨a76169, a76163, trivial, trivial⟩

theorem a76171 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1904.g76171 ⟨a76170, a76160, trivial⟩

theorem a76172 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1904.g76172 ⟨trivial, trivial, trivial, trivial⟩

theorem a76173 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1904.g76173 ⟨trivial, a76172, trivial⟩

theorem a76174 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1904.g76174 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76175 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1904.g76175 ⟨a76174, a76173, trivial, trivial⟩

theorem a76176 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1904.g76176 ⟨a76175, a76171, trivial⟩

theorem a76177 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1904.g76177 ⟨trivial, trivial, trivial, trivial⟩

theorem a76178 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1904.g76178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76179 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1904.g76179 ⟨a76178, a76177, trivial⟩

theorem a76180 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1904.g76180 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76181 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1904.g76181 ⟨trivial, trivial, trivial, a76180, trivial⟩

theorem a76182 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1904.g76182 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76183 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 1, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1904.g76183 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76184 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 1, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1904.g76184 ⟨trivial, a76183, trivial⟩

theorem a76185 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1904.g76185 ⟨trivial, a76184, trivial, trivial, trivial⟩

theorem a76186 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1904.g76186 ⟨trivial, a76185, trivial⟩

theorem a76187 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1904.g76187 ⟨trivial, a76186, trivial⟩

theorem a76188 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1904.g76188 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76189 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 7 Block1904.g76189 ⟨a76188, a76187, a76182, a76181, trivial, trivial, trivial, trivial⟩

theorem a76190 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1904.g76190 ⟨a76189, trivial, trivial, a76179, trivial⟩

theorem a76191 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1904.g76191 ⟨a76190, a76176, trivial⟩

theorem a76192 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1904.g76192 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76193 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1904.g76193 ⟨trivial, trivial, a76192, trivial⟩

theorem a76194 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1904.g76194 ⟨trivial, a76193, trivial⟩

theorem a76195 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1904.g76195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76196 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1904.g76196 ⟨a76195, trivial, trivial, trivial, trivial⟩

theorem a76197 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1904.g76197 ⟨a76196, a76194, trivial, trivial⟩

theorem a76198 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1904.g76198 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76199 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1904.g76199 ⟨a76198, a76197, trivial⟩

theorem a76200 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1905.g76200 ⟨trivial, trivial, trivial⟩

theorem a76201 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1905.g76201 ⟨trivial, a76200, trivial⟩

theorem a76202 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1905.g76202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76203 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1905.g76203 ⟨a76202, a76201, a76199, trivial⟩

theorem a76204 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1905.g76204 ⟨trivial, trivial, trivial⟩

theorem a76205 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1905.g76205 ⟨trivial, a76204, trivial⟩

theorem a76206 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1905.g76206 ⟨trivial, a76205, trivial, trivial, trivial⟩

theorem a76207 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1905.g76207 ⟨trivial, trivial, trivial, trivial⟩

theorem a76208 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1905.g76208 ⟨trivial, a76207, trivial⟩

theorem a76209 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1905.g76209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76210 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1905.g76210 ⟨trivial, a76209, trivial⟩

theorem a76211 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1905.g76211 ⟨trivial, a76210, trivial, trivial, trivial, trivial⟩

theorem a76212 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1905.g76212 ⟨a76211, a76208, trivial, trivial⟩

theorem a76213 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1905.g76213 ⟨trivial, a76212, trivial⟩

theorem a76214 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1905.g76214 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76215 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1905.g76215 ⟨trivial, a76214, trivial⟩

theorem a76216 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1905.g76216 ⟨trivial, a76215, trivial, trivial, trivial⟩

theorem a76217 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1905.g76217 ⟨trivial, a76216, trivial⟩

theorem a76218 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1905.g76218 ⟨trivial, a76217, trivial⟩

theorem a76219 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1905.g76219 ⟨trivial, a76218, trivial, trivial, trivial, trivial⟩

theorem a76220 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1905.g76220 ⟨a76219, a76213, trivial⟩

theorem a76221 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1905.g76221 ⟨trivial, a76220, trivial⟩

theorem a76222 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1905.g76222 ⟨trivial, trivial, trivial, trivial⟩

theorem a76223 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1905.g76223 ⟨trivial, trivial, trivial⟩

theorem a76224 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1905.g76224 ⟨trivial, a76223, trivial, a76222, trivial⟩

theorem a76225 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1905.g76225 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76226 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1905.g76226 ⟨trivial, trivial, trivial, trivial⟩

theorem a76227 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1905.g76227 ⟨trivial, a76226, trivial⟩

theorem a76228 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1905.g76228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76229 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 110 Block1905.g76229 ⟨a76228, a76227, trivial, trivial, a76225, trivial, trivial, trivial, a76224, trivial⟩

theorem a76230 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1905.g76230 ⟨a76229, a76221, a76206, trivial, trivial, a76203, trivial⟩

theorem a76231 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1905.g76231 ⟨a76230, a76191, trivial⟩

theorem a76232 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1905.g76232 ⟨trivial, trivial, trivial⟩

theorem a76233 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1905.g76233 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76234 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1905.g76234 ⟨a76233, a76232, trivial⟩

theorem a76235 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1905.g76235 ⟨trivial, trivial, trivial, trivial⟩

theorem a76236 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1905.g76236 ⟨a76235, trivial, a76234, trivial⟩

theorem a76237 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1905.g76237 ⟨trivial, trivial, trivial⟩

theorem a76238 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1905.g76238 ⟨a76237, trivial⟩

theorem a76239 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1905.g76239 ⟨trivial, a76238, trivial, trivial⟩

theorem a76240 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1906.g76240 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76241 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1906.g76241 ⟨a76240, a76239, trivial⟩

theorem a76242 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1906.g76242 ⟨trivial, trivial, trivial⟩

theorem a76243 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1906.g76243 ⟨a76242, trivial⟩

theorem a76244 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1906.g76244 ⟨trivial, trivial, a76243, trivial⟩

theorem a76245 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1906.g76245 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76246 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1906.g76246 ⟨trivial, trivial, trivial, a76245, trivial⟩

theorem a76247 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1906.g76247 ⟨trivial, trivial, a76246, trivial⟩

theorem a76248 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1906.g76248 ⟨a76247, trivial⟩

theorem a76249 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1906.g76249 ⟨trivial, a76248, trivial, trivial, trivial, trivial⟩

theorem a76250 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1906.g76250 ⟨a76249, a76244, trivial, trivial⟩

theorem a76251 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1906.g76251 ⟨a76250, a76241, trivial⟩

theorem a76252 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1906.g76252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76253 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1906.g76253 ⟨a76252, trivial⟩

theorem a76254 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1906.g76254 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76255 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1906.g76255 ⟨a76254, trivial⟩

theorem a76256 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1906.g76256 ⟨trivial, a76255, a76253, trivial⟩

theorem a76257 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1906.g76257 ⟨trivial, a76256, trivial⟩

theorem a76258 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1906.g76258 ⟨trivial, trivial, trivial, trivial⟩

theorem a76259 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1906.g76259 ⟨trivial, trivial, trivial, trivial⟩

theorem a76260 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1906.g76260 ⟨trivial, trivial, trivial, trivial⟩

theorem a76261 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1906.g76261 ⟨trivial, a76260, trivial⟩

theorem a76262 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1906.g76262 ⟨trivial, a76261, trivial, trivial, trivial⟩

theorem a76263 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1906.g76263 ⟨trivial, a76262, trivial⟩

theorem a76264 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1906.g76264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76265 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1906.g76265 ⟨a76264, a76263, a76259, trivial, trivial, a76258, trivial⟩

theorem a76266 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1906.g76266 ⟨a76265, a76257, trivial, trivial⟩

theorem a76267 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1906.g76267 ⟨a76266, a76251, trivial⟩

theorem a76268 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1906.g76268 ⟨trivial, trivial, trivial⟩

theorem a76269 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1906.g76269 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76270 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1906.g76270 ⟨a76269, a76268, trivial, trivial⟩

theorem a76271 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1906.g76271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76272 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1906.g76272 ⟨a76271, a76270, trivial⟩

theorem a76273 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1906.g76273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76274 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1906.g76274 ⟨a76273, trivial, trivial, trivial⟩

theorem a76275 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1906.g76275 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76276 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1906.g76276 ⟨a76275, a76274, trivial⟩

theorem a76277 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1906.g76277 ⟨trivial, a76276, trivial⟩

theorem a76278 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1906.g76278 ⟨trivial, trivial, trivial, trivial⟩

theorem a76279 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1906.g76279 ⟨trivial, trivial, trivial, trivial⟩

theorem a76280 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1907.g76280 ⟨trivial, trivial, a76279, trivial⟩

theorem a76281 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1907.g76281 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76282 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1907.g76282 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76283 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1907.g76283 ⟨trivial, a76282, trivial⟩

theorem a76284 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1907.g76284 ⟨trivial, a76283, a76281, trivial⟩

theorem a76285 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1907.g76285 ⟨trivial, a76284, trivial⟩

theorem a76286 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1907.g76286 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76287 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block1907.g76287 ⟨a76286, a76285, trivial, a76280, trivial, trivial, a76278, trivial⟩

theorem a76288 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1907.g76288 ⟨a76287, a76277, trivial, trivial, a76272, trivial⟩

theorem a76289 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1907.g76289 ⟨a76288, a76267, trivial⟩

theorem a76290 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1907.g76290 ⟨trivial, trivial, trivial⟩

theorem a76291 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1907.g76291 ⟨trivial, a76290, trivial⟩

theorem a76292 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1907.g76292 ⟨trivial, a76291, trivial⟩

theorem a76293 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1907.g76293 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76294 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1907.g76294 ⟨a76293, trivial⟩

theorem a76295 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1907.g76295 ⟨trivial, a76294, trivial⟩

theorem a76296 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1907.g76296 ⟨trivial, a76295, trivial⟩

theorem a76297 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1907.g76297 ⟨trivial, trivial, trivial, trivial⟩

theorem a76298 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1907.g76298 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76299 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1907.g76299 ⟨a76298, trivial⟩

theorem a76300 : GoodAt (mkPar 12 5) tab12 [4, 3, 2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1907.g76300 ⟨trivial, a76299, trivial⟩

theorem a76301 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1907.g76301 ⟨trivial, trivial, trivial, trivial⟩

theorem a76302 : GoodAt (mkPar 12 5) tab12 [5, 3, 2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1907.g76302 ⟨trivial, a76301, trivial⟩

theorem a76303 : GoodAt (mkPar 12 5) tab12 [6, 3, 2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1907.g76303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76304 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1907.g76304 ⟨a76303, a76302, a76300, trivial, trivial, trivial, a76297, trivial⟩

theorem a76305 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1907.g76305 ⟨a76304, a76296, trivial, trivial, trivial⟩

theorem a76306 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1907.g76306 ⟨a76305, a76292, trivial, trivial⟩

theorem a76307 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1907.g76307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76308 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1907.g76308 ⟨a76307, trivial, trivial, trivial⟩

theorem a76309 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1907.g76309 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76310 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1907.g76310 ⟨a76309, trivial⟩

theorem a76311 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1907.g76311 ⟨trivial, a76310, trivial⟩

theorem a76312 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1907.g76312 ⟨trivial, a76311, trivial⟩

theorem a76313 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1907.g76313 ⟨trivial, a76312, trivial⟩

theorem a76314 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1907.g76314 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76315 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1907.g76315 ⟨a76314, trivial⟩

theorem a76316 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1907.g76316 ⟨trivial, a76315, trivial⟩

theorem a76317 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1907.g76317 ⟨trivial, a76316, trivial⟩

theorem a76318 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1907.g76318 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76319 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1907.g76319 ⟨trivial, a76318, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
