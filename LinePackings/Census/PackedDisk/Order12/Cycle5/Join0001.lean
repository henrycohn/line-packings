module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0004
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0005
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0006
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0007
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0000

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a160 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a161 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0004.g161 ⟨a160, trivial, a159, trivial⟩

theorem a162 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0004.g162 ⟨trivial, trivial, trivial, trivial⟩

theorem a163 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g163 ⟨trivial, a162, trivial⟩

theorem a164 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g164 ⟨trivial, a163, trivial⟩

theorem a165 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0004.g165 ⟨trivial, trivial, trivial⟩

theorem a166 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0004.g166 ⟨a165, trivial⟩

theorem a167 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g167 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a168 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0004.g168 ⟨trivial, trivial, trivial, trivial, trivial, a167, trivial⟩

theorem a169 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0004.g169 ⟨a168, a166, a164, trivial, trivial, a161, trivial⟩

theorem a170 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0004.g170 ⟨a169, a158, trivial, trivial⟩

theorem a171 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0004.g171 ⟨trivial, trivial, trivial⟩

theorem a172 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g172 ⟨trivial, a171, trivial⟩

theorem a173 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g173 ⟨trivial, a172, trivial⟩

theorem a174 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0004.g174 ⟨trivial, trivial, trivial⟩

theorem a175 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a176 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0004.g176 ⟨a175, trivial, a174, trivial⟩

theorem a177 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0004.g177 ⟨trivial, trivial, trivial⟩

theorem a178 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g178 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a179 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0004.g179 ⟨trivial, trivial, trivial, trivial, trivial, a178, trivial⟩

theorem a180 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 22 Block0004.g180 ⟨a179, trivial, a177, trivial, trivial, a176, trivial⟩

theorem a181 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0004.g181 ⟨a180, a173, trivial, trivial⟩

theorem a182 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g182 ⟨trivial, a181, trivial⟩

theorem a183 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0004.g183 ⟨trivial, trivial, trivial, trivial⟩

theorem a184 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0004.g184 ⟨trivial, trivial, a183, trivial⟩

theorem a185 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0004.g185 ⟨a184, a182, a170, trivial⟩

theorem a186 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0004.g186 ⟨a185, a155, trivial⟩

theorem a187 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0004.g187 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a188 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0004.g188 ⟨a187, trivial, trivial, trivial⟩

theorem a189 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g189 ⟨trivial, a188, trivial⟩

theorem a190 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g190 ⟨trivial, a189, trivial⟩

theorem a191 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g191 ⟨trivial, a190, trivial⟩

theorem a192 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0004.g192 ⟨trivial, trivial, trivial⟩

theorem a193 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g193 ⟨trivial, a192, trivial⟩

theorem a194 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g194 ⟨trivial, a193, trivial⟩

theorem a195 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g195 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a196 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g196 ⟨trivial, a195, trivial⟩

theorem a197 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g197 ⟨trivial, a196, trivial⟩

theorem a198 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g198 ⟨trivial, a197, trivial⟩

theorem a199 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0004.g199 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a200 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0005.g200 ⟨a199, trivial, trivial, trivial, a198, trivial⟩

theorem a201 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0005.g201 ⟨a200, a194, trivial, a191, trivial⟩

theorem a202 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g202 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a203 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g203 ⟨trivial, a202, trivial⟩

theorem a204 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0005.g204 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a205 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0005.g205 ⟨a204, a203, trivial, trivial, trivial, trivial⟩

theorem a206 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g206 ⟨trivial, a205, trivial⟩

theorem a207 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g207 ⟨trivial, a206, trivial⟩

theorem a208 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g208 ⟨trivial, a207, trivial⟩

theorem a209 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a210 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g210 ⟨trivial, a209, trivial⟩

theorem a211 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g211 ⟨trivial, a210, trivial⟩

theorem a212 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g212 ⟨trivial, a211, trivial⟩

theorem a213 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g213 ⟨trivial, a212, trivial⟩

theorem a214 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0005.g214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a215 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g215 ⟨trivial, a214, trivial⟩

theorem a216 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g216 ⟨trivial, a215, trivial⟩

theorem a217 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g217 ⟨trivial, a216, trivial⟩

theorem a218 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0005.g218 ⟨trivial, trivial, trivial, trivial, trivial, a217, trivial⟩

theorem a219 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0005.g219 ⟨a218, a213, trivial, trivial, a208, trivial⟩

theorem a220 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0005.g220 ⟨a219, a201, trivial⟩

theorem a221 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0005.g221 ⟨trivial, trivial, trivial⟩

theorem a222 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g222 ⟨trivial, a221, trivial⟩

theorem a223 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g223 ⟨trivial, a222, trivial⟩

theorem a224 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0005.g224 ⟨a223, trivial⟩

theorem a225 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g225 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a226 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0005.g226 ⟨trivial, trivial, trivial, trivial⟩

theorem a227 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0005.g227 ⟨trivial, trivial, trivial, trivial⟩

theorem a228 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g228 ⟨trivial, a227, trivial⟩

theorem a229 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0005.g229 ⟨trivial, a228, a226, trivial⟩

theorem a230 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g230 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a231 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0005.g231 ⟨trivial, trivial, trivial, trivial⟩

theorem a232 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0005.g232 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a233 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 94 Block0005.g233 ⟨a232, trivial, a231, trivial, trivial, trivial, trivial, a230, trivial⟩

theorem a234 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0005.g234 ⟨a233, a229, trivial, a225, trivial, trivial⟩

theorem a235 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0005.g235 ⟨trivial, trivial, trivial, trivial⟩

theorem a236 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g236 ⟨trivial, a235, trivial⟩

theorem a237 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0005.g237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a238 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0005.g238 ⟨a237, a236, trivial, trivial, trivial, trivial⟩

theorem a239 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g239 ⟨trivial, a238, trivial⟩

theorem a240 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0006.g240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a241 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0006.g241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a242 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g242 ⟨trivial, a241, trivial⟩

theorem a243 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0006.g243 ⟨trivial, a242, trivial, trivial, trivial, trivial, a240, trivial⟩

theorem a244 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0006.g244 ⟨a243, a239, trivial, a234, trivial⟩

theorem a245 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0006.g245 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a246 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g246 ⟨trivial, a245, trivial⟩

theorem a247 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0006.g247 ⟨trivial, a246, trivial, trivial, trivial, trivial⟩

theorem a248 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0006.g248 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a249 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g249 ⟨trivial, a248, trivial⟩

theorem a250 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0006.g250 ⟨trivial, a249, trivial, trivial, a247, trivial⟩

theorem a251 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0006.g251 ⟨a250, a244, trivial⟩

theorem a252 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0006.g252 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a253 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g253 ⟨trivial, a252, trivial⟩

theorem a254 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0006.g254 ⟨trivial, a253, trivial, trivial, trivial, trivial⟩

theorem a255 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0006.g255 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a256 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g256 ⟨trivial, a255, trivial⟩

theorem a257 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0006.g257 ⟨trivial, a256, trivial, trivial, trivial, trivial⟩

theorem a258 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g258 ⟨trivial, a257, trivial⟩

theorem a259 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0006.g259 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a260 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0006.g260 ⟨a259, a258, a254, trivial⟩

theorem a261 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0006.g261 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a262 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0006.g262 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a263 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g263 ⟨trivial, a262, trivial⟩

theorem a264 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0006.g264 ⟨trivial, a263, a261, trivial⟩

theorem a265 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g265 ⟨trivial, a264, trivial⟩

theorem a266 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g266 ⟨trivial, trivial, trivial, trivial⟩

theorem a267 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0006.g267 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a266, trivial⟩

theorem a268 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0006.g268 ⟨a267, a265, trivial, trivial, trivial, trivial, a260, trivial⟩

theorem a269 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0006.g269 ⟨a268, trivial, a251, trivial⟩

theorem a270 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g270 ⟨trivial, trivial, trivial, trivial⟩

theorem a271 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g271 ⟨trivial, trivial, trivial, trivial⟩

theorem a272 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g272 ⟨trivial, a271, trivial⟩

theorem a273 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0006.g273 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a274 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0006.g274 ⟨a273, a272, trivial, a270, trivial⟩

theorem a275 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g275 ⟨trivial, trivial, trivial, trivial⟩

theorem a276 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0006.g276 ⟨trivial, trivial, trivial, trivial, a275, trivial⟩

theorem a277 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0006.g277 ⟨a276, a274, trivial⟩

theorem a278 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0006.g278 ⟨trivial, trivial, trivial⟩

theorem a279 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0006.g279 ⟨trivial, trivial, trivial⟩

theorem a280 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g280 ⟨trivial, a279, trivial⟩

theorem a281 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0007.g281 ⟨trivial, a280, trivial, trivial⟩

theorem a282 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0007.g282 ⟨trivial, trivial, trivial⟩

theorem a283 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g283 ⟨trivial, a282, trivial⟩

theorem a284 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 8 Block0007.g284 ⟨trivial, a283, a281, a278, trivial⟩

theorem a285 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0007.g285 ⟨trivial, trivial, trivial, trivial⟩

theorem a286 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0007.g286 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a287 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0007.g287 ⟨a286, a285, trivial, trivial, trivial⟩

theorem a288 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g288 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a289 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g289 ⟨trivial, a288, trivial⟩

theorem a290 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0007.g290 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a291 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0007.g291 ⟨trivial, trivial, trivial, trivial, trivial, a290, trivial⟩

theorem a292 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0007.g292 ⟨a291, a289, trivial, a287, trivial⟩

theorem a293 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0007.g293 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a294 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0007.g294 ⟨trivial, trivial, trivial, trivial, a293, trivial⟩

theorem a295 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0007.g295 ⟨a294, a292, trivial⟩

theorem a296 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0007.g296 ⟨trivial, trivial, trivial, trivial⟩

theorem a297 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g297 ⟨trivial, a296, trivial⟩

theorem a298 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g298 ⟨trivial, a297, trivial⟩

theorem a299 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0007.g299 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a300 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0007.g300 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a301 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g301 ⟨trivial, a300, trivial⟩

theorem a302 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0007.g302 ⟨trivial, a301, a299, trivial⟩

theorem a303 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0007.g303 ⟨trivial, trivial, trivial, trivial⟩

theorem a304 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g304 ⟨trivial, a303, trivial⟩

theorem a305 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0007.g305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a306 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0007.g306 ⟨a305, a304, trivial, trivial, trivial, a302, trivial⟩

theorem a307 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0007.g307 ⟨a306, a298, a295, trivial⟩

theorem a308 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g308 ⟨trivial, a307, trivial⟩

theorem a309 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0007.g309 ⟨trivial, trivial, trivial, trivial⟩

theorem a310 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 47 Block0007.g310 ⟨trivial, a309, trivial, trivial, trivial, trivial, trivial⟩

theorem a311 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0007.g311 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a312 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g312 ⟨trivial, a311, trivial⟩

theorem a313 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0007.g313 ⟨trivial, a312, trivial, trivial, a310, trivial⟩

theorem a314 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a315 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g315 ⟨trivial, a314, trivial⟩

theorem a316 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0007.g316 ⟨trivial, a315, a313, trivial⟩

theorem a317 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g317 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a318 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g318 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a319 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g319 ⟨trivial, a318, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
