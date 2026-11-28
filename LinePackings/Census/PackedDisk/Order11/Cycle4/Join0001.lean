module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0004
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0005
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0006
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0007
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0000

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a160 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a161 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0004.g161 ⟨trivial, trivial, trivial, trivial, trivial, a160, trivial⟩

theorem a162 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0004.g162 ⟨a161, a159, trivial, trivial, trivial⟩

theorem a163 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0004.g163 ⟨a162, a156, trivial⟩

theorem a164 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g164 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a165 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0004.g165 ⟨a164, trivial, trivial, trivial⟩

theorem a166 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a167 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0004.g167 ⟨a166, trivial, trivial, trivial⟩

theorem a168 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g168 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a169 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g169 ⟨trivial, a168, trivial⟩

theorem a170 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g170 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a171 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0004.g171 ⟨a170, a169, trivial, trivial, a167, trivial⟩

theorem a172 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0004.g172 ⟨a171, a165, trivial⟩

theorem a173 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g173 ⟨trivial, a172, trivial⟩

theorem a174 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a175 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0004.g175 ⟨a174, trivial, trivial, trivial, trivial⟩

theorem a176 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0004.g176 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a177 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g177 ⟨trivial, a176, trivial⟩

theorem a178 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 47 Block0004.g178 ⟨trivial, a177, trivial, trivial, trivial, trivial, trivial⟩

theorem a179 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0004.g179 ⟨a178, a175, trivial⟩

theorem a180 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g180 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a181 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g181 ⟨trivial, a180, trivial⟩

theorem a182 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g182 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a183 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0004.g183 ⟨a182, a181, trivial, trivial⟩

theorem a184 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g184 ⟨trivial, a183, trivial⟩

theorem a185 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0004.g185 ⟨trivial, trivial, trivial, trivial⟩

theorem a186 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g186 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a187 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g187 ⟨trivial, a186, trivial⟩

theorem a188 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0004.g188 ⟨trivial, a187, trivial, trivial, trivial, trivial, a185, trivial⟩

theorem a189 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0004.g189 ⟨a188, a184, trivial, trivial, a179, trivial⟩

theorem a190 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0004.g190 ⟨a189, a173, a163, trivial⟩

theorem a191 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0004.g191 ⟨trivial, trivial, trivial⟩

theorem a192 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0004.g192 ⟨trivial, trivial, a191, trivial⟩

theorem a193 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g193 ⟨trivial, a192, trivial⟩

theorem a194 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0004.g194 ⟨a193, a190, trivial⟩

theorem a195 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g195 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a196 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g196 ⟨trivial, a195, trivial⟩

theorem a197 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0004.g197 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a198 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0004.g198 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a197, trivial⟩

theorem a199 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0004.g199 ⟨a198, a196, trivial, trivial, trivial, trivial⟩

theorem a200 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0005.g200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a201 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g201 ⟨trivial, a200, trivial⟩

theorem a202 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0005.g202 ⟨trivial, a201, trivial, trivial, trivial, trivial⟩

theorem a203 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0005.g203 ⟨a202, a199, trivial⟩

theorem a204 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0005.g204 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a205 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0005.g205 ⟨a204, trivial, trivial, trivial, trivial⟩

theorem a206 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0005.g206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a207 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0005.g207 ⟨a206, a205, trivial⟩

theorem a208 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g208 ⟨trivial, a207, trivial⟩

theorem a209 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0005.g209 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a210 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g210 ⟨trivial, a209, trivial⟩

theorem a211 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0005.g211 ⟨trivial, trivial, trivial, trivial⟩

theorem a212 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g212 ⟨trivial, a211, trivial⟩

theorem a213 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0005.g213 ⟨trivial, a212, trivial, trivial, trivial, a210, trivial⟩

theorem a214 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0005.g214 ⟨a213, a208, a203, trivial⟩

theorem a215 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0005.g215 ⟨trivial, trivial, trivial, trivial⟩

theorem a216 : GoodAt (mkPar 11 4) tab11 [1, 3, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g216 ⟨trivial, a215, trivial⟩

theorem a217 : GoodAt (mkPar 11 4) tab11 [3, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0005.g217 ⟨trivial, a216, trivial, trivial⟩

theorem a218 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0005.g218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a219 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0005.g219 ⟨a218, trivial, trivial, trivial, trivial, trivial⟩

theorem a220 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0005.g220 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a221 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0005.g221 ⟨a220, trivial, a219, trivial⟩

theorem a222 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g222 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a223 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0005.g223 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a224 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0005.g224 ⟨a223, trivial, a222, trivial⟩

theorem a225 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g225 ⟨trivial, a224, trivial⟩

theorem a226 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0005.g226 ⟨trivial, trivial, trivial, trivial⟩

theorem a227 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g227 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a228 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g228 ⟨trivial, a227, trivial⟩

theorem a229 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0005.g229 ⟨trivial, a228, trivial, trivial, trivial, a226, trivial⟩

theorem a230 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0005.g230 ⟨a229, a225, trivial, a221, trivial⟩

theorem a231 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g231 ⟨trivial, a230, trivial⟩

theorem a232 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0005.g232 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a233 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0005.g233 ⟨trivial, trivial, a232, trivial⟩

theorem a234 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0005.g234 ⟨trivial, trivial, trivial, trivial⟩

theorem a235 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g235 ⟨trivial, a234, trivial⟩

theorem a236 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0005.g236 ⟨trivial, a235, trivial, a233, trivial⟩

theorem a237 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g237 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a238 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g238 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a239 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g239 ⟨trivial, a238, trivial⟩

theorem a240 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0006.g240 ⟨trivial, a239, trivial, trivial, a237, trivial⟩

theorem a241 : GoodAt (mkPar 11 4) tab11 [5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g241 ⟨trivial, a240, trivial⟩

theorem a242 : GoodAt (mkPar 11 4) tab11 [6, 6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0006.g242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a243 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0006.g243 ⟨a242, a241, trivial, trivial, trivial, trivial, a236, trivial⟩

theorem a244 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 22 Block0006.g244 ⟨a243, a231, trivial, a217, trivial, trivial, a214, trivial⟩

theorem a245 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 2 Block0006.g245 ⟨a244, a194, a148, a147, trivial, a143, trivial⟩

theorem a246 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0006.g246 ⟨a245, a84, trivial, trivial⟩

theorem a247 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g247 ⟨trivial, trivial, trivial, trivial⟩

theorem a248 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g248 ⟨trivial, trivial, trivial, trivial⟩

theorem a249 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0006.g249 ⟨a248, a247, trivial⟩

theorem a250 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g250 ⟨trivial, trivial, trivial, trivial⟩

theorem a251 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0006.g251 ⟨a250, a249, trivial⟩

theorem a252 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g252 ⟨trivial, a251, trivial⟩

theorem a253 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0006.g253 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a254 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g254 ⟨trivial, a253, trivial⟩

theorem a255 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g255 ⟨trivial, a254, trivial⟩

theorem a256 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0006.g256 ⟨trivial, trivial, trivial⟩

theorem a257 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0006.g257 ⟨trivial, trivial, a256, trivial⟩

theorem a258 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g258 ⟨trivial, a257, trivial⟩

theorem a259 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g259 ⟨trivial, trivial, trivial, trivial⟩

theorem a260 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0006.g260 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a259, trivial⟩

theorem a261 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0006.g261 ⟨a260, a258, trivial, trivial, trivial, a255, trivial⟩

theorem a262 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0006.g262 ⟨a261, a252, trivial, trivial⟩

theorem a263 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g263 ⟨trivial, trivial, trivial, trivial⟩

theorem a264 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g264 ⟨trivial, a263, trivial⟩

theorem a265 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0006.g265 ⟨a264, a262, trivial⟩

theorem a266 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0006.g266 ⟨a265, a246, trivial⟩

theorem a267 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0006.g267 ⟨trivial, trivial, trivial⟩

theorem a268 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0006.g268 ⟨trivial, trivial, trivial, trivial, a267, trivial⟩

theorem a269 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0006.g269 ⟨a268, trivial, trivial, trivial⟩

theorem a270 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g270 ⟨trivial, a269, trivial⟩

theorem a271 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0006.g271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a272 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0006.g272 ⟨a271, trivial, trivial, trivial, trivial⟩

theorem a273 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0006.g273 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a274 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g274 ⟨trivial, a273, trivial⟩

theorem a275 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0006.g275 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a276 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0006.g276 ⟨a275, a274, trivial, trivial, a272, trivial⟩

theorem a277 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0006.g277 ⟨a276, a270, trivial, trivial⟩

theorem a278 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g278 ⟨trivial, trivial, trivial, trivial⟩

theorem a279 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g279 ⟨trivial, a278, trivial⟩

theorem a280 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0007.g280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a281 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0007.g281 ⟨a280, a279, trivial, trivial⟩

theorem a282 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g282 ⟨trivial, a281, trivial⟩

theorem a283 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0007.g283 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a284 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0007.g284 ⟨trivial, trivial, trivial, trivial, trivial, a283, trivial⟩

theorem a285 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0007.g285 ⟨a284, a282, trivial, trivial, trivial⟩

theorem a286 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0007.g286 ⟨a285, a277, trivial⟩

theorem a287 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0007.g287 ⟨trivial, trivial, trivial⟩

theorem a288 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0007.g288 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a289 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0007.g289 ⟨a288, trivial, a287, trivial⟩

theorem a290 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0007.g290 ⟨a289, a286, trivial⟩

theorem a291 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0007.g291 ⟨trivial, trivial, trivial⟩

theorem a292 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0007.g292 ⟨a291, a290, trivial⟩

theorem a293 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g293 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a294 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0007.g294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a295 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0007.g295 ⟨a294, trivial, trivial, trivial, trivial, trivial⟩

theorem a296 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g296 ⟨trivial, a295, trivial⟩

theorem a297 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0007.g297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a298 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0007.g298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a299 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g299 ⟨trivial, a298, trivial⟩

theorem a300 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0007.g300 ⟨trivial, a299, trivial, trivial, trivial, trivial, a297, trivial⟩

theorem a301 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0007.g301 ⟨a300, a296, a293, trivial, trivial⟩

theorem a302 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0007.g302 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a303 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0007.g303 ⟨a302, a301, trivial⟩

theorem a304 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0007.g304 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a305 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0007.g305 ⟨a304, a303, trivial⟩

theorem a306 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0007.g306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a307 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0007.g307 ⟨a306, trivial, trivial, trivial, trivial, trivial⟩

theorem a308 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g308 ⟨trivial, a307, trivial⟩

theorem a309 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0007.g309 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a310 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0007.g310 ⟨trivial, trivial, trivial, trivial, trivial, a309, trivial⟩

theorem a311 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0007.g311 ⟨a310, a308, trivial, trivial, trivial⟩

theorem a312 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0007.g312 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a313 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0007.g313 ⟨a312, a311, trivial⟩

theorem a314 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0007.g314 ⟨trivial, trivial, trivial⟩

theorem a315 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g315 ⟨trivial, a314, trivial⟩

theorem a316 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0007.g316 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a317 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0007.g317 ⟨a316, a315, a313, trivial⟩

theorem a318 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g318 ⟨trivial, a317, trivial⟩

theorem a319 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 6, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0007.g319 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
