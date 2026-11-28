module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0004
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0005
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0006
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0007
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0000

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a160 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0004.g160 ⟨trivial, trivial, trivial, trivial, a159, trivial⟩

theorem a161 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0004.g161 ⟨a160, a155, a153, trivial⟩

theorem a162 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0004.g162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a163 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0004.g163 ⟨a162, trivial, trivial, trivial, trivial, trivial⟩

theorem a164 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0004.g164 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a165 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g165 ⟨trivial, a164, trivial⟩

theorem a166 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a167 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0004.g167 ⟨trivial, trivial, trivial, trivial, trivial, a166, trivial⟩

theorem a168 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0004.g168 ⟨a167, a165, trivial, trivial, a163, trivial⟩

theorem a169 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a170 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0004.g170 ⟨trivial, trivial, trivial, trivial, trivial, a169, trivial⟩

theorem a171 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0004.g171 ⟨a170, a168, trivial⟩

theorem a172 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g172 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a173 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g173 ⟨trivial, a172, trivial⟩

theorem a174 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0004.g174 ⟨trivial, a173, trivial, trivial⟩

theorem a175 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0004.g175 ⟨trivial, trivial, trivial, trivial⟩

theorem a176 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g176 ⟨trivial, a175, trivial⟩

theorem a177 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0004.g177 ⟨trivial, a176, trivial, trivial, trivial, a174, trivial⟩

theorem a178 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0004.g178 ⟨a177, trivial, a171, trivial⟩

theorem a179 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g179 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a180 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0004.g180 ⟨trivial, trivial, a179, trivial⟩

theorem a181 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0004.g181 ⟨trivial, trivial, trivial⟩

theorem a182 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0004.g182 ⟨trivial, trivial, trivial⟩

theorem a183 : GoodAt (mkPar 10 4) tab10 [2, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g183 ⟨trivial, a182, trivial⟩

theorem a184 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0004.g184 ⟨trivial, a183, trivial, a181, trivial⟩

theorem a185 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g185 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a186 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0004.g186 ⟨trivial, trivial, trivial, trivial, a185, trivial⟩

theorem a187 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g187 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a188 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g188 ⟨trivial, a187, trivial⟩

theorem a189 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g189 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a190 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0004.g190 ⟨a189, a188, a186, trivial⟩

theorem a191 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g191 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a192 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0004.g192 ⟨trivial, trivial, trivial, trivial, a191, trivial⟩

theorem a193 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0004.g193 ⟨a192, a190, trivial⟩

theorem a194 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g194 ⟨trivial, a193, trivial⟩

theorem a195 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a196 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0004.g196 ⟨trivial, trivial, trivial, trivial, trivial, a195, trivial⟩

theorem a197 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0004.g197 ⟨trivial, trivial, a196, trivial⟩

theorem a198 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0004.g198 ⟨trivial, trivial, trivial, trivial⟩

theorem a199 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g199 ⟨trivial, a198, trivial⟩

theorem a200 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0005.g200 ⟨trivial, a199, trivial, a197, trivial⟩

theorem a201 : GoodAt (mkPar 10 4) tab10 [4, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g201 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a202 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0005.g202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a203 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0005.g203 ⟨trivial, trivial, trivial, a202, trivial⟩

theorem a204 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0005.g204 ⟨trivial, trivial, a203, trivial⟩

theorem a205 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g205 ⟨trivial, a204, trivial⟩

theorem a206 : GoodAt (mkPar 10 4) tab10 [0, 7, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g206 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a207 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0005.g207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a206, trivial⟩

theorem a208 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0005.g208 ⟨a207, a205, trivial, a201, trivial, trivial, trivial, a200, trivial⟩

theorem a209 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0005.g209 ⟨a208, a194, a184, a180, trivial, trivial, a178, trivial⟩

theorem a210 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0005.g210 ⟨a209, a161, trivial, trivial⟩

theorem a211 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g211 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a212 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g212 ⟨trivial, a211, trivial⟩

theorem a213 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0005.g213 ⟨a212, trivial⟩

theorem a214 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g214 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a215 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g215 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a216 : GoodAt (mkPar 10 4) tab10 [1, 1, 2, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g216 ⟨trivial, a215, trivial⟩

theorem a217 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0005.g217 ⟨trivial, a216, a214, trivial⟩

theorem a218 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0005.g218 ⟨a217, a213, trivial⟩

theorem a219 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0005.g219 ⟨trivial, trivial, trivial⟩

theorem a220 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0005.g220 ⟨trivial, trivial, a219, trivial⟩

theorem a221 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0005.g221 ⟨trivial, trivial, trivial⟩

theorem a222 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g222 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a223 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0005.g223 ⟨a222, a221, a220, trivial⟩

theorem a224 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g224 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a225 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0005.g225 ⟨a224, trivial, trivial, trivial, trivial⟩

theorem a226 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0005.g226 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a227 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0005.g227 ⟨a226, trivial, trivial, trivial, trivial, trivial⟩

theorem a228 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0005.g228 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a229 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0005.g229 ⟨a228, trivial, trivial, trivial, a227, trivial⟩

theorem a230 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0005.g230 ⟨a229, a225, trivial⟩

theorem a231 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0005.g231 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a232 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0005.g232 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a233 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g233 ⟨trivial, a232, trivial⟩

theorem a234 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0005.g234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a235 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0005.g235 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a234, trivial⟩

theorem a236 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0005.g236 ⟨a235, a233, a231, trivial⟩

theorem a237 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0005.g237 ⟨trivial, trivial, trivial, trivial⟩

theorem a238 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g238 ⟨trivial, a237, trivial⟩

theorem a239 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0005.g239 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a240 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0006.g240 ⟨trivial, trivial, trivial, trivial, trivial, a239, trivial⟩

theorem a241 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0006.g241 ⟨a240, a238, trivial, trivial, a236, trivial⟩

theorem a242 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0006.g242 ⟨a241, a230, trivial⟩

theorem a243 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0006.g243 ⟨trivial, trivial, trivial⟩

theorem a244 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g244 ⟨trivial, a243, trivial⟩

theorem a245 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0006.g245 ⟨a244, a242, trivial⟩

theorem a246 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0006.g246 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a247 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0006.g247 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a248 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0006.g248 ⟨a247, trivial, trivial, trivial, a246, trivial⟩

theorem a249 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0006.g249 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a250 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0006.g250 ⟨trivial, trivial, trivial, trivial, trivial, a249, trivial⟩

theorem a251 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0006.g251 ⟨a250, a248, trivial⟩

theorem a252 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0006.g252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a253 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0006.g253 ⟨trivial, trivial, a252, trivial⟩

theorem a254 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g254 ⟨trivial, trivial, trivial, trivial⟩

theorem a255 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g255 ⟨trivial, a254, trivial⟩

theorem a256 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0006.g256 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a257 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0006.g257 ⟨a256, a255, trivial, trivial, trivial, trivial, a253, trivial⟩

theorem a258 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0006.g258 ⟨a257, trivial, a251, trivial⟩

theorem a259 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g259 ⟨trivial, trivial, trivial, trivial⟩

theorem a260 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0006.g260 ⟨trivial, trivial, a259, trivial⟩

theorem a261 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g261 ⟨trivial, trivial, trivial, trivial⟩

theorem a262 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0006.g262 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a263 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0006.g263 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a264 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0006.g264 ⟨a263, trivial, a262, trivial⟩

theorem a265 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g265 ⟨trivial, trivial, trivial, trivial⟩

theorem a266 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g266 ⟨trivial, a265, trivial⟩

theorem a267 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0006.g267 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a268 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0006.g268 ⟨trivial, trivial, trivial, trivial, trivial, a267, trivial⟩

theorem a269 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0006.g269 ⟨a268, a266, a264, trivial⟩

theorem a270 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g270 ⟨trivial, a269, trivial⟩

theorem a271 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0006.g271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a272 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0006.g272 ⟨trivial, trivial, a271, trivial⟩

theorem a273 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g273 ⟨trivial, trivial, trivial, trivial⟩

theorem a274 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g274 ⟨trivial, a273, trivial⟩

theorem a275 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0006.g275 ⟨trivial, a274, trivial, a272, trivial⟩

theorem a276 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0006.g276 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a277 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0006.g277 ⟨trivial, trivial, trivial, a276, trivial⟩

theorem a278 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g278 ⟨trivial, a277, trivial⟩

theorem a279 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0006.g279 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a280 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0007.g280 ⟨a279, a278, trivial, trivial, trivial, trivial, a275, trivial⟩

theorem a281 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0007.g281 ⟨a280, a270, a261, a260, trivial, trivial, a258, trivial⟩

theorem a282 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0007.g282 ⟨a281, a245, a223, trivial, trivial⟩

theorem a283 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0007.g283 ⟨trivial, trivial, trivial⟩

theorem a284 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g284 ⟨trivial, a283, trivial⟩

theorem a285 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0007.g285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a286 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0007.g286 ⟨a285, a284, trivial, trivial, trivial⟩

theorem a287 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g287 ⟨trivial, a286, trivial⟩

theorem a288 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0007.g288 ⟨a287, a282, trivial⟩

theorem a289 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0007.g289 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a290 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0007.g290 ⟨trivial, trivial, trivial, a289, trivial⟩

theorem a291 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g291 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a292 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0007.g292 ⟨trivial, trivial, trivial, trivial, a291, trivial⟩

theorem a293 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0007.g293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a294 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0007.g294 ⟨a293, a292, trivial⟩

theorem a295 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0007.g295 ⟨trivial, trivial, trivial, trivial⟩

theorem a296 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0007.g296 ⟨trivial, trivial, trivial, trivial, a295, trivial⟩

theorem a297 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0007.g297 ⟨a296, a294, trivial⟩

theorem a298 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g298 ⟨trivial, a297, trivial⟩

theorem a299 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0007.g299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a300 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g300 ⟨trivial, a299, trivial⟩

theorem a301 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0007.g301 ⟨trivial, trivial, a300, trivial⟩

theorem a302 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0007.g302 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a303 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0007.g303 ⟨trivial, trivial, a302, trivial⟩

theorem a304 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0007.g304 ⟨trivial, trivial, a303, trivial⟩

theorem a305 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g305 ⟨trivial, a304, trivial⟩

theorem a306 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0007.g306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a307 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0007.g307 ⟨a306, a305, trivial, trivial, trivial, trivial, trivial, a301, trivial⟩

theorem a308 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0007.g308 ⟨a307, a298, a290, trivial, trivial⟩

theorem a309 : GoodAt (mkPar 10 4) tab10 [2, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0007.g309 ⟨trivial, trivial, trivial⟩

theorem a310 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g310 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a311 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0007.g311 ⟨trivial, trivial, trivial⟩

theorem a312 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0007.g312 ⟨trivial, trivial, a311, trivial⟩

theorem a313 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0007.g313 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a314 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0007.g314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a315 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0007.g315 ⟨a314, trivial, a313, trivial⟩

theorem a316 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g316 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a317 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0007.g317 ⟨trivial, trivial, trivial, trivial, trivial, a316, trivial⟩

theorem a318 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0007.g318 ⟨a317, trivial, a315, trivial⟩

theorem a319 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g319 ⟨trivial, a318, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
