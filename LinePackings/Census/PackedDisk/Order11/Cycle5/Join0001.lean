module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0004
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0005
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0006
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0007
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0000

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a160 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0004.g160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a161 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0004.g161 ⟨a160, trivial, trivial⟩

theorem a162 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0004.g162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a163 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0004.g163 ⟨a162, trivial, trivial, trivial⟩

theorem a164 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g164 ⟨trivial, a163, trivial⟩

theorem a165 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0004.g165 ⟨trivial, a164, trivial, trivial, trivial, a161, trivial⟩

theorem a166 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0004.g166 ⟨a165, a159, trivial, trivial⟩

theorem a167 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g167 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a168 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g168 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a169 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g169 ⟨trivial, a168, trivial⟩

theorem a170 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0004.g170 ⟨trivial, a169, trivial, trivial, a167, trivial⟩

theorem a171 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0004.g171 ⟨a170, a166, trivial⟩

theorem a172 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g172 ⟨trivial, a171, trivial⟩

theorem a173 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a174 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0004.g174 ⟨a173, trivial, trivial⟩

theorem a175 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g175 ⟨trivial, a174, trivial⟩

theorem a176 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0004.g176 ⟨trivial, a175, trivial, trivial⟩

theorem a177 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0004.g177 ⟨trivial, trivial, trivial, a176, trivial⟩

theorem a178 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0004.g178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a179 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0004.g179 ⟨a178, trivial, trivial⟩

theorem a180 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g180 ⟨trivial, a179, trivial⟩

theorem a181 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0004.g181 ⟨trivial, a180, trivial, trivial, trivial⟩

theorem a182 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g182 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a183 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g183 ⟨trivial, a182, trivial⟩

theorem a184 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0004.g184 ⟨trivial, a183, a181, trivial⟩

theorem a185 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g185 ⟨trivial, a184, trivial⟩

theorem a186 : GoodAt (mkPar 11 5) tab11 [0, 6, 6, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g186 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a187 : GoodAt (mkPar 11 5) tab11 [6, 6, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g187 ⟨trivial, a186, trivial⟩

theorem a188 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 191 Block0004.g188 ⟨trivial, a187, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a189 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0004.g189 ⟨a188, a185, trivial, trivial, trivial, trivial, a177, trivial⟩

theorem a190 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0004.g190 ⟨a189, a172, trivial, trivial, a149, trivial⟩

theorem a191 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0004.g191 ⟨a190, a138, trivial⟩

theorem a192 : GoodAt (mkPar 11 5) tab11 [0, 5, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0004.g192 ⟨trivial, trivial, trivial⟩

theorem a193 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g193 ⟨trivial, a192, trivial⟩

theorem a194 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 95 Block0004.g194 ⟨trivial, a193, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a195 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0004.g195 ⟨a194, trivial, trivial⟩

theorem a196 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g196 ⟨trivial, a195, trivial⟩

theorem a197 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a198 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0004.g198 ⟨a197, a196, trivial, trivial, trivial⟩

theorem a199 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0004.g199 ⟨a198, trivial, trivial⟩

theorem a200 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0005.g200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a201 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0005.g201 ⟨a200, trivial, trivial⟩

theorem a202 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g202 ⟨trivial, a201, trivial⟩

theorem a203 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0005.g203 ⟨trivial, a202, trivial, trivial⟩

theorem a204 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g204 ⟨trivial, a203, trivial⟩

theorem a205 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0005.g205 ⟨trivial, a204, trivial, trivial, trivial, trivial⟩

theorem a206 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0005.g206 ⟨a205, a199, trivial⟩

theorem a207 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0005.g207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a208 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0005.g208 ⟨a207, trivial, trivial⟩

theorem a209 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0005.g209 ⟨trivial, trivial, trivial⟩

theorem a210 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g210 ⟨trivial, a209, trivial⟩

theorem a211 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0005.g211 ⟨trivial, a210, trivial, trivial⟩

theorem a212 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g212 ⟨trivial, a211, trivial⟩

theorem a213 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g213 ⟨trivial, a212, trivial⟩

theorem a214 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0005.g214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a215 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0005.g215 ⟨a214, trivial, trivial⟩

theorem a216 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g216 ⟨trivial, a215, trivial⟩

theorem a217 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0005.g217 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a218 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0005.g218 ⟨a217, a216, a213, trivial, trivial, a208, trivial⟩

theorem a219 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0005.g219 ⟨a218, trivial, trivial⟩

theorem a220 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0005.g220 ⟨trivial, trivial, trivial, trivial⟩

theorem a221 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0005.g221 ⟨trivial, trivial, trivial, trivial, a220, trivial⟩

theorem a222 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0005.g222 ⟨a221, a219, trivial⟩

theorem a223 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g223 ⟨trivial, a222, trivial⟩

theorem a224 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0005.g224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a225 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0005.g225 ⟨a224, trivial, trivial⟩

theorem a226 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0005.g226 ⟨trivial, trivial, a225, trivial⟩

theorem a227 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0005.g227 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a228 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0005.g228 ⟨a227, trivial, trivial⟩

theorem a229 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g229 ⟨trivial, a228, trivial⟩

theorem a230 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0005.g230 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a231 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0005.g231 ⟨a230, a229, trivial, trivial⟩

theorem a232 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0005.g232 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a233 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0005.g233 ⟨a232, trivial, trivial⟩

theorem a234 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g234 ⟨trivial, a233, trivial⟩

theorem a235 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0005.g235 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a236 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0005.g236 ⟨a235, a234, trivial, trivial⟩

theorem a237 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g237 ⟨trivial, a236, trivial⟩

theorem a238 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0005.g238 ⟨trivial, a237, a231, trivial⟩

theorem a239 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0005.g239 ⟨trivial, a238, trivial⟩

theorem a240 : GoodAt (mkPar 11 5) tab11 [0, 6, 5, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0006.g240 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a241 : GoodAt (mkPar 11 5) tab11 [6, 5, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g241 ⟨trivial, a240, trivial⟩

theorem a242 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 191 Block0006.g242 ⟨trivial, a241, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a243 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0006.g243 ⟨a242, a239, trivial, trivial, trivial, a226, trivial⟩

theorem a244 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0006.g244 ⟨a243, a223, a206, trivial⟩

theorem a245 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0006.g245 ⟨trivial, trivial, trivial⟩

theorem a246 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g246 ⟨trivial, a245, trivial⟩

theorem a247 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g247 ⟨trivial, a246, trivial⟩

theorem a248 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0006.g248 ⟨trivial, trivial, trivial⟩

theorem a249 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0006.g249 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a250 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0006.g250 ⟨a249, trivial, a248, trivial⟩

theorem a251 : GoodAt (mkPar 11 5) tab11 [3, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0006.g251 ⟨trivial, trivial, trivial⟩

theorem a252 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0006.g252 ⟨trivial, trivial, trivial⟩

theorem a253 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g253 ⟨trivial, a252, trivial⟩

theorem a254 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0006.g254 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a255 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0006.g255 ⟨trivial, trivial, trivial, trivial, trivial, a254, trivial⟩

theorem a256 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0006.g256 ⟨a255, a253, a251, trivial, trivial, a250, trivial⟩

theorem a257 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0006.g257 ⟨a256, a247, trivial, trivial⟩

theorem a258 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g258 ⟨trivial, a257, trivial⟩

theorem a259 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g259 ⟨trivial, trivial, trivial, trivial⟩

theorem a260 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0006.g260 ⟨a259, a258, trivial⟩

theorem a261 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0006.g261 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a262 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g262 ⟨trivial, a261, trivial⟩

theorem a263 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0006.g263 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a264 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g264 ⟨trivial, a263, trivial⟩

theorem a265 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0006.g265 ⟨trivial, trivial, a264, trivial⟩

theorem a266 : GoodAt (mkPar 11 5) tab11 [0, 6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g266 ⟨trivial, trivial, trivial, trivial⟩

theorem a267 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g267 ⟨trivial, a266, trivial⟩

theorem a268 : GoodAt (mkPar 11 5) tab11 [7, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0006.g268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a269 : GoodAt (mkPar 11 5) tab11 [3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0006.g269 ⟨a268, a267, trivial, trivial, trivial, trivial, trivial, a265, trivial⟩

theorem a270 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0006.g270 ⟨a269, trivial, a262, trivial, trivial⟩

theorem a271 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0006.g271 ⟨trivial, trivial, trivial⟩

theorem a272 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g272 ⟨trivial, a271, trivial⟩

theorem a273 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0006.g273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a274 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0006.g274 ⟨a273, a272, trivial, trivial, trivial⟩

theorem a275 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g275 ⟨trivial, a274, trivial⟩

theorem a276 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0006.g276 ⟨trivial, a275, trivial⟩

theorem a277 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0006.g277 ⟨trivial, trivial, trivial, trivial⟩

theorem a278 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0006.g278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a279 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0006.g279 ⟨a278, a277, trivial, trivial⟩

theorem a280 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g280 ⟨trivial, a279, trivial⟩

theorem a281 : GoodAt (mkPar 11 5) tab11 [0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0007.g281 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a282 : GoodAt (mkPar 11 5) tab11 [5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0007.g282 ⟨trivial, trivial, trivial⟩

theorem a283 : GoodAt (mkPar 11 5) tab11 [0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g283 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a284 : GoodAt (mkPar 11 5) tab11 [6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g284 ⟨trivial, a283, trivial⟩

theorem a285 : GoodAt (mkPar 11 5) tab11 [6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 158 Block0007.g285 ⟨trivial, a284, a282, trivial, trivial, trivial, trivial, a281, trivial⟩

theorem a286 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0007.g286 ⟨a285, a280, a276, trivial, trivial, trivial, a270, trivial⟩

theorem a287 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0007.g287 ⟨a286, a260, trivial, trivial⟩

theorem a288 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0007.g288 ⟨trivial, trivial, trivial, trivial⟩

theorem a289 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g289 ⟨trivial, a288, trivial⟩

theorem a290 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0007.g290 ⟨a289, a287, trivial⟩

theorem a291 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g291 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a292 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0007.g292 ⟨trivial, trivial, a291, trivial⟩

theorem a293 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g293 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a294 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0007.g294 ⟨trivial, trivial, trivial, trivial⟩

theorem a295 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 238 Block0007.g295 ⟨trivial, trivial, trivial, a294, trivial, trivial, trivial, a293, trivial⟩

theorem a296 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0007.g296 ⟨a295, a292, trivial, trivial⟩

theorem a297 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0007.g297 ⟨trivial, trivial, trivial, trivial⟩

theorem a298 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0007.g298 ⟨trivial, trivial, trivial⟩

theorem a299 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0007.g299 ⟨trivial, trivial, trivial, trivial⟩

theorem a300 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0007.g300 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a299, trivial⟩

theorem a301 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0007.g301 ⟨a300, a298, trivial, trivial⟩

theorem a302 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g302 ⟨trivial, a301, trivial⟩

theorem a303 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g303 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a304 : GoodAt (mkPar 11 5) tab11 [0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g304 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a305 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g305 ⟨trivial, a304, trivial⟩

theorem a306 : GoodAt (mkPar 11 5) tab11 [3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0007.g306 ⟨trivial, a305, trivial, trivial, trivial, trivial, trivial, a303, trivial⟩

theorem a307 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0007.g307 ⟨a306, a302, a297, trivial, trivial⟩

theorem a308 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g308 ⟨trivial, a307, trivial⟩

theorem a309 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g309 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a310 : GoodAt (mkPar 11 5) tab11 [0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0007.g310 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a311 : GoodAt (mkPar 11 5) tab11 [5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g311 ⟨trivial, a310, trivial⟩

theorem a312 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0007.g312 ⟨trivial, a311, trivial, trivial, trivial, trivial, a309, trivial⟩

theorem a313 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0007.g313 ⟨a312, a308, trivial, trivial, trivial, a296, trivial⟩

theorem a314 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0007.g314 ⟨a313, a290, trivial, trivial⟩

theorem a315 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0007.g315 ⟨trivial, trivial, trivial, trivial⟩

theorem a316 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g316 ⟨trivial, a315, trivial⟩

theorem a317 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0007.g317 ⟨trivial, a316, trivial, trivial⟩

theorem a318 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0007.g318 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a319 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0007.g319 ⟨trivial, a318, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
