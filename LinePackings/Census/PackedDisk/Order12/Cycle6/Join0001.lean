module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0004
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0005
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0006
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0007
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Join0000

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6

theorem a160 : GoodAt (mkPar 12 6) tab12 [1, 0, 5, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g160 ⟨trivial, a159, trivial⟩

theorem a161 : GoodAt (mkPar 12 6) tab12 [2, 0, 5, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g161 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a162 : GoodAt (mkPar 12 6) tab12 [0, 5, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0004.g162 ⟨a161, a160, trivial, trivial⟩

theorem a163 : GoodAt (mkPar 12 6) tab12 [5, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g163 ⟨trivial, a162, trivial⟩

theorem a164 : GoodAt (mkPar 12 6) tab12 [0, 3, 0, 6, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g164 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a165 : GoodAt (mkPar 12 6) tab12 [3, 0, 6, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0004.g165 ⟨trivial, a164, trivial⟩

theorem a166 : GoodAt (mkPar 12 6) tab12 [0, 6, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0004.g166 ⟨trivial, a165, trivial, trivial, trivial, trivial⟩

theorem a167 : GoodAt (mkPar 12 6) tab12 [0, 6, 6, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0004.g167 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a168 : GoodAt (mkPar 12 6) tab12 [6, 6, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0004.g168 ⟨a167, trivial⟩

theorem a169 : GoodAt (mkPar 12 6) tab12 [0, 7, 6, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0004.g169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a170 : GoodAt (mkPar 12 6) tab12 [7, 6, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0004.g170 ⟨a169, trivial⟩

theorem a171 : GoodAt (mkPar 12 6) tab12 [6, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0004.g171 ⟨a170, a168, trivial, trivial, trivial, trivial, trivial, a166, trivial⟩

theorem a172 : GoodAt (mkPar 12 6) tab12 [5, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0004.g172 ⟨a171, a163, a158, trivial, trivial, trivial, a154, trivial⟩

theorem a173 : GoodAt (mkPar 12 6) tab12 [3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0004.g173 ⟨a172, a141, trivial, trivial, trivial, a129, trivial⟩

theorem a174 : GoodAt (mkPar 12 6) tab12 [1, 0] :=
  good_split _ _ 300 _ 4 6 Block0004.g174 ⟨a173, trivial, trivial, a99, trivial⟩

theorem a175 : GoodAt (mkPar 12 6) tab12 [0] :=
  good_split _ _ 300 _ 2 0 Block0004.g175 ⟨a174, a28, trivial⟩

theorem a176 : GoodAt (mkPar 12 6) tab12 [0, 2, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0004.g176 ⟨trivial, trivial, trivial⟩

theorem a177 : GoodAt (mkPar 12 6) tab12 [0, 3, 2, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0004.g177 ⟨trivial, trivial, trivial⟩

theorem a178 : GoodAt (mkPar 12 6) tab12 [3, 2, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0004.g178 ⟨trivial, a177, trivial⟩

theorem a179 : GoodAt (mkPar 12 6) tab12 [4, 2, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0004.g179 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a180 : GoodAt (mkPar 12 6) tab12 [2, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0004.g180 ⟨a179, a178, trivial, trivial, a176, trivial⟩

theorem a181 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0004.g181 ⟨a180, trivial, trivial, trivial⟩

theorem a182 : GoodAt (mkPar 12 6) tab12 [0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0004.g182 ⟨a181, trivial, trivial⟩

theorem a183 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0004.g183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a184 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0004.g184 ⟨a183, trivial, trivial, trivial, trivial⟩

theorem a185 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0004.g185 ⟨a184, trivial, trivial⟩

theorem a186 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0004.g186 ⟨trivial, trivial, trivial⟩

theorem a187 : GoodAt (mkPar 12 6) tab12 [2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0004.g187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a188 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0004.g188 ⟨a187, a186, trivial, trivial⟩

theorem a189 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0004.g189 ⟨trivial, trivial, trivial⟩

theorem a190 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0004.g190 ⟨trivial, a189, trivial⟩

theorem a191 : GoodAt (mkPar 12 6) tab12 [0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0004.g191 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a192 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block0004.g192 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a191, trivial⟩

theorem a193 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0004.g193 ⟨a192, a190, trivial, trivial, a188, trivial⟩

theorem a194 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0004.g194 ⟨a193, a185, trivial⟩

theorem a195 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0004.g195 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a196 : GoodAt (mkPar 12 6) tab12 [0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0004.g196 ⟨a195, trivial, trivial⟩

theorem a197 : GoodAt (mkPar 12 6) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0004.g197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a198 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0004.g198 ⟨a197, trivial, trivial, trivial⟩

theorem a199 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0004.g199 ⟨trivial, trivial, trivial⟩

theorem a200 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g200 ⟨trivial, a199, trivial⟩

theorem a201 : GoodAt (mkPar 12 6) tab12 [0, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0005.g201 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a202 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0005.g202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a201, trivial⟩

theorem a203 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0005.g203 ⟨a202, a200, trivial, trivial, a198, trivial⟩

theorem a204 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0005.g204 ⟨a203, a196, trivial⟩

theorem a205 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g205 ⟨trivial, a204, trivial⟩

theorem a206 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0005.g206 ⟨trivial, trivial, trivial⟩

theorem a207 : GoodAt (mkPar 12 6) tab12 [1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g207 ⟨trivial, a206, trivial⟩

theorem a208 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0005.g208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a209 : GoodAt (mkPar 12 6) tab12 [0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0005.g209 ⟨a208, a207, trivial, trivial⟩

theorem a210 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0005.g210 ⟨trivial, trivial, trivial⟩

theorem a211 : GoodAt (mkPar 12 6) tab12 [1, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g211 ⟨trivial, a210, trivial⟩

theorem a212 : GoodAt (mkPar 12 6) tab12 [2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0005.g212 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a213 : GoodAt (mkPar 12 6) tab12 [0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0005.g213 ⟨a212, a211, trivial, trivial⟩

theorem a214 : GoodAt (mkPar 12 6) tab12 [5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g214 ⟨trivial, a213, trivial⟩

theorem a215 : GoodAt (mkPar 12 6) tab12 [0, 6, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0005.g215 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a216 : GoodAt (mkPar 12 6) tab12 [0, 6, 6, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0005.g216 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a217 : GoodAt (mkPar 12 6) tab12 [6, 6, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g217 ⟨trivial, a216, trivial⟩

theorem a218 : GoodAt (mkPar 12 6) tab12 [6, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0005.g218 ⟨trivial, a217, trivial, trivial, trivial, trivial, trivial, a215, trivial⟩

theorem a219 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0005.g219 ⟨a218, a214, trivial, trivial, trivial, trivial, a209, trivial⟩

theorem a220 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0005.g220 ⟨a219, a205, trivial, trivial, a194, trivial⟩

theorem a221 : GoodAt (mkPar 12 6) tab12 [0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0005.g221 ⟨a220, a182, trivial⟩

theorem a222 : GoodAt (mkPar 12 6) tab12 [2, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0005.g222 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a223 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0005.g223 ⟨a222, trivial, trivial, trivial⟩

theorem a224 : GoodAt (mkPar 12 6) tab12 [0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0005.g224 ⟨a223, trivial, trivial⟩

theorem a225 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0005.g225 ⟨trivial, trivial, trivial⟩

theorem a226 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0005.g226 ⟨trivial, trivial, trivial, trivial⟩

theorem a227 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0005.g227 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a228 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0005.g228 ⟨a227, trivial, trivial, trivial, a226, trivial⟩

theorem a229 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0005.g229 ⟨a228, a225, trivial⟩

theorem a230 : GoodAt (mkPar 12 6) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0005.g230 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a231 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0005.g231 ⟨a230, trivial, trivial, trivial⟩

theorem a232 : GoodAt (mkPar 12 6) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0005.g232 ⟨trivial, trivial, trivial⟩

theorem a233 : GoodAt (mkPar 12 6) tab12 [4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g233 ⟨trivial, a232, trivial⟩

theorem a234 : GoodAt (mkPar 12 6) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0005.g234 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a235 : GoodAt (mkPar 12 6) tab12 [5, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0005.g235 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a234, trivial⟩

theorem a236 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0005.g236 ⟨a235, a233, trivial, trivial, trivial, a231, trivial⟩

theorem a237 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0005.g237 ⟨a236, trivial, trivial, a229, trivial⟩

theorem a238 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0005.g238 ⟨a237, a224, trivial⟩

theorem a239 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0005.g239 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a240 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0006.g240 ⟨a239, trivial, trivial⟩

theorem a241 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0006.g241 ⟨trivial, trivial, trivial, trivial⟩

theorem a242 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0006.g242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a243 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0006.g243 ⟨a242, trivial, trivial, trivial, a241, trivial⟩

theorem a244 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0006.g244 ⟨a243, trivial, trivial⟩

theorem a245 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0006.g245 ⟨trivial, a244, trivial⟩

theorem a246 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0006.g246 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a247 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0006.g247 ⟨a246, trivial, trivial, trivial⟩

theorem a248 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0006.g248 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a249 : GoodAt (mkPar 12 6) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0006.g249 ⟨a248, trivial, trivial, trivial⟩

theorem a250 : GoodAt (mkPar 12 6) tab12 [4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0006.g250 ⟨trivial, a249, trivial⟩

theorem a251 : GoodAt (mkPar 12 6) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0006.g251 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a252 : GoodAt (mkPar 12 6) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0006.g252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a253 : GoodAt (mkPar 12 6) tab12 [6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0006.g253 ⟨trivial, a252, trivial⟩

theorem a254 : GoodAt (mkPar 12 6) tab12 [5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0006.g254 ⟨trivial, a253, trivial, trivial, trivial, trivial, trivial, a251, trivial⟩

theorem a255 : GoodAt (mkPar 12 6) tab12 [2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0006.g255 ⟨a254, a250, trivial, trivial, trivial, a247, trivial⟩

theorem a256 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0006.g256 ⟨a255, a245, a240, trivial⟩

theorem a257 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0006.g257 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a258 : GoodAt (mkPar 12 6) tab12 [0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0006.g258 ⟨a257, trivial, trivial⟩

theorem a259 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0006.g259 ⟨trivial, trivial, trivial, trivial⟩

theorem a260 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0006.g260 ⟨trivial, trivial, trivial⟩

theorem a261 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0006.g261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a262 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0006.g262 ⟨a261, a260, trivial, trivial, a259, trivial⟩

theorem a263 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0006.g263 ⟨a262, a258, trivial⟩

theorem a264 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0006.g264 ⟨trivial, a263, trivial⟩

theorem a265 : GoodAt (mkPar 12 6) tab12 [0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0006.g265 ⟨trivial, trivial, trivial, trivial⟩

theorem a266 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0006.g266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a267 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0006.g267 ⟨a266, trivial, trivial, trivial⟩

theorem a268 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0006.g268 ⟨trivial, a267, trivial⟩

theorem a269 : GoodAt (mkPar 12 6) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0006.g269 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a270 : GoodAt (mkPar 12 6) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0006.g270 ⟨trivial, a269, trivial⟩

theorem a271 : GoodAt (mkPar 12 6) tab12 [3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0006.g271 ⟨trivial, a270, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a272 : GoodAt (mkPar 12 6) tab12 [0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0006.g272 ⟨a271, a268, trivial, a265, trivial⟩

theorem a273 : GoodAt (mkPar 12 6) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0006.g273 ⟨trivial, trivial, trivial⟩

theorem a274 : GoodAt (mkPar 12 6) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0006.g274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a275 : GoodAt (mkPar 12 6) tab12 [0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0006.g275 ⟨a274, a273, trivial, trivial⟩

theorem a276 : GoodAt (mkPar 12 6) tab12 [5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0006.g276 ⟨trivial, a275, trivial⟩

theorem a277 : GoodAt (mkPar 12 6) tab12 [0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0006.g277 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a278 : GoodAt (mkPar 12 6) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0006.g278 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a279 : GoodAt (mkPar 12 6) tab12 [7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0006.g279 ⟨trivial, a278, trivial⟩

theorem a280 : GoodAt (mkPar 12 6) tab12 [8, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block0007.g280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a281 : GoodAt (mkPar 12 6) tab12 [6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 126 Block0007.g281 ⟨a280, a279, trivial, trivial, trivial, trivial, trivial, trivial, a277, trivial⟩

theorem a282 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0007.g282 ⟨a281, a276, trivial, trivial, trivial, trivial, a272, trivial⟩

theorem a283 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0007.g283 ⟨a282, a264, trivial, trivial, a256, trivial⟩

theorem a284 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0007.g284 ⟨a283, a238, trivial⟩

theorem a285 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0007.g285 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a286 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0007.g286 ⟨a285, trivial, trivial⟩

theorem a287 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0007.g287 ⟨trivial, trivial, trivial, trivial⟩

theorem a288 : GoodAt (mkPar 12 6) tab12 [0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0007.g288 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a289 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0007.g289 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a288, trivial⟩

theorem a290 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0007.g290 ⟨a289, trivial, trivial, trivial, a287, trivial⟩

theorem a291 : GoodAt (mkPar 12 6) tab12 [0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0007.g291 ⟨a290, a286, trivial⟩

theorem a292 : GoodAt (mkPar 12 6) tab12 [1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0007.g292 ⟨trivial, a291, trivial⟩

theorem a293 : GoodAt (mkPar 12 6) tab12 [1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0007.g293 ⟨a292, a284, trivial⟩

theorem a294 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0007.g294 ⟨trivial, trivial, trivial⟩

theorem a295 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0007.g295 ⟨trivial, trivial, trivial⟩

theorem a296 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0007.g296 ⟨trivial, a295, trivial⟩

theorem a297 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0007.g297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a298 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0007.g298 ⟨a297, a296, trivial, trivial, a294, trivial⟩

theorem a299 : GoodAt (mkPar 12 6) tab12 [0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0007.g299 ⟨a298, trivial, trivial⟩

theorem a300 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0007.g300 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a301 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0007.g301 ⟨a300, trivial, trivial⟩

theorem a302 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0007.g302 ⟨trivial, trivial, trivial⟩

theorem a303 : GoodAt (mkPar 12 6) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0007.g303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a304 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0007.g304 ⟨a303, a302, trivial, trivial⟩

theorem a305 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0007.g305 ⟨trivial, trivial, trivial⟩

theorem a306 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0007.g306 ⟨trivial, a305, trivial⟩

theorem a307 : GoodAt (mkPar 12 6) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0007.g307 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a308 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block0007.g308 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a307, trivial⟩

theorem a309 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0007.g309 ⟨a308, a306, trivial, trivial, a304, trivial⟩

theorem a310 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0007.g310 ⟨a309, a301, trivial⟩

theorem a311 : GoodAt (mkPar 12 6) tab12 [1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0007.g311 ⟨trivial, trivial, trivial⟩

theorem a312 : GoodAt (mkPar 12 6) tab12 [1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0007.g312 ⟨a311, a310, trivial⟩

theorem a313 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0007.g313 ⟨trivial, trivial, trivial⟩

theorem a314 : GoodAt (mkPar 12 6) tab12 [1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0007.g314 ⟨trivial, a313, trivial⟩

theorem a315 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0007.g315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a316 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0007.g316 ⟨a315, a314, trivial, trivial⟩

theorem a317 : GoodAt (mkPar 12 6) tab12 [3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0007.g317 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a318 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0007.g318 ⟨trivial, trivial, trivial⟩

theorem a319 : GoodAt (mkPar 12 6) tab12 [1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0007.g319 ⟨trivial, a318, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6
