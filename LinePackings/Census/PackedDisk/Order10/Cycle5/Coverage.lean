module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle5.Block0004
public import LinePackings.Census.PackedDisk.Order10.Cycle5.Block0005
public import LinePackings.Census.PackedDisk.Order10.Cycle5.Join0000

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle5

theorem a160 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0004.g160 ⟨trivial, trivial, trivial⟩

theorem a161 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0004.g161 ⟨a160, trivial⟩

theorem a162 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0004.g162 ⟨trivial, a161, trivial⟩

theorem a163 : GoodAt (mkPar 10 5) tab10 [0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0004.g163 ⟨trivial, a162, trivial⟩

theorem a164 : GoodAt (mkPar 10 5) tab10 [1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0004.g164 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a165 : GoodAt (mkPar 10 5) tab10 [0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0004.g165 ⟨a164, a163, trivial⟩

theorem a166 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0004.g166 ⟨trivial, a165, trivial⟩

theorem a167 : GoodAt (mkPar 10 5) tab10 [4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0004.g167 ⟨trivial, trivial, trivial⟩

theorem a168 : GoodAt (mkPar 10 5) tab10 [2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0004.g168 ⟨trivial, a167, trivial, trivial, trivial, trivial, trivial⟩

theorem a169 : GoodAt (mkPar 10 5) tab10 [0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0004.g169 ⟨a168, a166, a159, trivial⟩

theorem a170 : GoodAt (mkPar 10 5) tab10 [1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0004.g170 ⟨trivial, trivial, trivial, trivial⟩

theorem a171 : GoodAt (mkPar 10 5) tab10 [0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0004.g171 ⟨trivial, trivial, trivial⟩

theorem a172 : GoodAt (mkPar 10 5) tab10 [1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0004.g172 ⟨trivial, trivial, trivial⟩

theorem a173 : GoodAt (mkPar 10 5) tab10 [2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0004.g173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a174 : GoodAt (mkPar 10 5) tab10 [0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0004.g174 ⟨a173, a172, a171, trivial⟩

theorem a175 : GoodAt (mkPar 10 5) tab10 [2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0004.g175 ⟨trivial, a174, trivial⟩

theorem a176 : GoodAt (mkPar 10 5) tab10 [0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0004.g176 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a177 : GoodAt (mkPar 10 5) tab10 [0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0004.g177 ⟨trivial, trivial, trivial, trivial⟩

theorem a178 : GoodAt (mkPar 10 5) tab10 [3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0004.g178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a179 : GoodAt (mkPar 10 5) tab10 [0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0004.g179 ⟨a178, trivial, trivial, a177, trivial⟩

theorem a180 : GoodAt (mkPar 10 5) tab10 [5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0004.g180 ⟨trivial, a179, trivial⟩

theorem a181 : GoodAt (mkPar 10 5) tab10 [6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0004.g181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a182 : GoodAt (mkPar 10 5) tab10 [3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0004.g182 ⟨a181, a180, trivial, trivial, trivial, trivial, a176, trivial⟩

theorem a183 : GoodAt (mkPar 10 5) tab10 [0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0004.g183 ⟨a182, a175, a170, a169, trivial⟩

theorem a184 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0004.g184 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a185 : GoodAt (mkPar 10 5) tab10 [0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0004.g185 ⟨a184, trivial, trivial⟩

theorem a186 : GoodAt (mkPar 10 5) tab10 [0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0004.g186 ⟨trivial, a185, trivial⟩

theorem a187 : GoodAt (mkPar 10 5) tab10 [4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0004.g187 ⟨trivial, a186, trivial⟩

theorem a188 : GoodAt (mkPar 10 5) tab10 [0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0004.g188 ⟨trivial, trivial, trivial⟩

theorem a189 : GoodAt (mkPar 10 5) tab10 [1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0004.g189 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a190 : GoodAt (mkPar 10 5) tab10 [0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0004.g190 ⟨a189, trivial, trivial⟩

theorem a191 : GoodAt (mkPar 10 5) tab10 [1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0004.g191 ⟨trivial, a190, trivial⟩

theorem a192 : GoodAt (mkPar 10 5) tab10 [0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0004.g192 ⟨trivial, trivial, trivial, trivial⟩

theorem a193 : GoodAt (mkPar 10 5) tab10 [4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0004.g193 ⟨trivial, a192, trivial⟩

theorem a194 : GoodAt (mkPar 10 5) tab10 [2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0004.g194 ⟨trivial, a193, trivial, trivial, trivial, trivial, trivial⟩

theorem a195 : GoodAt (mkPar 10 5) tab10 [0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0004.g195 ⟨a194, a191, a188, trivial⟩

theorem a196 : GoodAt (mkPar 10 5) tab10 [5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0004.g196 ⟨trivial, a195, trivial⟩

theorem a197 : GoodAt (mkPar 10 5) tab10 [0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0004.g197 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a198 : GoodAt (mkPar 10 5) tab10 [0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0004.g198 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a199 : GoodAt (mkPar 10 5) tab10 [3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0004.g199 ⟨trivial, a198, trivial⟩

theorem a200 : GoodAt (mkPar 10 5) tab10 [4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0005.g200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a201 : GoodAt (mkPar 10 5) tab10 [0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0005.g201 ⟨a200, a199, trivial, trivial, a197, trivial⟩

theorem a202 : GoodAt (mkPar 10 5) tab10 [2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0005.g202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a203 : GoodAt (mkPar 10 5) tab10 [0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0005.g203 ⟨a202, trivial, trivial, trivial⟩

theorem a204 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g204 ⟨trivial, a203, trivial⟩

theorem a205 : GoodAt (mkPar 10 5) tab10 [2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0005.g205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a206 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0005.g206 ⟨a205, a204, trivial, trivial⟩

theorem a207 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0005.g207 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a208 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0005.g208 ⟨a207, a206, trivial⟩

theorem a209 : GoodAt (mkPar 10 5) tab10 [0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0005.g209 ⟨a208, trivial⟩

theorem a210 : GoodAt (mkPar 10 5) tab10 [0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g210 ⟨trivial, a209, trivial⟩

theorem a211 : GoodAt (mkPar 10 5) tab10 [4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g211 ⟨trivial, a210, trivial⟩

theorem a212 : GoodAt (mkPar 10 5) tab10 [0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0005.g212 ⟨trivial, trivial, trivial, trivial⟩

theorem a213 : GoodAt (mkPar 10 5) tab10 [0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g213 ⟨trivial, a212, trivial⟩

theorem a214 : GoodAt (mkPar 10 5) tab10 [5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g214 ⟨trivial, a213, trivial⟩

theorem a215 : GoodAt (mkPar 10 5) tab10 [0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0005.g215 ⟨trivial, trivial, trivial, trivial⟩

theorem a216 : GoodAt (mkPar 10 5) tab10 [0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0005.g216 ⟨trivial, trivial, trivial, a215, trivial⟩

theorem a217 : GoodAt (mkPar 10 5) tab10 [6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g217 ⟨trivial, a216, trivial⟩

theorem a218 : GoodAt (mkPar 10 5) tab10 [0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0005.g218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a219 : GoodAt (mkPar 10 5) tab10 [0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0005.g219 ⟨trivial, trivial, trivial, trivial⟩

theorem a220 : GoodAt (mkPar 10 5) tab10 [2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g220 ⟨trivial, a219, trivial⟩

theorem a221 : GoodAt (mkPar 10 5) tab10 [0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0005.g221 ⟨trivial, a220, trivial, trivial, trivial⟩

theorem a222 : GoodAt (mkPar 10 5) tab10 [0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0005.g222 ⟨a221, trivial⟩

theorem a223 : GoodAt (mkPar 10 5) tab10 [5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0005.g223 ⟨trivial, a222, trivial⟩

theorem a224 : GoodAt (mkPar 10 5) tab10 [7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 222 Block0005.g224 ⟨trivial, trivial, a223, trivial, trivial, trivial, trivial, a218, trivial⟩

theorem a225 : GoodAt (mkPar 10 5) tab10 [6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block0005.g225 ⟨a224, a217, a214, a211, trivial, trivial, trivial, a201, trivial⟩

theorem a226 : GoodAt (mkPar 10 5) tab10 [4, 1] :=
  good_split _ _ 300 _ 7 14 Block0005.g226 ⟨a225, a196, a187, trivial, trivial, trivial, a183, trivial⟩

theorem a227 : GoodAt (mkPar 10 5) tab10 [1] :=
  good_split _ _ 300 _ 5 6 Block0005.g227 ⟨a226, a157, trivial, trivial, a131, trivial⟩

theorem a228 : GoodAt (mkPar 10 5) tab10 [] :=
  good_split _ _ 300 _ 2 0 Block0005.g228 ⟨a227, a86, trivial⟩

/-- Every reachable leaf from this cycle matches a signed map. -/
theorem census : Good (mkPar 10 5) tab10 (root (mkPar 10 5)) :=
  good_root _ _ a228

end LinePackings.Census.PackedDisk.Order10.Cycle5
