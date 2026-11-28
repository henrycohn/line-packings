module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1604
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1605
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1606
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1607
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0400

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a64160 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1604.g64160 ⟨a64159, a64131, trivial, trivial⟩

theorem a64161 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1604.g64161 ⟨trivial, trivial, trivial⟩

theorem a64162 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1604.g64162 ⟨trivial, trivial, trivial⟩

theorem a64163 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1604.g64163 ⟨trivial, a64162, trivial⟩

theorem a64164 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1604.g64164 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64165 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1604.g64165 ⟨a64164, a64163, trivial, trivial, trivial, trivial⟩

theorem a64166 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1604.g64166 ⟨a64165, a64161, trivial, trivial⟩

theorem a64167 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1604.g64167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64168 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1604.g64168 ⟨a64167, trivial, trivial, trivial⟩

theorem a64169 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1604.g64169 ⟨trivial, trivial, trivial⟩

theorem a64170 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1604.g64170 ⟨trivial, a64169, trivial⟩

theorem a64171 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1604.g64171 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64172 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1604.g64172 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a64171, trivial⟩

theorem a64173 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1604.g64173 ⟨a64172, a64170, trivial, trivial, a64168, trivial⟩

theorem a64174 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1604.g64174 ⟨a64173, a64166, trivial⟩

theorem a64175 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1604.g64175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64176 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1604.g64176 ⟨a64175, trivial, trivial, trivial⟩

theorem a64177 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1604.g64177 ⟨trivial, trivial, trivial, trivial⟩

theorem a64178 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1604.g64178 ⟨trivial, a64177, trivial⟩

theorem a64179 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1604.g64179 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64180 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1604.g64180 ⟨a64179, a64178, a64176, trivial⟩

theorem a64181 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1604.g64181 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64182 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1604.g64182 ⟨trivial, a64181, trivial⟩

theorem a64183 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1604.g64183 ⟨trivial, a64182, trivial⟩

theorem a64184 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1604.g64184 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64185 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1604.g64185 ⟨trivial, trivial, trivial, trivial⟩

theorem a64186 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1604.g64186 ⟨trivial, a64185, trivial⟩

theorem a64187 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1604.g64187 ⟨trivial, a64186, trivial, trivial, trivial, trivial, a64184, trivial⟩

theorem a64188 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1604.g64188 ⟨a64187, a64183, trivial, trivial, a64180, trivial⟩

theorem a64189 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1604.g64189 ⟨a64188, a64174, trivial⟩

theorem a64190 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1604.g64190 ⟨trivial, trivial, trivial⟩

theorem a64191 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1604.g64191 ⟨a64190, a64189, trivial⟩

theorem a64192 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1604.g64192 ⟨trivial, trivial, trivial⟩

theorem a64193 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1604.g64193 ⟨trivial, trivial, trivial⟩

theorem a64194 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1604.g64194 ⟨trivial, a64193, trivial⟩

theorem a64195 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1604.g64195 ⟨trivial, a64194, a64192, trivial⟩

theorem a64196 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1604.g64196 ⟨a64195, a64191, trivial⟩

theorem a64197 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1604.g64197 ⟨trivial, trivial, trivial⟩

theorem a64198 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1604.g64198 ⟨trivial, a64197, trivial, trivial⟩

theorem a64199 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1604.g64199 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64200 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1605.g64200 ⟨a64199, a64198, trivial⟩

theorem a64201 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1605.g64201 ⟨trivial, trivial, trivial, trivial⟩

theorem a64202 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1605.g64202 ⟨trivial, trivial, trivial, trivial, trivial, a64201, trivial⟩

theorem a64203 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1605.g64203 ⟨a64202, trivial, a64200, trivial⟩

theorem a64204 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1605.g64204 ⟨trivial, trivial, trivial, trivial⟩

theorem a64205 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1605.g64205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64206 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1605.g64206 ⟨a64205, a64204, trivial⟩

theorem a64207 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1605.g64207 ⟨trivial, trivial, trivial, trivial⟩

theorem a64208 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1605.g64208 ⟨trivial, a64207, trivial⟩

theorem a64209 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1605.g64209 ⟨trivial, a64208, trivial⟩

theorem a64210 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1605.g64210 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64211 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1605.g64211 ⟨a64210, a64209, a64206, trivial⟩

theorem a64212 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1605.g64212 ⟨trivial, a64211, trivial⟩

theorem a64213 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1605.g64213 ⟨trivial, a64212, trivial⟩

theorem a64214 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1605.g64214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64215 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1605.g64215 ⟨a64214, trivial, trivial, trivial⟩

theorem a64216 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1605.g64216 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64217 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1605.g64217 ⟨a64216, a64215, trivial⟩

theorem a64218 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1605.g64218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64219 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1605.g64219 ⟨a64218, a64217, trivial⟩

theorem a64220 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1605.g64220 ⟨trivial, a64219, trivial⟩

theorem a64221 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1605.g64221 ⟨trivial, trivial, trivial, trivial⟩

theorem a64222 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1605.g64222 ⟨trivial, trivial, trivial, a64221, trivial⟩

theorem a64223 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1605.g64223 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64224 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1605.g64224 ⟨trivial, a64223, trivial⟩

theorem a64225 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1605.g64225 ⟨trivial, a64224, trivial⟩

theorem a64226 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1605.g64226 ⟨trivial, trivial, trivial, trivial⟩

theorem a64227 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1605.g64227 ⟨trivial, a64226, trivial⟩

theorem a64228 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 318 Block1605.g64228 ⟨trivial, a64227, a64225, trivial, trivial, trivial, trivial, trivial, a64222, trivial⟩

theorem a64229 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1605.g64229 ⟨a64228, a64220, a64213, trivial, trivial, trivial, a64203, trivial⟩

theorem a64230 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1605.g64230 ⟨a64229, a64196, trivial, trivial⟩

theorem a64231 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1605.g64231 ⟨trivial, trivial, trivial⟩

theorem a64232 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1605.g64232 ⟨trivial, a64231, trivial⟩

theorem a64233 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1605.g64233 ⟨trivial, a64232, trivial⟩

theorem a64234 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1605.g64234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64235 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1605.g64235 ⟨a64234, a64233, trivial, trivial⟩

theorem a64236 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1605.g64236 ⟨trivial, a64235, trivial⟩

theorem a64237 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1605.g64237 ⟨a64236, a64230, trivial⟩

theorem a64238 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1605.g64238 ⟨trivial, trivial, trivial⟩

theorem a64239 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1605.g64239 ⟨trivial, trivial, trivial⟩

theorem a64240 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1606.g64240 ⟨trivial, a64239, trivial⟩

theorem a64241 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1606.g64241 ⟨trivial, a64240, trivial, a64238, trivial⟩

theorem a64242 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1606.g64242 ⟨trivial, trivial, trivial⟩

theorem a64243 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1606.g64243 ⟨trivial, a64242, trivial⟩

theorem a64244 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1606.g64244 ⟨trivial, a64243, a64241, trivial⟩

theorem a64245 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1606.g64245 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64246 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1606.g64246 ⟨trivial, trivial, trivial, trivial⟩

theorem a64247 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1606.g64247 ⟨trivial, a64246, trivial⟩

theorem a64248 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1606.g64248 ⟨trivial, a64247, trivial⟩

theorem a64249 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1606.g64249 ⟨trivial, a64248, trivial⟩

theorem a64250 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 175 Block1606.g64250 ⟨trivial, a64249, trivial, a64245, trivial, trivial, trivial, trivial, trivial⟩

theorem a64251 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1606.g64251 ⟨a64250, a64244, trivial, trivial⟩

theorem a64252 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1606.g64252 ⟨trivial, trivial, trivial, trivial⟩

theorem a64253 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1606.g64253 ⟨trivial, trivial, trivial, trivial⟩

theorem a64254 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1606.g64254 ⟨trivial, trivial, trivial⟩

theorem a64255 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1606.g64255 ⟨trivial, a64254, trivial⟩

theorem a64256 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1606.g64256 ⟨trivial, a64255, a64253, trivial⟩

theorem a64257 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1606.g64257 ⟨trivial, trivial, trivial⟩

theorem a64258 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1606.g64258 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64259 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1606.g64259 ⟨a64258, a64257, trivial, trivial⟩

theorem a64260 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1606.g64260 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64261 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1606.g64261 ⟨a64260, a64259, trivial⟩

theorem a64262 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1606.g64262 ⟨trivial, trivial, trivial, trivial⟩

theorem a64263 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1606.g64263 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64264 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 30 Block1606.g64264 ⟨a64263, trivial, trivial, trivial, trivial, a64262, trivial⟩

theorem a64265 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1606.g64265 ⟨a64264, a64261, trivial⟩

theorem a64266 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1606.g64266 ⟨trivial, a64265, trivial⟩

theorem a64267 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1606.g64267 ⟨trivial, trivial, trivial, trivial⟩

theorem a64268 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1606.g64268 ⟨trivial, a64267, trivial⟩

theorem a64269 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1606.g64269 ⟨trivial, a64268, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64270 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1606.g64270 ⟨a64269, a64266, a64256, trivial, trivial⟩

theorem a64271 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1606.g64271 ⟨trivial, a64270, trivial⟩

theorem a64272 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1606.g64272 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64273 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1606.g64273 ⟨trivial, trivial, trivial, trivial⟩

theorem a64274 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1606.g64274 ⟨trivial, a64273, trivial⟩

theorem a64275 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1606.g64275 ⟨trivial, a64274, trivial, trivial, trivial, trivial⟩

theorem a64276 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1606.g64276 ⟨trivial, a64275, trivial⟩

theorem a64277 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1606.g64277 ⟨trivial, a64276, trivial, trivial, trivial, trivial, a64272, trivial⟩

theorem a64278 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1606.g64278 ⟨a64277, a64271, a64252, trivial, trivial, a64251, trivial⟩

theorem a64279 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1606.g64279 ⟨a64278, a64237, a64160, trivial⟩

theorem a64280 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1607.g64280 ⟨trivial, trivial, trivial⟩

theorem a64281 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1607.g64281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64282 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 30 Block1607.g64282 ⟨a64281, trivial, trivial, trivial, trivial, a64280, trivial⟩

theorem a64283 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1607.g64283 ⟨a64282, trivial, trivial⟩

theorem a64284 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1607.g64284 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64285 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1607.g64285 ⟨a64284, a64283, trivial⟩

theorem a64286 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1607.g64286 ⟨trivial, trivial, trivial⟩

theorem a64287 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1607.g64287 ⟨trivial, a64286, trivial⟩

theorem a64288 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1607.g64288 ⟨a64287, trivial⟩

theorem a64289 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1607.g64289 ⟨trivial, trivial, trivial, trivial⟩

theorem a64290 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1607.g64290 ⟨a64289, a64288, a64285, trivial⟩

theorem a64291 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1607.g64291 ⟨trivial, trivial, trivial⟩

theorem a64292 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1607.g64292 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64293 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1607.g64293 ⟨a64292, trivial, trivial, trivial, a64291, trivial⟩

theorem a64294 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1607.g64294 ⟨a64293, trivial, trivial⟩

theorem a64295 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1607.g64295 ⟨trivial, trivial, trivial, trivial⟩

theorem a64296 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1607.g64296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64297 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1607.g64297 ⟨a64296, trivial, trivial, trivial, a64295, trivial⟩

theorem a64298 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1607.g64298 ⟨a64297, a64294, trivial⟩

theorem a64299 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1607.g64299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64300 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1607.g64300 ⟨a64299, trivial, trivial, trivial, trivial⟩

theorem a64301 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1607.g64301 ⟨a64300, trivial, trivial⟩

theorem a64302 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1607.g64302 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64303 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1607.g64303 ⟨a64302, trivial, trivial⟩

theorem a64304 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1607.g64304 ⟨trivial, trivial, trivial, trivial⟩

theorem a64305 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1607.g64305 ⟨trivial, a64304, trivial⟩

theorem a64306 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1607.g64306 ⟨trivial, a64305, trivial⟩

theorem a64307 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1607.g64307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64308 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1607.g64308 ⟨a64307, a64306, trivial, trivial, a64303, trivial⟩

theorem a64309 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1607.g64309 ⟨a64308, a64301, trivial⟩

theorem a64310 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1607.g64310 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64311 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1607.g64311 ⟨a64310, trivial, trivial, trivial⟩

theorem a64312 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1607.g64312 ⟨trivial, trivial, trivial⟩

theorem a64313 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1607.g64313 ⟨trivial, a64312, trivial⟩

theorem a64314 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1607.g64314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64315 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1607.g64315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a64314, trivial⟩

theorem a64316 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1607.g64316 ⟨a64315, a64313, trivial, trivial, a64311, trivial⟩

theorem a64317 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1607.g64317 ⟨a64316, a64309, trivial⟩

theorem a64318 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1607.g64318 ⟨trivial, a64317, trivial⟩

theorem a64319 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1607.g64319 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
