module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1104
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1105
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1106
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1107
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0259
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0264
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0268
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0270
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0272
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0273
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0274
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0275

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a44160 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block1104.g44160 ⟨a44159, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44161 : GoodAt (mkPar 12 5) tab12 [7, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1104.g44161 ⟨a44160, trivial⟩

theorem a44162 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1104.g44162 ⟨a44161, a44157, trivial, trivial, trivial, trivial, trivial, a44114, trivial⟩

theorem a44163 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1104.g44163 ⟨a44162, a44098, trivial, trivial, trivial, trivial, trivial, a44010, trivial⟩

theorem a44164 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block1104.g44164 ⟨a44163, a43960, a43801, a43796, trivial, trivial, trivial, a43778, trivial⟩

theorem a44165 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 12 Block1104.g44165 ⟨a44164, a43664, a43312, trivial, trivial, a43301, a43299, trivial⟩

theorem a44166 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 4 Block1104.g44166 ⟨a44165, a42927, trivial, a42362, a42359, trivial⟩

theorem a44167 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1104.g44167 ⟨a44166, a41587, trivial⟩

theorem a44168 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1104.g44168 ⟨trivial, trivial, trivial, trivial⟩

theorem a44169 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1104.g44169 ⟨trivial, a44168, trivial⟩

theorem a44170 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1104.g44170 ⟨trivial, a44169, trivial⟩

theorem a44171 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1104.g44171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44172 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1104.g44172 ⟨a44171, a44170, trivial, trivial⟩

theorem a44173 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1104.g44173 ⟨trivial, a44172, trivial⟩

theorem a44174 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1104.g44174 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44175 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1104.g44175 ⟨trivial, a44174, trivial⟩

theorem a44176 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1104.g44176 ⟨trivial, a44175, trivial, trivial, trivial, trivial⟩

theorem a44177 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1104.g44177 ⟨a44176, a44173, trivial, trivial⟩

theorem a44178 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1104.g44178 ⟨trivial, a44177, trivial⟩

theorem a44179 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1104.g44179 ⟨a44178, trivial⟩

theorem a44180 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1104.g44180 ⟨a44179, trivial⟩

theorem a44181 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1104.g44181 ⟨a44180, trivial⟩

theorem a44182 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1104.g44182 ⟨a44181, trivial⟩

theorem a44183 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1104.g44183 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44184 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1104.g44184 ⟨a44183, trivial, trivial⟩

theorem a44185 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1104.g44185 ⟨trivial, trivial, trivial, trivial⟩

theorem a44186 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1104.g44186 ⟨trivial, trivial, trivial, trivial⟩

theorem a44187 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1104.g44187 ⟨trivial, a44186, trivial⟩

theorem a44188 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1104.g44188 ⟨trivial, a44187, trivial, trivial⟩

theorem a44189 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1104.g44189 ⟨trivial, trivial, trivial, trivial⟩

theorem a44190 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1104.g44190 ⟨trivial, a44189, trivial⟩

theorem a44191 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1104.g44191 ⟨trivial, a44190, trivial, trivial⟩

theorem a44192 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1104.g44192 ⟨trivial, a44191, trivial⟩

theorem a44193 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1104.g44193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44194 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1104.g44194 ⟨a44193, a44192, a44188, trivial⟩

theorem a44195 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1104.g44195 ⟨a44194, trivial⟩

theorem a44196 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1104.g44196 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44197 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1104.g44197 ⟨a44196, trivial⟩

theorem a44198 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1104.g44198 ⟨a44197, a44195, trivial, a44185, trivial⟩

theorem a44199 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1104.g44199 ⟨a44198, trivial, a44184, trivial⟩

theorem a44200 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1105.g44200 ⟨a44199, trivial, trivial⟩

theorem a44201 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1105.g44201 ⟨a44200, a44182, trivial⟩

theorem a44202 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1105.g44202 ⟨trivial, trivial, trivial, trivial⟩

theorem a44203 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1105.g44203 ⟨trivial, a44202, trivial⟩

theorem a44204 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1105.g44204 ⟨a44203, trivial⟩

theorem a44205 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1105.g44205 ⟨trivial, a44204, trivial, trivial⟩

theorem a44206 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1105.g44206 ⟨a44205, trivial⟩

theorem a44207 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1105.g44207 ⟨a44206, trivial⟩

theorem a44208 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1105.g44208 ⟨trivial, a44207, trivial⟩

theorem a44209 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1105.g44209 ⟨trivial, trivial, trivial⟩

theorem a44210 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1105.g44210 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44211 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1105.g44211 ⟨a44210, a44209, trivial, trivial, trivial, trivial⟩

theorem a44212 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1105.g44212 ⟨a44211, trivial, trivial, trivial, trivial⟩

theorem a44213 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1105.g44213 ⟨a44212, a44208, trivial⟩

theorem a44214 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1105.g44214 ⟨trivial, trivial, trivial, trivial⟩

theorem a44215 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1105.g44215 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44216 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1105.g44216 ⟨a44215, trivial, trivial⟩

theorem a44217 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1105.g44217 ⟨trivial, a44216, trivial⟩

theorem a44218 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1105.g44218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44219 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1105.g44219 ⟨a44218, a44217, trivial, trivial, a44214, trivial⟩

theorem a44220 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1105.g44220 ⟨a44219, a44213, trivial⟩

theorem a44221 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1105.g44221 ⟨trivial, trivial, trivial⟩

theorem a44222 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1105.g44222 ⟨trivial, trivial, trivial⟩

theorem a44223 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1105.g44223 ⟨trivial, a44222, trivial⟩

theorem a44224 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1105.g44224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44225 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1105.g44225 ⟨a44224, a44223, a44221, trivial⟩

theorem a44226 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1105.g44226 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44227 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1105.g44227 ⟨a44226, trivial, trivial⟩

theorem a44228 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1105.g44228 ⟨trivial, trivial, trivial, trivial⟩

theorem a44229 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1105.g44229 ⟨trivial, a44228, trivial⟩

theorem a44230 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1105.g44230 ⟨trivial, a44229, trivial, trivial, trivial, trivial⟩

theorem a44231 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1105.g44231 ⟨a44230, a44227, trivial⟩

theorem a44232 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1105.g44232 ⟨a44231, trivial⟩

theorem a44233 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1105.g44233 ⟨trivial, trivial, trivial, trivial⟩

theorem a44234 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1105.g44234 ⟨trivial, trivial, trivial, a44233, trivial⟩

theorem a44235 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1105.g44235 ⟨trivial, trivial, trivial, trivial⟩

theorem a44236 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1105.g44236 ⟨trivial, a44235, trivial⟩

theorem a44237 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1105.g44237 ⟨trivial, a44236, trivial, trivial⟩

theorem a44238 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1105.g44238 ⟨trivial, a44237, trivial⟩

theorem a44239 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1105.g44239 ⟨a44238, trivial⟩

theorem a44240 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1106.g44240 ⟨trivial, a44239, trivial⟩

theorem a44241 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1106.g44241 ⟨trivial, trivial, trivial, trivial⟩

theorem a44242 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1106.g44242 ⟨trivial, trivial, trivial, trivial⟩

theorem a44243 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1106.g44243 ⟨trivial, a44242, trivial⟩

theorem a44244 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1106.g44244 ⟨trivial, a44243, a44241, trivial⟩

theorem a44245 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1106.g44245 ⟨a44244, trivial⟩

theorem a44246 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1106.g44246 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44247 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1106.g44247 ⟨trivial, a44246, trivial⟩

theorem a44248 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1106.g44248 ⟨trivial, a44247, trivial, trivial, trivial⟩

theorem a44249 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1106.g44249 ⟨a44248, trivial⟩

theorem a44250 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1106.g44250 ⟨trivial, a44249, trivial, trivial, trivial, trivial, trivial⟩

theorem a44251 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1106.g44251 ⟨a44250, a44245, a44240, trivial, trivial, a44234, trivial⟩

theorem a44252 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1106.g44252 ⟨a44251, a44232, trivial, trivial, a44225, trivial⟩

theorem a44253 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1106.g44253 ⟨a44252, trivial, trivial, a44220, trivial⟩

theorem a44254 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1106.g44254 ⟨a44253, a44201, trivial⟩

theorem a44255 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1106.g44255 ⟨trivial, trivial, trivial, trivial⟩

theorem a44256 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1106.g44256 ⟨a44255, trivial⟩

theorem a44257 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1106.g44257 ⟨trivial, a44256, trivial, trivial, trivial, trivial, trivial⟩

theorem a44258 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1106.g44258 ⟨a44257, trivial, trivial, trivial, trivial⟩

theorem a44259 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1106.g44259 ⟨a44258, trivial, trivial⟩

theorem a44260 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1106.g44260 ⟨a44259, trivial, trivial⟩

theorem a44261 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1106.g44261 ⟨trivial, trivial, trivial⟩

theorem a44262 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1106.g44262 ⟨trivial, trivial, trivial⟩

theorem a44263 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1106.g44263 ⟨trivial, a44262, trivial⟩

theorem a44264 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1106.g44264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44265 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1106.g44265 ⟨a44264, a44263, trivial, trivial, a44261, trivial⟩

theorem a44266 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1106.g44266 ⟨a44265, a44260, trivial⟩

theorem a44267 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1106.g44267 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44268 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1106.g44268 ⟨a44267, trivial, trivial⟩

theorem a44269 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1106.g44269 ⟨trivial, trivial, trivial, trivial⟩

theorem a44270 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1106.g44270 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44271 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1106.g44271 ⟨a44270, trivial, trivial, trivial, a44269, trivial⟩

theorem a44272 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1106.g44272 ⟨a44271, a44268, trivial⟩

theorem a44273 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1106.g44273 ⟨trivial, a44272, trivial⟩

theorem a44274 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1106.g44274 ⟨trivial, trivial, trivial⟩

theorem a44275 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1106.g44275 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44276 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1106.g44276 ⟨a44275, trivial, a44274, trivial⟩

theorem a44277 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1106.g44277 ⟨trivial, trivial, trivial⟩

theorem a44278 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1106.g44278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44279 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1106.g44279 ⟨a44278, trivial, a44277, trivial⟩

theorem a44280 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1107.g44280 ⟨trivial, a44279, trivial⟩

theorem a44281 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1107.g44281 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44282 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1107.g44282 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44283 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1107.g44283 ⟨trivial, a44282, trivial⟩

theorem a44284 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1107.g44284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44285 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1107.g44285 ⟨a44284, a44283, trivial, trivial, trivial, trivial, trivial, a44281, trivial⟩

theorem a44286 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1107.g44286 ⟨a44285, a44280, trivial, trivial, trivial, a44276, trivial⟩

theorem a44287 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1107.g44287 ⟨a44286, a44273, a44266, trivial⟩

theorem a44288 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1107.g44288 ⟨trivial, trivial, trivial⟩

theorem a44289 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1107.g44289 ⟨a44288, trivial⟩

theorem a44290 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1107.g44290 ⟨trivial, a44289, trivial⟩

theorem a44291 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1107.g44291 ⟨a44290, trivial⟩

theorem a44292 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1107.g44292 ⟨a44291, trivial⟩

theorem a44293 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1107.g44293 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44294 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1107.g44294 ⟨a44293, trivial, trivial⟩

theorem a44295 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1107.g44295 ⟨a44294, a44292, trivial⟩

theorem a44296 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1107.g44296 ⟨trivial, trivial, trivial, trivial⟩

theorem a44297 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1107.g44297 ⟨trivial, a44296, trivial⟩

theorem a44298 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1107.g44298 ⟨trivial, a44297, trivial, trivial, trivial, trivial⟩

theorem a44299 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1107.g44299 ⟨a44298, trivial, trivial, trivial, trivial⟩

theorem a44300 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1107.g44300 ⟨a44299, a44295, trivial⟩

theorem a44301 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1107.g44301 ⟨trivial, trivial, trivial⟩

theorem a44302 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1107.g44302 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44303 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1107.g44303 ⟨a44302, trivial, a44301, trivial⟩

theorem a44304 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1107.g44304 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44305 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1107.g44305 ⟨a44304, trivial, trivial⟩

theorem a44306 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1107.g44306 ⟨trivial, trivial, trivial, trivial⟩

theorem a44307 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1107.g44307 ⟨trivial, a44306, trivial⟩

theorem a44308 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1107.g44308 ⟨trivial, a44307, trivial, trivial, trivial, trivial⟩

theorem a44309 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1107.g44309 ⟨a44308, a44305, trivial⟩

theorem a44310 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1107.g44310 ⟨trivial, a44309, trivial⟩

theorem a44311 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1107.g44311 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44312 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1107.g44312 ⟨trivial, trivial, trivial, trivial⟩

theorem a44313 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1107.g44313 ⟨trivial, a44312, trivial⟩

theorem a44314 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1107.g44314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44315 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1107.g44315 ⟨a44314, a44313, trivial, trivial, trivial, a44311, trivial⟩

theorem a44316 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1107.g44316 ⟨a44315, a44310, trivial, trivial, a44303, trivial⟩

theorem a44317 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1107.g44317 ⟨a44316, a44300, trivial⟩

theorem a44318 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1107.g44318 ⟨a44317, trivial⟩

theorem a44319 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1107.g44319 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
