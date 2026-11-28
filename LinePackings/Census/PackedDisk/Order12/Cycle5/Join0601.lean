module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2404
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2405
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2406
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2407
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0600

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a96160 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2404.g96160 ⟨trivial, a96159, trivial, trivial, trivial, trivial⟩

theorem a96161 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2404.g96161 ⟨a96160, a96157, a96155, trivial, trivial, trivial⟩

theorem a96162 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2404.g96162 ⟨a96161, trivial, trivial⟩

theorem a96163 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2404.g96163 ⟨a96162, trivial, trivial⟩

theorem a96164 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2404.g96164 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96165 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2404.g96165 ⟨a96164, trivial, trivial, trivial, trivial, trivial⟩

theorem a96166 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2404.g96166 ⟨a96165, trivial, trivial, trivial, trivial⟩

theorem a96167 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2404.g96167 ⟨a96166, a96163, trivial⟩

theorem a96168 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2404.g96168 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96169 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2404.g96169 ⟨a96168, trivial, trivial⟩

theorem a96170 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2404.g96170 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96171 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2404.g96171 ⟨a96170, trivial, a96169, trivial⟩

theorem a96172 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2404.g96172 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96173 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2404.g96173 ⟨a96172, trivial, trivial⟩

theorem a96174 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2404.g96174 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96175 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2404.g96175 ⟨a96174, a96173, trivial⟩

theorem a96176 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2404.g96176 ⟨a96175, trivial⟩

theorem a96177 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2404.g96177 ⟨trivial, trivial, trivial⟩

theorem a96178 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2404.g96178 ⟨trivial, a96177, trivial⟩

theorem a96179 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2404.g96179 ⟨trivial, a96178, trivial, trivial⟩

theorem a96180 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2404.g96180 ⟨trivial, trivial, trivial, a96179, trivial⟩

theorem a96181 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2404.g96181 ⟨trivial, trivial, trivial, trivial⟩

theorem a96182 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2404.g96182 ⟨trivial, a96181, trivial⟩

theorem a96183 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2404.g96183 ⟨trivial, a96182, trivial⟩

theorem a96184 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2404.g96184 ⟨trivial, a96183, trivial⟩

theorem a96185 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2404.g96185 ⟨trivial, trivial, trivial, trivial⟩

theorem a96186 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2404.g96186 ⟨trivial, trivial, a96185, trivial⟩

theorem a96187 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2404.g96187 ⟨a96186, trivial⟩

theorem a96188 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2404.g96188 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96189 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2404.g96189 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a96188, trivial⟩

theorem a96190 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2404.g96190 ⟨a96189, a96187, a96184, trivial, trivial, trivial, a96180, trivial⟩

theorem a96191 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2404.g96191 ⟨a96190, a96176, trivial, trivial, a96171, trivial⟩

theorem a96192 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2404.g96192 ⟨a96191, a96167, trivial⟩

theorem a96193 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2404.g96193 ⟨trivial, trivial, trivial⟩

theorem a96194 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2404.g96194 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96195 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2404.g96195 ⟨a96194, a96193, trivial⟩

theorem a96196 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2404.g96196 ⟨trivial, a96195, trivial⟩

theorem a96197 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2404.g96197 ⟨a96196, trivial⟩

theorem a96198 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2404.g96198 ⟨trivial, trivial, trivial⟩

theorem a96199 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2404.g96199 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96200 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2405.g96200 ⟨a96199, a96198, trivial⟩

theorem a96201 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2405.g96201 ⟨trivial, trivial, trivial⟩

theorem a96202 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2405.g96202 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96203 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2405.g96203 ⟨a96202, a96201, trivial⟩

theorem a96204 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2405.g96204 ⟨trivial, a96203, trivial⟩

theorem a96205 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2405.g96205 ⟨trivial, a96204, a96200, trivial⟩

theorem a96206 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2405.g96206 ⟨a96205, a96197, a96192, trivial⟩

theorem a96207 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2405.g96207 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96208 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2405.g96208 ⟨a96207, trivial, trivial⟩

theorem a96209 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2405.g96209 ⟨trivial, a96208, trivial⟩

theorem a96210 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2405.g96210 ⟨trivial, trivial, trivial, trivial⟩

theorem a96211 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2405.g96211 ⟨trivial, trivial, trivial, trivial⟩

theorem a96212 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2405.g96212 ⟨trivial, a96211, trivial⟩

theorem a96213 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2405.g96213 ⟨trivial, a96212, trivial⟩

theorem a96214 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2405.g96214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96215 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2405.g96215 ⟨a96214, a96213, trivial, trivial, trivial, a96210, trivial⟩

theorem a96216 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2405.g96216 ⟨a96215, a96209, trivial⟩

theorem a96217 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2405.g96217 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96218 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2405.g96218 ⟨trivial, a96217, trivial⟩

theorem a96219 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2405.g96219 ⟨trivial, a96218, trivial⟩

theorem a96220 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2405.g96220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96221 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2405.g96221 ⟨a96220, a96219, trivial, trivial, trivial, trivial⟩

theorem a96222 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2405.g96222 ⟨a96221, trivial, trivial, trivial⟩

theorem a96223 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2405.g96223 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96224 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2405.g96224 ⟨a96223, trivial, trivial, trivial⟩

theorem a96225 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2405.g96225 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96226 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2405.g96226 ⟨trivial, a96225, trivial⟩

theorem a96227 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2405.g96227 ⟨trivial, a96226, trivial⟩

theorem a96228 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2405.g96228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96229 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2405.g96229 ⟨a96228, a96227, trivial, trivial, trivial⟩

theorem a96230 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2405.g96230 ⟨trivial, a96229, trivial⟩

theorem a96231 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2405.g96231 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96232 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2405.g96232 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96233 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2405.g96233 ⟨trivial, a96232, trivial⟩

theorem a96234 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2405.g96234 ⟨trivial, a96233, trivial, trivial, trivial, trivial, a96231, trivial⟩

theorem a96235 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2405.g96235 ⟨a96234, a96230, trivial, trivial, trivial, a96224, trivial⟩

theorem a96236 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2405.g96236 ⟨a96235, a96222, trivial⟩

theorem a96237 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2405.g96237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96238 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2405.g96238 ⟨a96237, trivial, trivial, trivial⟩

theorem a96239 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2405.g96239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96240 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2406.g96240 ⟨a96239, trivial, trivial, trivial⟩

theorem a96241 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2406.g96241 ⟨trivial, a96240, trivial⟩

theorem a96242 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2406.g96242 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96243 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2406.g96243 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96244 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2406.g96244 ⟨trivial, a96243, trivial⟩

theorem a96245 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2406.g96245 ⟨trivial, a96244, trivial, trivial, trivial, trivial, trivial, a96242, trivial⟩

theorem a96246 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2406.g96246 ⟨a96245, a96241, a96238, trivial⟩

theorem a96247 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2406.g96247 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96248 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2406.g96248 ⟨trivial, a96247, trivial⟩

theorem a96249 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2406.g96249 ⟨trivial, a96248, trivial⟩

theorem a96250 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2406.g96250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96251 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2406.g96251 ⟨a96250, a96249, trivial, trivial, trivial⟩

theorem a96252 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2406.g96252 ⟨trivial, trivial, trivial⟩

theorem a96253 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2406.g96253 ⟨trivial, a96252, trivial⟩

theorem a96254 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2406.g96254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96255 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2406.g96255 ⟨a96254, a96253, trivial, trivial, trivial⟩

theorem a96256 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2406.g96256 ⟨trivial, a96255, trivial⟩

theorem a96257 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2406.g96257 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96258 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2406.g96258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a96257, trivial⟩

theorem a96259 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2406.g96259 ⟨a96258, a96256, a96251, trivial⟩

theorem a96260 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2406.g96260 ⟨trivial, a96259, trivial⟩

theorem a96261 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2406.g96261 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96262 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2406.g96262 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96263 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2406.g96263 ⟨trivial, a96262, trivial⟩

theorem a96264 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2406.g96264 ⟨trivial, a96263, trivial, a96261, trivial⟩

theorem a96265 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2406.g96265 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96266 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2406.g96266 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96267 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2406.g96267 ⟨trivial, a96266, trivial⟩

theorem a96268 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2406.g96268 ⟨trivial, a96267, trivial, a96265, trivial⟩

theorem a96269 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2406.g96269 ⟨trivial, a96268, trivial⟩

theorem a96270 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2406.g96270 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96271 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2406.g96271 ⟨a96270, a96269, trivial, trivial, trivial, trivial, trivial, a96264, trivial⟩

theorem a96272 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2406.g96272 ⟨a96271, a96260, trivial, trivial, trivial, a96246, trivial⟩

theorem a96273 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2406.g96273 ⟨a96272, a96236, trivial⟩

theorem a96274 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2406.g96274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96275 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2406.g96275 ⟨a96274, trivial, trivial⟩

theorem a96276 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2406.g96276 ⟨a96275, trivial⟩

theorem a96277 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2406.g96277 ⟨a96276, a96273, trivial⟩

theorem a96278 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2406.g96278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96279 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2406.g96279 ⟨a96278, trivial, trivial⟩

theorem a96280 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2407.g96280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96281 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2407.g96281 ⟨a96280, trivial, trivial⟩

theorem a96282 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2407.g96282 ⟨a96281, trivial⟩

theorem a96283 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2407.g96283 ⟨trivial, a96282, a96279, trivial⟩

theorem a96284 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2407.g96284 ⟨a96283, a96277, a96216, trivial⟩

theorem a96285 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2407.g96285 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96286 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2407.g96286 ⟨trivial, a96285, trivial⟩

theorem a96287 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2407.g96287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96288 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2407.g96288 ⟨trivial, trivial, a96287, trivial⟩

theorem a96289 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2407.g96289 ⟨trivial, a96288, trivial⟩

theorem a96290 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2407.g96290 ⟨trivial, a96289, trivial, trivial, trivial, trivial⟩

theorem a96291 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2407.g96291 ⟨a96290, a96286, trivial, trivial⟩

theorem a96292 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2407.g96292 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96293 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2407.g96293 ⟨a96292, a96291, trivial⟩

theorem a96294 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2407.g96294 ⟨trivial, trivial, trivial, trivial⟩

theorem a96295 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2407.g96295 ⟨trivial, trivial, a96294, trivial⟩

theorem a96296 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2407.g96296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96297 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2407.g96297 ⟨trivial, trivial, a96296, trivial⟩

theorem a96298 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2407.g96298 ⟨trivial, a96297, trivial⟩

theorem a96299 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2407.g96299 ⟨trivial, a96298, trivial, trivial, trivial⟩

theorem a96300 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2407.g96300 ⟨trivial, a96299, trivial⟩

theorem a96301 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2407.g96301 ⟨trivial, a96300, trivial⟩

theorem a96302 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2407.g96302 ⟨trivial, trivial, trivial⟩

theorem a96303 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2407.g96303 ⟨a96302, trivial⟩

theorem a96304 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block2407.g96304 ⟨a96303, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96305 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2407.g96305 ⟨a96304, a96301, trivial, trivial, trivial, a96295, trivial⟩

theorem a96306 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2407.g96306 ⟨a96305, a96293, trivial⟩

theorem a96307 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2407.g96307 ⟨trivial, trivial, trivial, trivial⟩

theorem a96308 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2407.g96308 ⟨trivial, trivial, trivial, trivial⟩

theorem a96309 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2407.g96309 ⟨trivial, trivial, a96308, trivial⟩

theorem a96310 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2407.g96310 ⟨trivial, a96309, trivial⟩

theorem a96311 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2407.g96311 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96312 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2407.g96312 ⟨a96311, a96310, trivial, a96307, trivial⟩

theorem a96313 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2407.g96313 ⟨a96312, trivial⟩

theorem a96314 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2407.g96314 ⟨trivial, trivial, trivial, trivial⟩

theorem a96315 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2407.g96315 ⟨trivial, trivial, trivial, trivial⟩

theorem a96316 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2407.g96316 ⟨trivial, a96315, trivial⟩

theorem a96317 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2407.g96317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96318 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2407.g96318 ⟨a96317, a96316, a96314, trivial⟩

theorem a96319 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2407.g96319 ⟨a96318, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
