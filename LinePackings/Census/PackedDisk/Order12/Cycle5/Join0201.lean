module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0804
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0805
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0806
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0807
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0200

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a32160 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0804.g32160 ⟨trivial, trivial, trivial, trivial⟩

theorem a32161 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0804.g32161 ⟨trivial, a32160, trivial⟩

theorem a32162 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0804.g32162 ⟨trivial, a32161, a32159, trivial⟩

theorem a32163 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0804.g32163 ⟨a32162, a32155, a32150, trivial⟩

theorem a32164 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0804.g32164 ⟨trivial, trivial, trivial⟩

theorem a32165 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0804.g32165 ⟨trivial, a32164, trivial⟩

theorem a32166 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0804.g32166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32167 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0804.g32167 ⟨a32166, a32165, trivial, trivial⟩

theorem a32168 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0804.g32168 ⟨trivial, trivial, trivial, trivial⟩

theorem a32169 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0804.g32169 ⟨trivial, a32168, trivial⟩

theorem a32170 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0804.g32170 ⟨trivial, a32169, trivial⟩

theorem a32171 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0804.g32171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32172 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0804.g32172 ⟨a32171, a32170, trivial, trivial⟩

theorem a32173 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0804.g32173 ⟨trivial, trivial, a32172, trivial⟩

theorem a32174 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0804.g32174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32175 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0804.g32175 ⟨a32174, trivial, trivial, trivial⟩

theorem a32176 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0804.g32176 ⟨trivial, a32175, trivial⟩

theorem a32177 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0804.g32177 ⟨trivial, a32176, trivial⟩

theorem a32178 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0804.g32178 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32179 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0804.g32179 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a32178, trivial⟩

theorem a32180 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0804.g32180 ⟨a32179, a32177, trivial, trivial⟩

theorem a32181 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0804.g32181 ⟨trivial, a32180, trivial⟩

theorem a32182 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0804.g32182 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32183 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0804.g32183 ⟨a32182, a32181, a32173, a32167, trivial⟩

theorem a32184 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0804.g32184 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32185 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0804.g32185 ⟨a32184, trivial, trivial, trivial⟩

theorem a32186 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0804.g32186 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32187 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0804.g32187 ⟨a32186, trivial, trivial, trivial⟩

theorem a32188 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0804.g32188 ⟨trivial, a32187, trivial⟩

theorem a32189 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0804.g32189 ⟨trivial, a32188, trivial, a32185, trivial⟩

theorem a32190 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0804.g32190 ⟨trivial, trivial, trivial⟩

theorem a32191 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0804.g32191 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32192 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0804.g32192 ⟨a32191, a32190, a32189, trivial⟩

theorem a32193 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0804.g32193 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32194 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0804.g32194 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32195 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0804.g32195 ⟨trivial, a32194, trivial⟩

theorem a32196 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0804.g32196 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32197 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0804.g32197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a32196, trivial⟩

theorem a32198 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 4 Block0804.g32198 ⟨a32197, trivial, a32195, a32193, trivial⟩

theorem a32199 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0804.g32199 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32200 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0805.g32200 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32201 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0805.g32201 ⟨trivial, trivial, trivial, a32200, trivial⟩

theorem a32202 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0805.g32202 ⟨trivial, trivial, trivial, a32201, trivial⟩

theorem a32203 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0805.g32203 ⟨trivial, trivial, trivial, trivial⟩

theorem a32204 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0805.g32204 ⟨trivial, trivial, trivial, trivial⟩

theorem a32205 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0805.g32205 ⟨trivial, a32204, trivial⟩

theorem a32206 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0805.g32206 ⟨trivial, a32205, trivial⟩

theorem a32207 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 12 Block0805.g32207 ⟨trivial, trivial, a32206, a32203, trivial⟩

theorem a32208 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0805.g32208 ⟨trivial, trivial, trivial, trivial⟩

theorem a32209 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0805.g32209 ⟨trivial, a32208, trivial⟩

theorem a32210 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0805.g32210 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32211 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0805.g32211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a32210, trivial⟩

theorem a32212 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0805.g32212 ⟨a32211, a32209, a32207, a32202, a32199, trivial, trivial, a32198, trivial⟩

theorem a32213 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0805.g32213 ⟨a32212, a32192, trivial, trivial⟩

theorem a32214 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0805.g32214 ⟨trivial, trivial, trivial⟩

theorem a32215 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0805.g32215 ⟨a32214, a32213, trivial⟩

theorem a32216 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0805.g32216 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32217 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0805.g32217 ⟨trivial, trivial, trivial, a32216, trivial⟩

theorem a32218 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0805.g32218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32219 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0805.g32219 ⟨a32218, a32217, trivial, trivial⟩

theorem a32220 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0805.g32220 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32221 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0805.g32221 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32222 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0805.g32222 ⟨trivial, trivial, a32221, trivial⟩

theorem a32223 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0805.g32223 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32224 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0805.g32224 ⟨trivial, a32223, trivial⟩

theorem a32225 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0805.g32225 ⟨trivial, a32224, a32222, trivial, trivial⟩

theorem a32226 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0805.g32226 ⟨trivial, trivial, trivial, trivial⟩

theorem a32227 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0805.g32227 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32228 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0805.g32228 ⟨trivial, trivial, trivial, a32227, trivial⟩

theorem a32229 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0805.g32229 ⟨trivial, trivial, trivial, trivial⟩

theorem a32230 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0805.g32230 ⟨trivial, a32229, trivial⟩

theorem a32231 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0805.g32231 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32232 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0805.g32232 ⟨a32231, a32230, a32228, trivial, trivial⟩

theorem a32233 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0805.g32233 ⟨trivial, a32232, trivial⟩

theorem a32234 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0805.g32234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32235 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0805.g32235 ⟨a32234, a32233, a32226, a32225, a32220, trivial, trivial, a32219, trivial⟩

theorem a32236 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0805.g32236 ⟨a32235, a32215, a32183, trivial, trivial⟩

theorem a32237 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0805.g32237 ⟨trivial, trivial, trivial, trivial⟩

theorem a32238 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0805.g32238 ⟨trivial, a32237, trivial⟩

theorem a32239 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0805.g32239 ⟨trivial, a32238, trivial⟩

theorem a32240 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0806.g32240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32241 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0806.g32241 ⟨a32240, a32239, trivial, trivial⟩

theorem a32242 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0806.g32242 ⟨a32241, trivial⟩

theorem a32243 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0806.g32243 ⟨trivial, a32242, trivial⟩

theorem a32244 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0806.g32244 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32245 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0806.g32245 ⟨a32244, trivial⟩

theorem a32246 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0806.g32246 ⟨trivial, a32245, trivial⟩

theorem a32247 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0806.g32247 ⟨trivial, a32246, trivial, trivial, trivial, trivial, trivial⟩

theorem a32248 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0806.g32248 ⟨a32247, a32243, trivial, trivial⟩

theorem a32249 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0806.g32249 ⟨trivial, trivial, a32248, trivial⟩

theorem a32250 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0806.g32250 ⟨trivial, trivial, trivial⟩

theorem a32251 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0806.g32251 ⟨trivial, a32250, trivial⟩

theorem a32252 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0806.g32252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32253 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0806.g32253 ⟨a32252, a32251, trivial, trivial⟩

theorem a32254 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0806.g32254 ⟨trivial, trivial, trivial, trivial⟩

theorem a32255 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0806.g32255 ⟨trivial, a32254, trivial⟩

theorem a32256 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0806.g32256 ⟨trivial, a32255, trivial⟩

theorem a32257 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0806.g32257 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32258 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0806.g32258 ⟨a32257, a32256, trivial, trivial⟩

theorem a32259 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0806.g32259 ⟨trivial, a32258, trivial⟩

theorem a32260 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0806.g32260 ⟨trivial, a32259, a32253, trivial⟩

theorem a32261 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0806.g32261 ⟨trivial, trivial, trivial, trivial⟩

theorem a32262 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0806.g32262 ⟨trivial, a32261, trivial⟩

theorem a32263 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0806.g32263 ⟨trivial, a32262, trivial⟩

theorem a32264 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0806.g32264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32265 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0806.g32265 ⟨a32264, a32263, trivial, trivial⟩

theorem a32266 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0806.g32266 ⟨trivial, a32265, trivial⟩

theorem a32267 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0806.g32267 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32268 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0806.g32268 ⟨a32267, a32266, a32260, trivial⟩

theorem a32269 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0806.g32269 ⟨trivial, trivial, trivial, trivial⟩

theorem a32270 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0806.g32270 ⟨trivial, trivial, trivial, trivial⟩

theorem a32271 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0806.g32271 ⟨a32270, trivial⟩

theorem a32272 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0806.g32272 ⟨trivial, a32271, trivial, a32269, trivial⟩

theorem a32273 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0806.g32273 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32274 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0806.g32274 ⟨a32273, a32272, trivial⟩

theorem a32275 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0806.g32275 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32276 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0806.g32276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32277 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0806.g32277 ⟨a32276, trivial, trivial, a32275, trivial⟩

theorem a32278 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0806.g32278 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32279 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0806.g32279 ⟨trivial, trivial, a32278, trivial⟩

theorem a32280 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0807.g32280 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32281 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0807.g32281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32282 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 78 Block0807.g32282 ⟨a32281, trivial, a32280, a32279, trivial, trivial, trivial, a32277, trivial⟩

theorem a32283 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0807.g32283 ⟨a32282, a32274, trivial, trivial⟩

theorem a32284 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0807.g32284 ⟨trivial, a32283, trivial⟩

theorem a32285 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0807.g32285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32286 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0807.g32286 ⟨a32285, trivial, trivial, trivial, trivial⟩

theorem a32287 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0807.g32287 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32288 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0807.g32288 ⟨trivial, a32287, trivial⟩

theorem a32289 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0807.g32289 ⟨trivial, a32288, trivial, trivial⟩

theorem a32290 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0807.g32290 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32291 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0807.g32291 ⟨trivial, a32290, trivial⟩

theorem a32292 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0807.g32292 ⟨trivial, a32291, a32289, trivial⟩

theorem a32293 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0807.g32293 ⟨trivial, trivial, trivial, trivial⟩

theorem a32294 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0807.g32294 ⟨trivial, trivial, trivial, trivial⟩

theorem a32295 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0807.g32295 ⟨trivial, a32294, trivial⟩

theorem a32296 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0807.g32296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32297 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0807.g32297 ⟨a32296, a32295, trivial, trivial, trivial⟩

theorem a32298 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0807.g32298 ⟨trivial, a32297, trivial⟩

theorem a32299 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0807.g32299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32300 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0807.g32300 ⟨a32299, a32298, a32293, a32292, trivial, trivial, trivial, a32286, trivial⟩

theorem a32301 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0807.g32301 ⟨a32300, a32284, a32268, trivial, trivial⟩

theorem a32302 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0807.g32302 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32303 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0807.g32303 ⟨trivial, a32302, trivial⟩

theorem a32304 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0807.g32304 ⟨a32303, a32301, trivial⟩

theorem a32305 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0807.g32305 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32306 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0807.g32306 ⟨trivial, trivial, trivial, trivial, a32305, trivial⟩

theorem a32307 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0807.g32307 ⟨trivial, trivial, trivial⟩

theorem a32308 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0807.g32308 ⟨trivial, a32307, trivial, trivial, trivial⟩

theorem a32309 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0807.g32309 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32310 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0807.g32310 ⟨trivial, trivial, a32309, trivial⟩

theorem a32311 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0807.g32311 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32312 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0807.g32312 ⟨a32311, a32310, trivial, trivial⟩

theorem a32313 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0807.g32313 ⟨trivial, a32312, trivial⟩

theorem a32314 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0807.g32314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32315 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0807.g32315 ⟨a32314, a32313, a32308, a32306, trivial, trivial⟩

theorem a32316 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0807.g32316 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32317 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0807.g32317 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32318 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0807.g32318 ⟨trivial, trivial, a32317, trivial⟩

theorem a32319 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0807.g32319 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
