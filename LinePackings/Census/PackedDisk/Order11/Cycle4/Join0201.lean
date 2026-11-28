module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0804
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0805
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0806
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0807
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0200

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a32160 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0804.g32160 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32161 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0804.g32161 ⟨trivial, trivial, trivial, a32160, trivial⟩

theorem a32162 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0804.g32162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32163 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0804.g32163 ⟨a32162, trivial, a32161, trivial, trivial⟩

theorem a32164 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0804.g32164 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32165 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0804.g32165 ⟨a32164, a32163, trivial⟩

theorem a32166 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0804.g32166 ⟨trivial, a32165, trivial⟩

theorem a32167 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0804.g32167 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32168 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0804.g32168 ⟨trivial, trivial, a32167, trivial, trivial⟩

theorem a32169 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0804.g32169 ⟨trivial, a32168, trivial⟩

theorem a32170 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0804.g32170 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32171 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0804.g32171 ⟨trivial, trivial, a32170, trivial⟩

theorem a32172 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0804.g32172 ⟨trivial, a32171, trivial⟩

theorem a32173 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0804.g32173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32174 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0804.g32174 ⟨a32173, a32172, trivial, trivial, trivial, trivial, trivial, a32169, trivial⟩

theorem a32175 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0804.g32175 ⟨a32174, a32166, a32159, trivial, trivial⟩

theorem a32176 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0804.g32176 ⟨trivial, trivial, trivial⟩

theorem a32177 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0804.g32177 ⟨trivial, a32176, trivial, trivial⟩

theorem a32178 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0804.g32178 ⟨trivial, trivial, a32177, trivial⟩

theorem a32179 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0804.g32179 ⟨trivial, trivial, trivial⟩

theorem a32180 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0804.g32180 ⟨trivial, a32179, trivial, trivial⟩

theorem a32181 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0804.g32181 ⟨trivial, a32180, trivial⟩

theorem a32182 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0804.g32182 ⟨trivial, a32181, a32178, trivial⟩

theorem a32183 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 3, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0804.g32183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32184 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0804.g32184 ⟨a32183, trivial, trivial, trivial, trivial⟩

theorem a32185 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0804.g32185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32186 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0804.g32186 ⟨a32185, a32184, trivial⟩

theorem a32187 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0804.g32187 ⟨trivial, a32186, trivial⟩

theorem a32188 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0804.g32188 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32189 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0804.g32189 ⟨a32188, a32187, trivial, trivial, trivial⟩

theorem a32190 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0804.g32190 ⟨trivial, trivial, trivial, trivial⟩

theorem a32191 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0804.g32191 ⟨a32190, trivial, a32189, trivial⟩

theorem a32192 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0804.g32192 ⟨trivial, trivial, trivial, trivial⟩

theorem a32193 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0804.g32193 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32194 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0804.g32194 ⟨a32193, trivial, trivial⟩

theorem a32195 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0804.g32195 ⟨trivial, trivial, a32194, trivial⟩

theorem a32196 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0804.g32196 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32197 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0804.g32197 ⟨trivial, trivial, trivial, a32196, trivial⟩

theorem a32198 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0804.g32198 ⟨trivial, trivial, trivial⟩

theorem a32199 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0804.g32199 ⟨trivial, trivial, trivial, trivial⟩

theorem a32200 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0805.g32200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32201 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 47 Block0805.g32201 ⟨a32200, trivial, a32199, trivial, trivial, trivial, trivial, trivial⟩

theorem a32202 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 5 Block0805.g32202 ⟨a32201, a32198, trivial, a32197, trivial, trivial⟩

theorem a32203 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0805.g32203 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32204 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0805.g32204 ⟨trivial, trivial, trivial, a32203, trivial, trivial⟩

theorem a32205 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0805.g32205 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32206 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0805.g32206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32207 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0805.g32207 ⟨trivial, a32206, trivial⟩

theorem a32208 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0805.g32208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32209 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0805.g32209 ⟨a32208, a32207, trivial, a32205, trivial, trivial, a32204, trivial⟩

theorem a32210 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0805.g32210 ⟨a32209, a32202, trivial⟩

theorem a32211 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0805.g32211 ⟨trivial, a32210, trivial⟩

theorem a32212 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0805.g32212 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32213 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0805.g32213 ⟨trivial, a32212, trivial⟩

theorem a32214 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0805.g32214 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32215 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0805.g32215 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32216 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 4, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0805.g32216 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32217 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 4, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0805.g32217 ⟨trivial, a32216, trivial⟩

theorem a32218 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0805.g32218 ⟨trivial, a32217, a32215, trivial⟩

theorem a32219 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0805.g32219 ⟨trivial, a32218, trivial⟩

theorem a32220 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0805.g32220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32221 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 54 Block0805.g32221 ⟨a32220, a32219, trivial, trivial, a32214, trivial, trivial, a32213, trivial⟩

theorem a32222 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0805.g32222 ⟨a32221, a32211, a32195, a32192, trivial, trivial⟩

theorem a32223 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0805.g32223 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32224 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0805.g32224 ⟨trivial, a32223, trivial⟩

theorem a32225 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0805.g32225 ⟨a32224, a32222, trivial⟩

theorem a32226 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0805.g32226 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32227 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0805.g32227 ⟨trivial, trivial, trivial, a32226, trivial, trivial⟩

theorem a32228 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0805.g32228 ⟨trivial, a32227, trivial⟩

theorem a32229 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0805.g32229 ⟨trivial, a32228, trivial⟩

theorem a32230 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0805.g32230 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32231 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0805.g32231 ⟨a32230, a32229, trivial, trivial, trivial, trivial⟩

theorem a32232 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0805.g32232 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32233 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0805.g32233 ⟨a32232, trivial⟩

theorem a32234 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0805.g32234 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32235 : GoodAt (mkPar 11 4) tab11 [1, 2, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0805.g32235 ⟨a32234, trivial⟩

theorem a32236 : GoodAt (mkPar 11 4) tab11 [2, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0805.g32236 ⟨trivial, a32235, a32233, trivial⟩

theorem a32237 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0805.g32237 ⟨trivial, trivial, trivial, trivial⟩

theorem a32238 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0805.g32238 ⟨trivial, a32237, trivial⟩

theorem a32239 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0805.g32239 ⟨trivial, a32238, trivial, trivial, trivial, trivial⟩

theorem a32240 : GoodAt (mkPar 11 4) tab11 [3, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0806.g32240 ⟨trivial, trivial, a32239, trivial⟩

theorem a32241 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0806.g32241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32242 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 4, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0806.g32242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32243 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0806.g32243 ⟨a32242, trivial, a32241, trivial⟩

theorem a32244 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0806.g32244 ⟨trivial, a32243, trivial⟩

theorem a32245 : GoodAt (mkPar 11 4) tab11 [5, 0, 4, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0806.g32245 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32246 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0806.g32246 ⟨a32245, a32244, trivial, trivial, trivial, trivial, trivial⟩

theorem a32247 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0806.g32247 ⟨trivial, a32246, trivial⟩

theorem a32248 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0806.g32248 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32249 : GoodAt (mkPar 11 4) tab11 [4, 5, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0806.g32249 ⟨a32248, trivial⟩

theorem a32250 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0806.g32250 ⟨a32249, trivial, trivial, trivial, trivial, trivial⟩

theorem a32251 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0806.g32251 ⟨a32250, a32247, a32240, a32236, trivial, a32231, trivial⟩

theorem a32252 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0806.g32252 ⟨a32251, a32225, a32191, a32182, trivial, a32175, trivial⟩

theorem a32253 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0806.g32253 ⟨a32252, a32158, a32026, trivial, trivial⟩

theorem a32254 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0806.g32254 ⟨a32253, a32001, trivial⟩

theorem a32255 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0806.g32255 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32256 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0806.g32256 ⟨a32255, trivial, trivial, trivial⟩

theorem a32257 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0806.g32257 ⟨trivial, a32256, trivial⟩

theorem a32258 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0806.g32258 ⟨trivial, a32257, trivial⟩

theorem a32259 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0806.g32259 ⟨trivial, trivial, trivial, trivial⟩

theorem a32260 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0806.g32260 ⟨a32259, trivial, trivial⟩

theorem a32261 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0806.g32261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32262 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0806.g32262 ⟨a32261, trivial, trivial, trivial, trivial⟩

theorem a32263 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0806.g32263 ⟨a32262, a32260, trivial⟩

theorem a32264 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0806.g32264 ⟨a32263, trivial⟩

theorem a32265 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0806.g32265 ⟨trivial, trivial, trivial⟩

theorem a32266 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0806.g32266 ⟨trivial, trivial, a32265, trivial⟩

theorem a32267 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0806.g32267 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32268 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0806.g32268 ⟨trivial, a32267, trivial⟩

theorem a32269 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0806.g32269 ⟨trivial, a32268, trivial⟩

theorem a32270 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0806.g32270 ⟨trivial, trivial, trivial, trivial⟩

theorem a32271 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0806.g32271 ⟨a32270, trivial⟩

theorem a32272 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0806.g32272 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32273 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0806.g32273 ⟨a32272, a32271, a32269, trivial, a32266, trivial⟩

theorem a32274 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0806.g32274 ⟨a32273, a32264, a32258, trivial, trivial⟩

theorem a32275 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0806.g32275 ⟨a32274, trivial, trivial⟩

theorem a32276 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0806.g32276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32277 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0806.g32277 ⟨a32276, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32278 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0806.g32278 ⟨a32277, trivial, trivial⟩

theorem a32279 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0806.g32279 ⟨trivial, trivial, trivial, trivial⟩

theorem a32280 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0807.g32280 ⟨trivial, trivial, trivial, trivial⟩

theorem a32281 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0807.g32281 ⟨trivial, a32280, trivial⟩

theorem a32282 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0807.g32282 ⟨trivial, a32281, trivial⟩

theorem a32283 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0807.g32283 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32284 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0807.g32284 ⟨a32283, trivial⟩

theorem a32285 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0807.g32285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32286 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0807.g32286 ⟨a32285, a32284, a32282, trivial, trivial, a32279, trivial⟩

theorem a32287 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0807.g32287 ⟨a32286, trivial, a32278, trivial⟩

theorem a32288 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0807.g32288 ⟨a32287, a32275, trivial⟩

theorem a32289 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0807.g32289 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32290 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0807.g32290 ⟨a32289, trivial, trivial⟩

theorem a32291 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0807.g32291 ⟨trivial, a32290, trivial⟩

theorem a32292 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0807.g32292 ⟨trivial, a32291, trivial⟩

theorem a32293 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0807.g32293 ⟨a32292, trivial⟩

theorem a32294 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0807.g32294 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32295 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0807.g32295 ⟨a32294, trivial, trivial⟩

theorem a32296 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0807.g32296 ⟨trivial, a32295, trivial⟩

theorem a32297 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0807.g32297 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32298 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0807.g32298 ⟨a32297, trivial, trivial⟩

theorem a32299 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0807.g32299 ⟨trivial, a32298, trivial⟩

theorem a32300 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0807.g32300 ⟨trivial, a32299, trivial⟩

theorem a32301 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0807.g32301 ⟨trivial, a32300, a32296, trivial⟩

theorem a32302 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0807.g32302 ⟨a32301, a32293, a32288, trivial⟩

theorem a32303 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0807.g32303 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32304 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0807.g32304 ⟨a32303, trivial, trivial⟩

theorem a32305 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0807.g32305 ⟨a32304, trivial, trivial⟩

theorem a32306 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0807.g32306 ⟨trivial, trivial, trivial⟩

theorem a32307 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0807.g32307 ⟨trivial, a32306, trivial⟩

theorem a32308 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0807.g32308 ⟨trivial, trivial, trivial, trivial⟩

theorem a32309 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0807.g32309 ⟨trivial, a32308, trivial⟩

theorem a32310 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0807.g32310 ⟨trivial, a32309, trivial⟩

theorem a32311 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0807.g32311 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32312 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0807.g32312 ⟨a32311, trivial, trivial⟩

theorem a32313 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0807.g32313 ⟨trivial, a32312, trivial⟩

theorem a32314 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0807.g32314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32315 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0807.g32315 ⟨trivial, trivial, a32314, trivial⟩

theorem a32316 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0807.g32316 ⟨trivial, trivial, trivial, trivial⟩

theorem a32317 : GoodAt (mkPar 11 4) tab11 [3, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0807.g32317 ⟨trivial, a32316, trivial⟩

theorem a32318 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0807.g32318 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32319 : GoodAt (mkPar 11 4) tab11 [4, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0807.g32319 ⟨trivial, trivial, trivial, trivial, a32318, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
