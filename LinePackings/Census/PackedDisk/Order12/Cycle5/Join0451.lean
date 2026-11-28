module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1804
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1805
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1806
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1807
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0449
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0450

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a72160 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1804.g72160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72161 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1804.g72161 ⟨a72160, trivial, trivial⟩

theorem a72162 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1804.g72162 ⟨trivial, trivial, trivial⟩

theorem a72163 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1804.g72163 ⟨trivial, a72162, trivial⟩

theorem a72164 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1804.g72164 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72165 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1804.g72165 ⟨a72164, a72163, trivial, trivial⟩

theorem a72166 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1804.g72166 ⟨trivial, a72165, trivial⟩

theorem a72167 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1804.g72167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72168 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1804.g72168 ⟨a72167, a72166, trivial, trivial, trivial, a72161, trivial⟩

theorem a72169 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1804.g72169 ⟨a72168, a72159, a72145, trivial⟩

theorem a72170 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1804.g72170 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72171 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1804.g72171 ⟨a72170, trivial, trivial⟩

theorem a72172 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1804.g72172 ⟨trivial, a72171, trivial⟩

theorem a72173 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1804.g72173 ⟨trivial, a72172, trivial, trivial, trivial⟩

theorem a72174 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1804.g72174 ⟨trivial, trivial, trivial⟩

theorem a72175 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1804.g72175 ⟨trivial, a72174, trivial, trivial, trivial⟩

theorem a72176 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1804.g72176 ⟨trivial, a72175, trivial⟩

theorem a72177 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1804.g72177 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72178 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1804.g72178 ⟨a72177, a72176, trivial, trivial, a72173, trivial⟩

theorem a72179 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1804.g72179 ⟨a72178, a72169, trivial⟩

theorem a72180 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1804.g72180 ⟨trivial, trivial, trivial⟩

theorem a72181 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1804.g72181 ⟨trivial, a72180, trivial⟩

theorem a72182 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1804.g72182 ⟨a72181, a72179, trivial⟩

theorem a72183 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1804.g72183 ⟨trivial, trivial, trivial⟩

theorem a72184 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1804.g72184 ⟨trivial, trivial, trivial⟩

theorem a72185 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1804.g72185 ⟨a72184, trivial⟩

theorem a72186 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1804.g72186 ⟨trivial, a72185, a72183, trivial⟩

theorem a72187 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1804.g72187 ⟨a72186, a72182, trivial⟩

theorem a72188 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1804.g72188 ⟨trivial, trivial, trivial⟩

theorem a72189 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1804.g72189 ⟨trivial, a72188, trivial⟩

theorem a72190 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1804.g72190 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72191 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1804.g72191 ⟨a72190, a72189, trivial, trivial⟩

theorem a72192 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1804.g72192 ⟨a72191, trivial, trivial⟩

theorem a72193 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1804.g72193 ⟨trivial, trivial, trivial⟩

theorem a72194 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1804.g72194 ⟨trivial, a72193, trivial, trivial⟩

theorem a72195 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1804.g72195 ⟨trivial, a72194, trivial⟩

theorem a72196 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1804.g72196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72197 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1804.g72197 ⟨a72196, a72195, trivial, trivial, trivial, trivial⟩

theorem a72198 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1804.g72198 ⟨a72197, a72192, trivial⟩

theorem a72199 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1804.g72199 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72200 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1805.g72200 ⟨a72199, trivial, trivial⟩

theorem a72201 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1805.g72201 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72202 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1805.g72202 ⟨a72201, a72200, trivial⟩

theorem a72203 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1805.g72203 ⟨trivial, a72202, trivial⟩

theorem a72204 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1805.g72204 ⟨trivial, trivial, trivial, trivial⟩

theorem a72205 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1805.g72205 ⟨trivial, trivial, trivial, trivial⟩

theorem a72206 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1805.g72206 ⟨trivial, a72205, trivial⟩

theorem a72207 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1805.g72207 ⟨trivial, a72206, trivial, trivial, trivial, a72204, trivial⟩

theorem a72208 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1805.g72208 ⟨a72207, a72203, a72198, trivial⟩

theorem a72209 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1805.g72209 ⟨a72208, trivial⟩

theorem a72210 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1805.g72210 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72211 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1805.g72211 ⟨a72210, trivial, trivial⟩

theorem a72212 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1805.g72212 ⟨trivial, a72211, trivial⟩

theorem a72213 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1805.g72213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72214 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1805.g72214 ⟨a72213, a72212, trivial, trivial, trivial⟩

theorem a72215 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1805.g72215 ⟨trivial, trivial, trivial⟩

theorem a72216 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1805.g72216 ⟨trivial, a72215, trivial, trivial, trivial⟩

theorem a72217 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1805.g72217 ⟨trivial, a72216, trivial⟩

theorem a72218 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1805.g72218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72219 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1805.g72219 ⟨a72218, a72217, trivial, trivial, a72214, trivial⟩

theorem a72220 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1805.g72220 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72221 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1805.g72221 ⟨a72220, trivial, trivial, trivial⟩

theorem a72222 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1805.g72222 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72223 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1805.g72223 ⟨a72222, trivial, trivial⟩

theorem a72224 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1805.g72224 ⟨trivial, a72223, trivial⟩

theorem a72225 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1805.g72225 ⟨trivial, a72224, trivial, trivial⟩

theorem a72226 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1805.g72226 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72227 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1805.g72227 ⟨a72226, a72225, trivial, trivial⟩

theorem a72228 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1805.g72228 ⟨trivial, a72227, trivial⟩

theorem a72229 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1805.g72229 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72230 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1805.g72230 ⟨a72229, a72228, trivial, a72221, trivial⟩

theorem a72231 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1805.g72231 ⟨trivial, trivial, trivial⟩

theorem a72232 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1805.g72232 ⟨trivial, a72231, trivial⟩

theorem a72233 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1805.g72233 ⟨trivial, a72232, trivial, trivial⟩

theorem a72234 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1805.g72234 ⟨trivial, trivial, trivial, trivial⟩

theorem a72235 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1805.g72235 ⟨trivial, a72234, trivial⟩

theorem a72236 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1805.g72236 ⟨trivial, a72235, trivial⟩

theorem a72237 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1805.g72237 ⟨trivial, trivial, trivial⟩

theorem a72238 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1805.g72238 ⟨trivial, a72237, trivial, trivial⟩

theorem a72239 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1805.g72239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72240 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1806.g72240 ⟨a72239, a72238, trivial, trivial⟩

theorem a72241 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1806.g72241 ⟨trivial, a72240, trivial⟩

theorem a72242 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1806.g72242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72243 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1806.g72243 ⟨a72242, a72241, a72236, a72233, trivial⟩

theorem a72244 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1806.g72244 ⟨trivial, a72243, trivial⟩

theorem a72245 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1806.g72245 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72246 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1806.g72246 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72247 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1806.g72247 ⟨trivial, a72246, trivial⟩

theorem a72248 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1806.g72248 ⟨trivial, a72247, trivial, trivial, trivial, a72245, trivial⟩

theorem a72249 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1806.g72249 ⟨a72248, a72244, a72230, trivial⟩

theorem a72250 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1806.g72250 ⟨trivial, a72249, trivial⟩

theorem a72251 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1806.g72251 ⟨trivial, trivial, trivial, trivial⟩

theorem a72252 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1806.g72252 ⟨a72251, a72250, trivial⟩

theorem a72253 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1806.g72253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72254 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1806.g72254 ⟨a72253, trivial, trivial⟩

theorem a72255 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1806.g72255 ⟨trivial, a72254, trivial⟩

theorem a72256 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1806.g72256 ⟨trivial, a72255, trivial, trivial⟩

theorem a72257 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1806.g72257 ⟨trivial, trivial, trivial, trivial⟩

theorem a72258 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1806.g72258 ⟨trivial, a72257, trivial⟩

theorem a72259 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1806.g72259 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72260 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1806.g72260 ⟨a72259, a72258, trivial, a72256, trivial⟩

theorem a72261 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1806.g72261 ⟨a72260, trivial⟩

theorem a72262 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1806.g72262 ⟨trivial, trivial, trivial, trivial⟩

theorem a72263 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1806.g72263 ⟨trivial, a72262, trivial⟩

theorem a72264 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1806.g72264 ⟨trivial, a72263, trivial, trivial, trivial, trivial⟩

theorem a72265 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1806.g72265 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72266 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1806.g72266 ⟨trivial, a72265, trivial⟩

theorem a72267 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1806.g72267 ⟨trivial, a72266, trivial, trivial, trivial, a72264, trivial⟩

theorem a72268 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1806.g72268 ⟨trivial, trivial, trivial, trivial⟩

theorem a72269 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1806.g72269 ⟨trivial, a72268, trivial, trivial, trivial⟩

theorem a72270 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1806.g72270 ⟨trivial, a72269, trivial⟩

theorem a72271 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1806.g72271 ⟨trivial, a72270, trivial, trivial, trivial, trivial⟩

theorem a72272 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1806.g72272 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72273 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1806.g72273 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72274 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1806.g72274 ⟨trivial, a72273, trivial⟩

theorem a72275 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1806.g72275 ⟨trivial, a72274, trivial, trivial⟩

theorem a72276 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1806.g72276 ⟨trivial, trivial, trivial, trivial⟩

theorem a72277 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1806.g72277 ⟨trivial, a72276, trivial, trivial, trivial⟩

theorem a72278 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1806.g72278 ⟨trivial, a72277, trivial⟩

theorem a72279 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 18 Block1806.g72279 ⟨trivial, a72278, a72275, trivial, a72272, trivial⟩

theorem a72280 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1807.g72280 ⟨trivial, a72279, trivial⟩

theorem a72281 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1807.g72281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72282 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1807.g72282 ⟨a72281, a72280, trivial, a72271, trivial⟩

theorem a72283 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1807.g72283 ⟨a72282, trivial⟩

theorem a72284 : GoodAt (mkPar 12 5) tab12 [5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1807.g72284 ⟨trivial, a72283, trivial⟩

theorem a72285 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1807.g72285 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72286 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1807.g72286 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72287 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1807.g72287 ⟨trivial, a72286, trivial⟩

theorem a72288 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1807.g72288 ⟨trivial, a72287, trivial, trivial, a72285, trivial⟩

theorem a72289 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1807.g72289 ⟨a72288, trivial⟩

theorem a72290 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1807.g72290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72291 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1807.g72291 ⟨a72290, a72289, a72284, trivial, trivial, trivial, trivial, a72267, trivial⟩

theorem a72292 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1807.g72292 ⟨a72291, a72261, a72252, trivial, trivial, trivial, trivial, a72219, trivial⟩

theorem a72293 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1807.g72293 ⟨a72292, a72209, a72187, trivial, trivial, trivial, a72139, trivial⟩

theorem a72294 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1807.g72294 ⟨a72293, a72083, trivial, trivial, a72048, trivial⟩

theorem a72295 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1807.g72295 ⟨a72294, a71940, trivial⟩

theorem a72296 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1807.g72296 ⟨trivial, trivial, trivial, trivial⟩

theorem a72297 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1807.g72297 ⟨trivial, trivial, trivial, trivial⟩

theorem a72298 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1807.g72298 ⟨trivial, a72297, trivial⟩

theorem a72299 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1807.g72299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72300 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1807.g72300 ⟨a72299, a72298, a72296, trivial⟩

theorem a72301 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1807.g72301 ⟨a72300, trivial⟩

theorem a72302 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1807.g72302 ⟨trivial, a72301, trivial⟩

theorem a72303 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1807.g72303 ⟨trivial, a72302, trivial, trivial, trivial⟩

theorem a72304 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1807.g72304 ⟨a72303, trivial, trivial⟩

theorem a72305 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1807.g72305 ⟨a72304, trivial, trivial⟩

theorem a72306 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1807.g72306 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72307 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1807.g72307 ⟨a72306, trivial, trivial, trivial, trivial⟩

theorem a72308 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1807.g72308 ⟨a72307, trivial, trivial, trivial, trivial⟩

theorem a72309 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1807.g72309 ⟨a72308, a72305, trivial⟩

theorem a72310 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1807.g72310 ⟨trivial, trivial, trivial⟩

theorem a72311 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1807.g72311 ⟨trivial, trivial, a72310, trivial⟩

theorem a72312 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1807.g72312 ⟨trivial, trivial, trivial, trivial⟩

theorem a72313 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1807.g72313 ⟨trivial, trivial, trivial, a72312, trivial⟩

theorem a72314 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1807.g72314 ⟨trivial, trivial, trivial, trivial⟩

theorem a72315 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1807.g72315 ⟨trivial, a72314, trivial⟩

theorem a72316 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1807.g72316 ⟨a72315, trivial⟩

theorem a72317 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1807.g72317 ⟨trivial, a72316, trivial⟩

theorem a72318 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1807.g72318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72319 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1807.g72319 ⟨a72318, a72317, trivial, trivial, trivial, a72313, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
