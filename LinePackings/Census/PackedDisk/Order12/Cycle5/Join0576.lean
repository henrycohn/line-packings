module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2304
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2305
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2306
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2307
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0575

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a92160 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2304.g92160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92161 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2304.g92161 ⟨trivial, trivial, trivial, trivial, a92160, trivial⟩

theorem a92162 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2304.g92162 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92163 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2304.g92163 ⟨trivial, a92162, trivial⟩

theorem a92164 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2304.g92164 ⟨trivial, a92163, a92161, trivial⟩

theorem a92165 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2304.g92165 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92166 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2304.g92166 ⟨trivial, trivial, a92165, trivial⟩

theorem a92167 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2304.g92167 ⟨trivial, a92166, trivial⟩

theorem a92168 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2304.g92168 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92169 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2304.g92169 ⟨a92168, a92167, trivial, a92164, trivial⟩

theorem a92170 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2304.g92170 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92171 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2304.g92171 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92172 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2304.g92172 ⟨trivial, trivial, a92171, trivial⟩

theorem a92173 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2304.g92173 ⟨trivial, trivial, a92172, trivial⟩

theorem a92174 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2304.g92174 ⟨trivial, a92173, trivial⟩

theorem a92175 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2304.g92175 ⟨trivial, trivial, trivial, trivial⟩

theorem a92176 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2304.g92176 ⟨trivial, trivial, trivial, a92175, trivial⟩

theorem a92177 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2304.g92177 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a92176, trivial⟩

theorem a92178 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2304.g92178 ⟨a92177, a92174, trivial, a92170, trivial, trivial, trivial, a92169, trivial⟩

theorem a92179 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2304.g92179 ⟨a92178, a92159, a92151, a92144, trivial, trivial, a92140, trivial⟩

theorem a92180 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2304.g92180 ⟨a92179, a92113, trivial, trivial⟩

theorem a92181 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2304.g92181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92182 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2304.g92182 ⟨a92181, trivial, trivial, trivial⟩

theorem a92183 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2304.g92183 ⟨trivial, a92182, trivial⟩

theorem a92184 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2304.g92184 ⟨a92183, a92180, trivial⟩

theorem a92185 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2304.g92185 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92186 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2304.g92186 ⟨trivial, a92185, trivial⟩

theorem a92187 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2304.g92187 ⟨trivial, a92186, trivial⟩

theorem a92188 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2304.g92188 ⟨trivial, a92187, trivial⟩

theorem a92189 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2304.g92189 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92190 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2304.g92190 ⟨a92189, trivial, trivial, trivial, a92188, trivial⟩

theorem a92191 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2304.g92191 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92192 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2304.g92192 ⟨trivial, a92191, trivial⟩

theorem a92193 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2304.g92193 ⟨trivial, a92192, trivial⟩

theorem a92194 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2304.g92194 ⟨trivial, a92193, trivial⟩

theorem a92195 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2304.g92195 ⟨trivial, trivial, trivial, trivial, trivial, a92194, trivial⟩

theorem a92196 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2304.g92196 ⟨a92195, a92190, trivial⟩

theorem a92197 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2304.g92197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92198 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2304.g92198 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92199 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2304.g92199 ⟨trivial, a92198, trivial⟩

theorem a92200 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2305.g92200 ⟨trivial, a92199, trivial, a92197, trivial⟩

theorem a92201 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2305.g92201 ⟨trivial, a92200, trivial⟩

theorem a92202 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2305.g92202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92203 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2305.g92203 ⟨a92202, trivial, a92201, trivial⟩

theorem a92204 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2305.g92204 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92205 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2305.g92205 ⟨trivial, a92204, trivial⟩

theorem a92206 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2305.g92206 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92207 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2305.g92207 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92208 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2305.g92208 ⟨trivial, trivial, trivial, a92207, trivial⟩

theorem a92209 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2305.g92209 ⟨trivial, a92208, trivial⟩

theorem a92210 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2305.g92210 ⟨trivial, trivial, a92209, trivial⟩

theorem a92211 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2305.g92211 ⟨trivial, a92210, trivial⟩

theorem a92212 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2305.g92212 ⟨trivial, trivial, trivial⟩

theorem a92213 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2305.g92213 ⟨trivial, trivial, a92212, trivial⟩

theorem a92214 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2305.g92214 ⟨trivial, trivial, trivial, trivial⟩

theorem a92215 : GoodAt (mkPar 12 5) tab12 [8, 8, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2305.g92215 ⟨a92214, trivial⟩

theorem a92216 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 254 Block2305.g92216 ⟨a92215, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92213, trivial⟩

theorem a92217 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 102 Block2305.g92217 ⟨a92216, a92211, trivial, trivial, a92206, a92205, trivial, trivial, a92203, trivial⟩

theorem a92218 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2305.g92218 ⟨a92217, trivial, a92196, trivial, trivial⟩

theorem a92219 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2305.g92219 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92220 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2305.g92220 ⟨trivial, a92219, trivial⟩

theorem a92221 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2305.g92221 ⟨trivial, a92220, trivial, trivial⟩

theorem a92222 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2305.g92222 ⟨trivial, a92221, trivial⟩

theorem a92223 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2305.g92223 ⟨trivial, trivial, trivial⟩

theorem a92224 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2305.g92224 ⟨trivial, a92223, trivial⟩

theorem a92225 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2305.g92225 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92226 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2305.g92226 ⟨a92225, a92224, trivial, trivial, trivial⟩

theorem a92227 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2305.g92227 ⟨trivial, trivial, a92226, trivial⟩

theorem a92228 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2305.g92228 ⟨trivial, trivial, trivial⟩

theorem a92229 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2305.g92229 ⟨trivial, a92228, trivial⟩

theorem a92230 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2305.g92230 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92231 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2305.g92231 ⟨a92230, a92229, trivial, trivial, trivial⟩

theorem a92232 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2305.g92232 ⟨trivial, a92231, trivial⟩

theorem a92233 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2305.g92233 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92234 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2305.g92234 ⟨a92233, a92232, a92227, trivial⟩

theorem a92235 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2305.g92235 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92236 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2305.g92236 ⟨a92235, trivial, trivial, trivial⟩

theorem a92237 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2305.g92237 ⟨trivial, trivial, a92236, trivial⟩

theorem a92238 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2305.g92238 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92239 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2305.g92239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92240 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2306.g92240 ⟨a92239, trivial, a92238, trivial⟩

theorem a92241 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2306.g92241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92242 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2306.g92242 ⟨a92241, trivial, trivial, trivial, trivial⟩

theorem a92243 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2306.g92243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92244 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2306.g92244 ⟨a92243, trivial, trivial, a92242, trivial⟩

theorem a92245 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2306.g92245 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92246 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2306.g92246 ⟨a92245, a92244, trivial⟩

theorem a92247 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2306.g92247 ⟨trivial, trivial, trivial, trivial⟩

theorem a92248 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2306.g92248 ⟨trivial, trivial, trivial, trivial, a92247, trivial⟩

theorem a92249 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2306.g92249 ⟨a92248, a92246, trivial⟩

theorem a92250 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2306.g92250 ⟨trivial, a92249, trivial⟩

theorem a92251 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2306.g92251 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92252 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2306.g92252 ⟨trivial, trivial, trivial, trivial, a92251, trivial⟩

theorem a92253 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2306.g92253 ⟨trivial, a92252, trivial⟩

theorem a92254 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2306.g92254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92255 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2306.g92255 ⟨a92254, trivial, a92253, trivial⟩

theorem a92256 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2306.g92256 ⟨trivial, trivial, trivial, trivial⟩

theorem a92257 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2306.g92257 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92258 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2306.g92258 ⟨trivial, trivial, a92257, trivial⟩

theorem a92259 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2306.g92259 ⟨trivial, trivial, a92258, trivial⟩

theorem a92260 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2306.g92260 ⟨trivial, a92259, trivial⟩

theorem a92261 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2306.g92261 ⟨trivial, trivial, trivial, trivial⟩

theorem a92262 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2306.g92262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92261, trivial⟩

theorem a92263 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 54 Block2306.g92263 ⟨a92262, a92260, trivial, trivial, a92256, trivial, trivial, a92255, trivial⟩

theorem a92264 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2306.g92264 ⟨a92263, a92250, a92240, trivial, trivial⟩

theorem a92265 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2306.g92265 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92266 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2306.g92266 ⟨trivial, a92265, trivial⟩

theorem a92267 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2306.g92267 ⟨a92266, a92264, trivial⟩

theorem a92268 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2306.g92268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92269 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2306.g92269 ⟨trivial, trivial, a92268, trivial⟩

theorem a92270 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2306.g92270 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92271 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2306.g92271 ⟨trivial, trivial, trivial, a92270, trivial⟩

theorem a92272 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2306.g92272 ⟨trivial, a92271, trivial⟩

theorem a92273 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2306.g92273 ⟨trivial, trivial, a92272, trivial⟩

theorem a92274 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2306.g92274 ⟨trivial, a92273, trivial⟩

theorem a92275 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2306.g92275 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92276 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2306.g92276 ⟨a92275, a92274, trivial, a92269, trivial, trivial⟩

theorem a92277 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2306.g92277 ⟨trivial, trivial, trivial, trivial⟩

theorem a92278 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2306.g92278 ⟨trivial, trivial, a92277, trivial⟩

theorem a92279 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2306.g92279 ⟨trivial, trivial, trivial, trivial⟩

theorem a92280 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2307.g92280 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92281 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2307.g92281 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92282 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2307.g92282 ⟨trivial, a92281, trivial⟩

theorem a92283 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2307.g92283 ⟨trivial, trivial, a92282, trivial⟩

theorem a92284 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2307.g92284 ⟨trivial, a92283, trivial⟩

theorem a92285 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2307.g92285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92286 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2307.g92286 ⟨a92285, a92284, trivial, a92280, trivial, trivial⟩

theorem a92287 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2307.g92287 ⟨trivial, a92286, trivial⟩

theorem a92288 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2307.g92288 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92289 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2307.g92289 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92288, trivial⟩

theorem a92290 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2307.g92290 ⟨a92289, a92287, a92279, a92278, trivial, trivial, trivial, trivial, a92276, trivial⟩

theorem a92291 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2307.g92291 ⟨a92290, a92267, a92237, a92234, a92222, trivial, trivial, a92218, trivial⟩

theorem a92292 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2307.g92292 ⟨a92291, a92184, a92098, trivial, trivial⟩

theorem a92293 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2307.g92293 ⟨trivial, trivial, trivial, trivial⟩

theorem a92294 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2307.g92294 ⟨trivial, trivial, trivial, trivial⟩

theorem a92295 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2307.g92295 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a92294, trivial⟩

theorem a92296 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2307.g92296 ⟨a92295, trivial, trivial, trivial⟩

theorem a92297 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2307.g92297 ⟨trivial, a92296, trivial⟩

theorem a92298 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2307.g92298 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92299 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2307.g92299 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92300 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2307.g92300 ⟨trivial, a92299, trivial⟩

theorem a92301 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2307.g92301 ⟨trivial, a92300, trivial, trivial, trivial, trivial, trivial, a92298, trivial⟩

theorem a92302 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2307.g92302 ⟨a92301, a92297, a92293, trivial, trivial⟩

theorem a92303 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2307.g92303 ⟨trivial, a92302, trivial⟩

theorem a92304 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2307.g92304 ⟨a92303, a92292, trivial⟩

theorem a92305 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2307.g92305 ⟨trivial, trivial, trivial, trivial⟩

theorem a92306 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2307.g92306 ⟨trivial, trivial, trivial, trivial, a92305, trivial⟩

theorem a92307 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2307.g92307 ⟨trivial, trivial, trivial, trivial⟩

theorem a92308 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2307.g92308 ⟨trivial, a92307, trivial⟩

theorem a92309 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2307.g92309 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92310 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2307.g92310 ⟨a92309, a92308, trivial, a92306, trivial⟩

theorem a92311 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2307.g92311 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92312 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2307.g92312 ⟨trivial, a92311, trivial⟩

theorem a92313 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2307.g92313 ⟨trivial, a92312, trivial⟩

theorem a92314 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2307.g92314 ⟨trivial, a92313, trivial⟩

theorem a92315 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2307.g92315 ⟨trivial, trivial, trivial, trivial, a92314, trivial⟩

theorem a92316 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2307.g92316 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92317 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2307.g92317 ⟨a92316, a92315, trivial⟩

theorem a92318 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2307.g92318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92319 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2307.g92319 ⟨trivial, trivial, trivial, a92318, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
