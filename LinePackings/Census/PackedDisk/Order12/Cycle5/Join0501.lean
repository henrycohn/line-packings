module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2004
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2005
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2006
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2007
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0500

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a80160 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2004.g80160 ⟨a80159, trivial, trivial⟩

theorem a80161 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2004.g80161 ⟨trivial, a80160, trivial⟩

theorem a80162 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2004.g80162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80163 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2004.g80163 ⟨a80162, trivial, trivial, trivial⟩

theorem a80164 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2004.g80164 ⟨trivial, trivial, trivial, trivial⟩

theorem a80165 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2004.g80165 ⟨trivial, trivial, a80164, trivial⟩

theorem a80166 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2004.g80166 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80167 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2004.g80167 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80168 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2004.g80168 ⟨a80167, trivial, trivial⟩

theorem a80169 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2004.g80169 ⟨trivial, a80168, trivial⟩

theorem a80170 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2004.g80170 ⟨trivial, a80169, trivial⟩

theorem a80171 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2004.g80171 ⟨trivial, a80170, trivial⟩

theorem a80172 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2004.g80172 ⟨trivial, a80171, trivial⟩

theorem a80173 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2004.g80173 ⟨trivial, trivial, trivial, trivial⟩

theorem a80174 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2004.g80174 ⟨trivial, a80173, trivial⟩

theorem a80175 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2004.g80175 ⟨trivial, a80174, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80176 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2004.g80176 ⟨a80175, a80172, trivial, trivial⟩

theorem a80177 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2004.g80177 ⟨trivial, a80176, trivial⟩

theorem a80178 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 11 2047 Block2004.g80178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80179 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2004.g80179 ⟨a80178, a80177, trivial, a80166, a80165, trivial, trivial, a80163, trivial⟩

theorem a80180 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2004.g80180 ⟨a80179, a80161, trivial, trivial⟩

theorem a80181 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2004.g80181 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80182 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2004.g80182 ⟨a80181, trivial, trivial⟩

theorem a80183 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2004.g80183 ⟨trivial, a80182, trivial⟩

theorem a80184 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2004.g80184 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80185 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2004.g80185 ⟨a80184, a80183, trivial⟩

theorem a80186 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2004.g80186 ⟨trivial, trivial, a80185, trivial⟩

theorem a80187 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2004.g80187 ⟨trivial, trivial, trivial, trivial⟩

theorem a80188 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2004.g80188 ⟨trivial, a80187, trivial⟩

theorem a80189 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2004.g80189 ⟨trivial, trivial, trivial⟩

theorem a80190 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2004.g80190 ⟨trivial, a80189, trivial⟩

theorem a80191 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2004.g80191 ⟨trivial, a80190, trivial⟩

theorem a80192 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2004.g80192 ⟨trivial, trivial, trivial, trivial⟩

theorem a80193 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2004.g80193 ⟨trivial, trivial, trivial, a80192, trivial⟩

theorem a80194 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2004.g80194 ⟨trivial, trivial, trivial, trivial⟩

theorem a80195 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2004.g80195 ⟨trivial, a80194, trivial⟩

theorem a80196 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2004.g80196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80197 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block2004.g80197 ⟨a80196, a80195, trivial, trivial, trivial, trivial, trivial, trivial, a80193, trivial⟩

theorem a80198 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2004.g80198 ⟨a80197, a80191, a80188, trivial, trivial, a80186, trivial⟩

theorem a80199 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2004.g80199 ⟨a80198, trivial, trivial⟩

theorem a80200 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2005.g80200 ⟨trivial, a80199, trivial⟩

theorem a80201 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2005.g80201 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80202 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2005.g80202 ⟨a80201, trivial, trivial, trivial⟩

theorem a80203 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2005.g80203 ⟨trivial, trivial, trivial⟩

theorem a80204 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2005.g80204 ⟨trivial, a80203, trivial⟩

theorem a80205 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2005.g80205 ⟨trivial, a80204, trivial⟩

theorem a80206 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2005.g80206 ⟨trivial, trivial, trivial, trivial⟩

theorem a80207 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2005.g80207 ⟨trivial, a80206, trivial⟩

theorem a80208 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2005.g80208 ⟨trivial, a80207, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80209 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2005.g80209 ⟨a80208, a80205, trivial, trivial⟩

theorem a80210 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2005.g80210 ⟨trivial, a80209, trivial⟩

theorem a80211 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2005.g80211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80212 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2005.g80212 ⟨a80211, a80210, trivial, trivial, trivial, trivial, a80202, trivial⟩

theorem a80213 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2005.g80213 ⟨a80212, a80200, trivial, trivial⟩

theorem a80214 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2005.g80214 ⟨trivial, a80213, trivial⟩

theorem a80215 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2005.g80215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80216 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2005.g80216 ⟨a80215, trivial, trivial, trivial⟩

theorem a80217 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2005.g80217 ⟨trivial, a80216, trivial⟩

theorem a80218 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2005.g80218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80219 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2005.g80219 ⟨a80218, a80217, trivial, trivial, trivial⟩

theorem a80220 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2005.g80220 ⟨trivial, trivial, trivial⟩

theorem a80221 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2005.g80221 ⟨trivial, a80220, trivial, trivial, trivial⟩

theorem a80222 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2005.g80222 ⟨trivial, a80221, trivial⟩

theorem a80223 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2005.g80223 ⟨trivial, a80222, trivial, trivial⟩

theorem a80224 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2005.g80224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80225 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2005.g80225 ⟨a80224, trivial, trivial, trivial⟩

theorem a80226 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2005.g80226 ⟨trivial, a80225, trivial⟩

theorem a80227 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2005.g80227 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80228 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2005.g80228 ⟨a80227, a80226, trivial, trivial, trivial⟩

theorem a80229 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2005.g80229 ⟨trivial, a80228, trivial⟩

theorem a80230 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2005.g80230 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80231 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2005.g80231 ⟨a80230, trivial⟩

theorem a80232 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2005.g80232 ⟨trivial, a80231, trivial, trivial⟩

theorem a80233 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2005.g80233 ⟨trivial, a80232, trivial⟩

theorem a80234 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2005.g80234 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80235 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2005.g80235 ⟨trivial, a80234, trivial⟩

theorem a80236 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2005.g80236 ⟨trivial, a80235, trivial, trivial, trivial, trivial⟩

theorem a80237 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2005.g80237 ⟨trivial, a80236, trivial⟩

theorem a80238 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 367 Block2005.g80238 ⟨trivial, a80237, trivial, trivial, a80233, trivial, trivial, trivial, trivial, trivial⟩

theorem a80239 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2005.g80239 ⟨a80238, a80229, trivial, a80223, trivial, trivial, trivial, a80219, trivial⟩

theorem a80240 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2006.g80240 ⟨a80239, a80214, trivial, trivial, trivial, a80180, trivial⟩

theorem a80241 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2006.g80241 ⟨a80240, a80140, a80104, trivial⟩

theorem a80242 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2006.g80242 ⟨trivial, trivial, trivial, trivial⟩

theorem a80243 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2006.g80243 ⟨trivial, a80242, trivial⟩

theorem a80244 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2006.g80244 ⟨trivial, a80243, trivial, trivial⟩

theorem a80245 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2006.g80245 ⟨a80244, trivial, trivial⟩

theorem a80246 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2006.g80246 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80247 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2006.g80247 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80248 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2006.g80248 ⟨a80247, a80246, trivial⟩

theorem a80249 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2006.g80249 ⟨trivial, trivial, trivial, trivial⟩

theorem a80250 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2006.g80250 ⟨trivial, a80249, trivial⟩

theorem a80251 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2006.g80251 ⟨trivial, trivial, trivial, trivial⟩

theorem a80252 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2006.g80252 ⟨trivial, trivial, trivial, trivial, trivial, a80251, trivial⟩

theorem a80253 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2006.g80253 ⟨a80252, a80250, trivial, trivial, a80248, trivial⟩

theorem a80254 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2006.g80254 ⟨a80253, trivial, trivial⟩

theorem a80255 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2006.g80255 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80256 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2006.g80256 ⟨a80255, trivial, trivial, trivial⟩

theorem a80257 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2006.g80257 ⟨a80256, a80254, trivial⟩

theorem a80258 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2006.g80258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2006.g80259 ⟨a80258, trivial, trivial⟩

theorem a80260 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2006.g80260 ⟨trivial, a80259, trivial⟩

theorem a80261 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2006.g80261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80262 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2006.g80262 ⟨a80261, a80260, trivial, trivial⟩

theorem a80263 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2006.g80263 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80264 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2006.g80264 ⟨a80263, a80262, trivial⟩

theorem a80265 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2006.g80265 ⟨trivial, trivial, trivial, trivial⟩

theorem a80266 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2006.g80266 ⟨trivial, a80265, trivial⟩

theorem a80267 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2006.g80267 ⟨trivial, a80266, trivial⟩

theorem a80268 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2006.g80268 ⟨trivial, trivial, trivial, trivial⟩

theorem a80269 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2006.g80269 ⟨trivial, trivial, trivial, trivial⟩

theorem a80270 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2006.g80270 ⟨trivial, a80269, trivial⟩

theorem a80271 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2006.g80271 ⟨trivial, a80270, trivial, trivial, trivial, trivial, a80268, trivial⟩

theorem a80272 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2006.g80272 ⟨a80271, a80267, trivial, trivial, a80264, trivial⟩

theorem a80273 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2006.g80273 ⟨a80272, a80257, trivial⟩

theorem a80274 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2006.g80274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80275 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2006.g80275 ⟨a80274, trivial, trivial⟩

theorem a80276 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2006.g80276 ⟨trivial, a80275, trivial⟩

theorem a80277 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2006.g80277 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80278 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2006.g80278 ⟨a80277, trivial, trivial⟩

theorem a80279 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2006.g80279 ⟨trivial, a80278, trivial⟩

theorem a80280 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2007.g80280 ⟨trivial, a80279, trivial⟩

theorem a80281 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2007.g80281 ⟨trivial, trivial, trivial, trivial⟩

theorem a80282 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2007.g80282 ⟨trivial, a80281, trivial⟩

theorem a80283 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2007.g80283 ⟨trivial, a80282, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80284 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2007.g80284 ⟨a80283, a80280, a80276, trivial⟩

theorem a80285 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2007.g80285 ⟨trivial, trivial, trivial⟩

theorem a80286 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2007.g80286 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80287 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2007.g80287 ⟨a80286, trivial, a80285, trivial⟩

theorem a80288 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2007.g80288 ⟨trivial, a80287, trivial⟩

theorem a80289 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2007.g80289 ⟨trivial, trivial, trivial, trivial⟩

theorem a80290 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2007.g80290 ⟨trivial, a80289, trivial⟩

theorem a80291 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2007.g80291 ⟨trivial, a80290, trivial, trivial, trivial⟩

theorem a80292 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2007.g80292 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80293 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2007.g80293 ⟨trivial, a80292, trivial⟩

theorem a80294 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2007.g80294 ⟨trivial, a80293, trivial, trivial, trivial, trivial, trivial, a80291, trivial⟩

theorem a80295 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2007.g80295 ⟨a80294, a80288, trivial, trivial, trivial, a80284, trivial⟩

theorem a80296 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2007.g80296 ⟨a80295, trivial, a80273, trivial⟩

theorem a80297 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2007.g80297 ⟨trivial, trivial, trivial⟩

theorem a80298 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2007.g80298 ⟨trivial, trivial, trivial, trivial, a80297, trivial⟩

theorem a80299 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2007.g80299 ⟨a80298, trivial, trivial, trivial⟩

theorem a80300 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2007.g80300 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80301 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2007.g80301 ⟨a80300, trivial, trivial, trivial, trivial⟩

theorem a80302 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2007.g80302 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80303 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2007.g80303 ⟨trivial, a80302, trivial⟩

theorem a80304 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2007.g80304 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80305 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2007.g80305 ⟨trivial, trivial, trivial, trivial, trivial, a80304, trivial⟩

theorem a80306 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2007.g80306 ⟨a80305, a80303, trivial, trivial, a80301, trivial⟩

theorem a80307 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2007.g80307 ⟨a80306, a80299, trivial⟩

theorem a80308 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2007.g80308 ⟨trivial, a80307, trivial⟩

theorem a80309 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2007.g80309 ⟨trivial, trivial, trivial⟩

theorem a80310 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2007.g80310 ⟨trivial, trivial, a80309, trivial⟩

theorem a80311 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2007.g80311 ⟨a80310, a80308, trivial⟩

theorem a80312 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2007.g80312 ⟨trivial, trivial, trivial⟩

theorem a80313 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2007.g80313 ⟨trivial, a80312, trivial⟩

theorem a80314 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2007.g80314 ⟨trivial, a80313, trivial, trivial⟩

theorem a80315 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2007.g80315 ⟨a80314, a80311, trivial⟩

theorem a80316 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2007.g80316 ⟨trivial, trivial, trivial⟩

theorem a80317 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2007.g80317 ⟨trivial, trivial, trivial, trivial, a80316, trivial⟩

theorem a80318 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2007.g80318 ⟨a80317, trivial, trivial, trivial⟩

theorem a80319 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2007.g80319 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
