module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2204
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2205
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2206
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2207
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0550

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a88160 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2204.g88160 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88161 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2204.g88161 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a88160, trivial⟩

theorem a88162 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2204.g88162 ⟨a88161, trivial, trivial, trivial, trivial⟩

theorem a88163 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2204.g88163 ⟨trivial, a88162, trivial⟩

theorem a88164 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2204.g88164 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88165 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2204.g88165 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88166 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2204.g88166 ⟨trivial, a88165, trivial⟩

theorem a88167 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2204.g88167 ⟨trivial, a88166, trivial, trivial, trivial, trivial, a88164, trivial⟩

theorem a88168 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2204.g88168 ⟨a88167, a88163, trivial, trivial⟩

theorem a88169 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2204.g88169 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88170 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2204.g88170 ⟨trivial, trivial, trivial, trivial, a88169, trivial⟩

theorem a88171 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2204.g88171 ⟨a88170, a88168, trivial⟩

theorem a88172 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2204.g88172 ⟨a88171, trivial⟩

theorem a88173 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2204.g88173 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88174 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2204.g88174 ⟨trivial, a88173, trivial⟩

theorem a88175 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2204.g88175 ⟨trivial, a88174, trivial⟩

theorem a88176 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2204.g88176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88177 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2204.g88177 ⟨a88176, a88175, trivial, trivial, trivial, trivial⟩

theorem a88178 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2204.g88178 ⟨trivial, a88177, trivial⟩

theorem a88179 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2204.g88179 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88180 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2204.g88180 ⟨a88179, a88178, trivial, trivial, trivial⟩

theorem a88181 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2204.g88181 ⟨trivial, a88180, trivial⟩

theorem a88182 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2204.g88182 ⟨a88181, trivial⟩

theorem a88183 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2204.g88183 ⟨a88182, a88172, a88159, trivial⟩

theorem a88184 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2204.g88184 ⟨a88183, trivial⟩

theorem a88185 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2204.g88185 ⟨a88184, trivial⟩

theorem a88186 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2204.g88186 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88187 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2204.g88187 ⟨a88186, trivial, trivial, trivial⟩

theorem a88188 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2204.g88188 ⟨trivial, a88187, trivial⟩

theorem a88189 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2204.g88189 ⟨trivial, trivial, trivial⟩

theorem a88190 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2204.g88190 ⟨trivial, a88189, trivial⟩

theorem a88191 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2204.g88191 ⟨trivial, a88190, trivial, trivial, trivial, trivial⟩

theorem a88192 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2204.g88192 ⟨a88191, a88188, trivial⟩

theorem a88193 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2204.g88193 ⟨trivial, trivial, trivial⟩

theorem a88194 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2204.g88194 ⟨trivial, a88193, trivial⟩

theorem a88195 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2204.g88195 ⟨trivial, a88194, trivial, trivial⟩

theorem a88196 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2204.g88196 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88197 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2204.g88197 ⟨trivial, a88196, trivial⟩

theorem a88198 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2204.g88198 ⟨trivial, a88197, trivial⟩

theorem a88199 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2204.g88199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88200 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2205.g88200 ⟨a88199, a88198, trivial, trivial, trivial⟩

theorem a88201 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2205.g88201 ⟨trivial, a88200, trivial⟩

theorem a88202 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2205.g88202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88203 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2205.g88203 ⟨a88202, a88201, trivial, trivial⟩

theorem a88204 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2205.g88204 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88205 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2205.g88205 ⟨trivial, a88204, trivial⟩

theorem a88206 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2205.g88206 ⟨trivial, a88205, trivial⟩

theorem a88207 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2205.g88207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88208 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2205.g88208 ⟨a88207, a88206, trivial, trivial, trivial⟩

theorem a88209 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2205.g88209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88210 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2205.g88210 ⟨trivial, a88209, trivial⟩

theorem a88211 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2205.g88211 ⟨trivial, a88210, trivial⟩

theorem a88212 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2205.g88212 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88213 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2205.g88213 ⟨a88212, a88211, trivial, trivial, trivial⟩

theorem a88214 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2205.g88214 ⟨trivial, a88213, trivial⟩

theorem a88215 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2205.g88215 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88216 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2205.g88216 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a88215, trivial⟩

theorem a88217 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2205.g88217 ⟨a88216, a88214, a88208, trivial⟩

theorem a88218 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2205.g88218 ⟨trivial, a88217, trivial⟩

theorem a88219 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2205.g88219 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88220 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2205.g88220 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88221 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2205.g88221 ⟨trivial, a88220, trivial⟩

theorem a88222 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2205.g88222 ⟨trivial, a88221, trivial, trivial, trivial⟩

theorem a88223 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2205.g88223 ⟨trivial, a88222, trivial⟩

theorem a88224 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2205.g88224 ⟨trivial, a88223, trivial, trivial, trivial, a88219, trivial⟩

theorem a88225 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2205.g88225 ⟨a88224, a88218, a88203, trivial⟩

theorem a88226 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2205.g88226 ⟨a88225, trivial⟩

theorem a88227 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2205.g88227 ⟨trivial, a88226, a88195, trivial⟩

theorem a88228 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2205.g88228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88229 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2205.g88229 ⟨a88228, trivial, trivial, trivial⟩

theorem a88230 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2205.g88230 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88231 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2205.g88231 ⟨a88230, a88229, trivial⟩

theorem a88232 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2205.g88232 ⟨trivial, trivial, trivial, trivial⟩

theorem a88233 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2205.g88233 ⟨trivial, a88232, trivial⟩

theorem a88234 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2205.g88234 ⟨trivial, a88233, trivial, trivial, trivial, trivial⟩

theorem a88235 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2205.g88235 ⟨a88234, a88231, trivial⟩

theorem a88236 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2205.g88236 ⟨trivial, a88235, trivial⟩

theorem a88237 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2205.g88237 ⟨trivial, trivial, trivial, trivial⟩

theorem a88238 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2205.g88238 ⟨trivial, trivial, trivial, trivial⟩

theorem a88239 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2205.g88239 ⟨trivial, a88238, trivial⟩

theorem a88240 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2206.g88240 ⟨trivial, a88239, trivial, trivial, trivial⟩

theorem a88241 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2206.g88241 ⟨a88240, trivial⟩

theorem a88242 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2206.g88242 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88243 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2206.g88243 ⟨trivial, a88242, trivial⟩

theorem a88244 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2206.g88244 ⟨trivial, a88243, trivial, trivial⟩

theorem a88245 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2206.g88245 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88246 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2206.g88246 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88247 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2206.g88247 ⟨trivial, a88246, trivial⟩

theorem a88248 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2206.g88248 ⟨trivial, a88247, a88245, trivial⟩

theorem a88249 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2206.g88249 ⟨trivial, a88248, trivial⟩

theorem a88250 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2206.g88250 ⟨trivial, a88249, a88244, trivial⟩

theorem a88251 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2206.g88251 ⟨a88250, trivial⟩

theorem a88252 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block2206.g88252 ⟨trivial, a88251, a88241, trivial, trivial, a88237, trivial⟩

theorem a88253 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2206.g88253 ⟨a88252, a88236, a88227, trivial, a88192, trivial⟩

theorem a88254 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2206.g88254 ⟨a88253, trivial, trivial⟩

theorem a88255 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2206.g88255 ⟨a88254, a88185, trivial⟩

theorem a88256 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2206.g88256 ⟨trivial, trivial, trivial⟩

theorem a88257 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2206.g88257 ⟨trivial, a88256, trivial⟩

theorem a88258 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2206.g88258 ⟨a88257, trivial⟩

theorem a88259 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2206.g88259 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88260 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2206.g88260 ⟨trivial, a88259, trivial⟩

theorem a88261 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2206.g88261 ⟨trivial, a88260, trivial⟩

theorem a88262 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2206.g88262 ⟨trivial, a88261, trivial⟩

theorem a88263 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2206.g88263 ⟨a88262, trivial⟩

theorem a88264 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2206.g88264 ⟨a88263, a88258, trivial, trivial⟩

theorem a88265 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2206.g88265 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88266 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2206.g88266 ⟨trivial, a88265, trivial⟩

theorem a88267 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2206.g88267 ⟨trivial, a88266, trivial⟩

theorem a88268 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2206.g88268 ⟨trivial, a88267, trivial⟩

theorem a88269 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2206.g88269 ⟨a88268, trivial⟩

theorem a88270 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2206.g88270 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88271 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2206.g88271 ⟨trivial, a88270, trivial⟩

theorem a88272 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2206.g88272 ⟨trivial, a88271, trivial⟩

theorem a88273 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2206.g88273 ⟨trivial, a88272, trivial⟩

theorem a88274 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2206.g88274 ⟨a88273, trivial⟩

theorem a88275 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2206.g88275 ⟨a88274, a88269, trivial, trivial, trivial⟩

theorem a88276 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2206.g88276 ⟨a88275, a88264, trivial⟩

theorem a88277 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2206.g88277 ⟨trivial, trivial, trivial⟩

theorem a88278 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2206.g88278 ⟨a88277, trivial⟩

theorem a88279 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2206.g88279 ⟨trivial, a88278, trivial, trivial⟩

theorem a88280 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2207.g88280 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88281 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2207.g88281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a88280, trivial⟩

theorem a88282 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2207.g88282 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88283 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2207.g88283 ⟨trivial, a88282, trivial⟩

theorem a88284 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2207.g88284 ⟨trivial, a88283, trivial, trivial, a88281, trivial⟩

theorem a88285 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2207.g88285 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88286 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2207.g88286 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88287 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block2207.g88287 ⟨a88286, trivial, a88285, a88284, trivial⟩

theorem a88288 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2207.g88288 ⟨a88287, trivial⟩

theorem a88289 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2207.g88289 ⟨trivial, trivial, trivial, trivial⟩

theorem a88290 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2207.g88290 ⟨a88289, trivial⟩

theorem a88291 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2207.g88291 ⟨a88290, a88288, trivial, trivial, trivial, trivial⟩

theorem a88292 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2207.g88292 ⟨a88291, a88279, trivial, trivial⟩

theorem a88293 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2207.g88293 ⟨a88292, a88276, trivial⟩

theorem a88294 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2207.g88294 ⟨trivial, trivial, trivial, trivial⟩

theorem a88295 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2207.g88295 ⟨trivial, a88294, trivial⟩

theorem a88296 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2207.g88296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88297 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2207.g88297 ⟨a88296, trivial, trivial, trivial, trivial, trivial⟩

theorem a88298 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2207.g88298 ⟨a88297, a88295, trivial, trivial⟩

theorem a88299 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2207.g88299 ⟨a88298, a88293, trivial⟩

theorem a88300 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2207.g88300 ⟨trivial, trivial, trivial⟩

theorem a88301 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2207.g88301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88302 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2207.g88302 ⟨a88301, a88300, trivial, trivial⟩

theorem a88303 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2207.g88303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88304 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2207.g88304 ⟨a88303, a88302, trivial⟩

theorem a88305 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2207.g88305 ⟨trivial, trivial, trivial, trivial⟩

theorem a88306 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2207.g88306 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88307 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2207.g88307 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88308 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2207.g88308 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88309 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2207.g88309 ⟨trivial, a88308, trivial⟩

theorem a88310 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2207.g88310 ⟨trivial, a88309, a88307, trivial⟩

theorem a88311 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2207.g88311 ⟨a88310, trivial⟩

theorem a88312 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2207.g88312 ⟨trivial, a88311, trivial, trivial⟩

theorem a88313 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2207.g88313 ⟨trivial, trivial, trivial, trivial⟩

theorem a88314 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2207.g88314 ⟨trivial, a88313, trivial⟩

theorem a88315 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2207.g88315 ⟨trivial, a88314, trivial, a88312, trivial⟩

theorem a88316 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2207.g88316 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88317 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2207.g88317 ⟨trivial, trivial, trivial, a88316, trivial⟩

theorem a88318 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2207.g88318 ⟨trivial, trivial, trivial, a88317, trivial⟩

theorem a88319 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2207.g88319 ⟨trivial, a88318, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
