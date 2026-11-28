module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0904
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0905
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0063
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0118
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0149
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0155
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0178
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0193
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0198
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0210
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0215
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0218
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0222
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0224
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0225

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a36160 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0904.g36160 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36161 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0904.g36161 ⟨a36160, trivial, a36159, trivial, trivial⟩

theorem a36162 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0904.g36162 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36163 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0904.g36163 ⟨trivial, trivial, a36162, trivial⟩

theorem a36164 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0904.g36164 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36165 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36165 ⟨trivial, a36164, trivial⟩

theorem a36166 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0904.g36166 ⟨trivial, a36165, a36163, trivial⟩

theorem a36167 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 0, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0904.g36167 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36168 : GoodAt (mkPar 11 4) tab11 [6, 5, 0, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0904.g36168 ⟨a36167, trivial⟩

theorem a36169 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 63 Block0904.g36169 ⟨a36168, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36170 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 22 Block0904.g36170 ⟨a36169, trivial, a36166, trivial, trivial, a36161, trivial⟩

theorem a36171 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0904.g36171 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36172 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0904.g36172 ⟨trivial, trivial, a36171, trivial⟩

theorem a36173 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0904.g36173 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36174 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36174 ⟨trivial, a36173, trivial⟩

theorem a36175 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0904.g36175 ⟨trivial, a36174, a36172, trivial, trivial⟩

theorem a36176 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0904.g36176 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36177 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 4, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0904.g36177 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36178 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 4, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36178 ⟨trivial, a36177, trivial⟩

theorem a36179 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0904.g36179 ⟨trivial, a36178, trivial, trivial⟩

theorem a36180 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0904.g36180 ⟨trivial, a36179, trivial, trivial, a36176, trivial⟩

theorem a36181 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0904.g36181 ⟨trivial, trivial, a36180, trivial⟩

theorem a36182 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0904.g36182 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36183 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0904.g36183 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36184 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0904.g36184 ⟨trivial, trivial, a36183, trivial⟩

theorem a36185 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0904.g36185 ⟨trivial, trivial, a36184, trivial⟩

theorem a36186 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0904.g36186 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36187 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0904.g36187 ⟨trivial, trivial, trivial, a36186, trivial⟩

theorem a36188 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36188 ⟨trivial, a36187, trivial⟩

theorem a36189 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36189 ⟨trivial, a36188, trivial⟩

theorem a36190 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0904.g36190 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36191 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0904.g36191 ⟨a36190, a36189, a36185, trivial, a36182, trivial⟩

theorem a36192 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0904.g36192 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36193 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0904.g36193 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36194 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0904.g36194 ⟨trivial, trivial, a36193, trivial⟩

theorem a36195 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0904.g36195 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36196 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36196 ⟨trivial, a36195, trivial⟩

theorem a36197 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0904.g36197 ⟨trivial, a36196, a36194, trivial, trivial⟩

theorem a36198 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0904.g36198 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36199 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0904.g36199 ⟨trivial, trivial, trivial⟩

theorem a36200 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0905.g36200 ⟨trivial, a36199, trivial, trivial⟩

theorem a36201 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0905.g36201 ⟨trivial, a36200, trivial, a36198, trivial⟩

theorem a36202 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0905.g36202 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36203 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0905.g36203 ⟨trivial, a36202, trivial⟩

theorem a36204 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0905.g36204 ⟨trivial, a36203, trivial⟩

theorem a36205 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0905.g36205 ⟨trivial, a36204, trivial, trivial, trivial, trivial⟩

theorem a36206 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0905.g36206 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36207 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0905.g36207 ⟨trivial, a36206, trivial⟩

theorem a36208 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0905.g36208 ⟨trivial, a36207, trivial, trivial⟩

theorem a36209 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0905.g36209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36210 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0905.g36210 ⟨trivial, a36209, trivial⟩

theorem a36211 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0905.g36211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36212 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0905.g36212 ⟨a36211, a36210, a36208, trivial, a36205, trivial⟩

theorem a36213 : GoodAt (mkPar 11 4) tab11 [1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0905.g36213 ⟨trivial, a36212, trivial⟩

theorem a36214 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0905.g36214 ⟨trivial, a36213, a36201, trivial⟩

theorem a36215 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0905.g36215 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36216 : GoodAt (mkPar 11 4) tab11 [0, 1, 6, 5, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0905.g36216 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36217 : GoodAt (mkPar 11 4) tab11 [1, 6, 5, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0905.g36217 ⟨a36216, trivial⟩

theorem a36218 : GoodAt (mkPar 11 4) tab11 [6, 5, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0905.g36218 ⟨a36217, trivial, trivial⟩

theorem a36219 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0905.g36219 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36220 : GoodAt (mkPar 11 4) tab11 [7, 5, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0905.g36220 ⟨a36219, trivial⟩

theorem a36221 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0905.g36221 ⟨a36220, a36218, trivial, trivial, trivial, trivial, trivial, a36215, trivial⟩

theorem a36222 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0905.g36222 ⟨a36221, a36214, a36197, a36192, trivial, a36191, trivial⟩

theorem a36223 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0905.g36223 ⟨trivial, a36222, trivial⟩

theorem a36224 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0905.g36224 ⟨trivial, trivial, trivial, trivial⟩

theorem a36225 : GoodAt (mkPar 11 4) tab11 [0, 6, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0905.g36225 ⟨a36224, trivial, trivial, trivial, trivial, trivial⟩

theorem a36226 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 7, 6, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0905.g36226 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36227 : GoodAt (mkPar 11 4) tab11 [5, 0, 7, 6, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0905.g36227 ⟨a36226, trivial⟩

theorem a36228 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0905.g36228 ⟨a36227, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36229 : GoodAt (mkPar 11 4) tab11 [7, 6, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0905.g36229 ⟨a36228, trivial⟩

theorem a36230 : GoodAt (mkPar 11 4) tab11 [6, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 126 Block0905.g36230 ⟨a36229, trivial, trivial, trivial, trivial, trivial, trivial, a36225, trivial⟩

theorem a36231 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0905.g36231 ⟨a36230, a36223, a36181, a36175, trivial, trivial, a36170, trivial⟩

theorem a36232 : GoodAt (mkPar 11 4) tab11 [5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0905.g36232 ⟨a36231, trivial⟩

theorem a36233 : GoodAt (mkPar 11 4) tab11 [5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0905.g36233 ⟨a36232, a36158, trivial, trivial, trivial, a35924, trivial⟩

theorem a36234 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0905.g36234 ⟨a36233, a35636, a34932, trivial, trivial, a34542, trivial⟩

theorem a36235 : GoodAt (mkPar 11 4) tab11 [5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0905.g36235 ⟨a36234, a33670, a31804, a30937, trivial, a30933, trivial⟩

theorem a36236 : GoodAt (mkPar 11 4) tab11 [2, 1] :=
  good_split _ _ 300 _ 6 0 Block0905.g36236 ⟨a36235, a28556, a24880, a23924, a23917, a23910, trivial⟩

theorem a36237 : GoodAt (mkPar 11 4) tab11 [1] :=
  good_split _ _ 300 _ 3 0 Block0905.g36237 ⟨a36236, a18932, a18921, trivial⟩

theorem a36238 : GoodAt (mkPar 11 4) tab11 [] :=
  good_split _ _ 300 _ 2 0 Block0905.g36238 ⟨a36237, a10107, trivial⟩

/-- Every reachable leaf from this cycle matches a signed map. -/
theorem census : Good (mkPar 11 4) tab11 (root (mkPar 11 4)) :=
  good_root _ _ a36238

end LinePackings.Census.PackedDisk.Order11.Cycle4
