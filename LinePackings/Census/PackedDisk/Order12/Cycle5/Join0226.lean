module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0904
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0905
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0906
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0907
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0225

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a36160 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36160 ⟨trivial, a36159, trivial⟩

theorem a36161 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0904.g36161 ⟨trivial, trivial, trivial⟩

theorem a36162 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0904.g36162 ⟨trivial, a36161, trivial, trivial, trivial, trivial, trivial⟩

theorem a36163 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0904.g36163 ⟨a36162, a36160, trivial, trivial⟩

theorem a36164 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0904.g36164 ⟨trivial, trivial, trivial⟩

theorem a36165 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0904.g36165 ⟨trivial, trivial, a36164, trivial⟩

theorem a36166 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36166 ⟨trivial, a36165, trivial⟩

theorem a36167 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36167 ⟨trivial, a36166, trivial⟩

theorem a36168 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0904.g36168 ⟨trivial, a36167, trivial, trivial⟩

theorem a36169 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36169 ⟨trivial, a36168, trivial⟩

theorem a36170 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0904.g36170 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36171 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0904.g36171 ⟨a36170, a36169, trivial, a36163, trivial⟩

theorem a36172 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36172 ⟨trivial, a36171, trivial⟩

theorem a36173 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0904.g36173 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36174 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0904.g36174 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36175 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0904.g36175 ⟨trivial, trivial, trivial, trivial, a36174, trivial⟩

theorem a36176 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36176 ⟨trivial, a36175, trivial⟩

theorem a36177 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 382 Block0904.g36177 ⟨trivial, a36176, trivial, trivial, trivial, trivial, trivial, trivial, a36173, trivial⟩

theorem a36178 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0904.g36178 ⟨a36177, a36172, trivial, trivial, trivial, trivial, a36154, trivial⟩

theorem a36179 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0904.g36179 ⟨a36178, a36151, a36124, a36121, trivial⟩

theorem a36180 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0904.g36180 ⟨trivial, trivial, trivial⟩

theorem a36181 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0904.g36181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36182 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0904.g36182 ⟨a36181, trivial, trivial⟩

theorem a36183 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36183 ⟨trivial, a36182, trivial⟩

theorem a36184 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0904.g36184 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36185 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0904.g36185 ⟨a36184, a36183, trivial, trivial, trivial⟩

theorem a36186 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0904.g36186 ⟨a36185, trivial, trivial⟩

theorem a36187 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0904.g36187 ⟨trivial, trivial, trivial, trivial⟩

theorem a36188 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36188 ⟨trivial, a36187, trivial⟩

theorem a36189 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0904.g36189 ⟨trivial, a36188, trivial, trivial, trivial, trivial⟩

theorem a36190 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0904.g36190 ⟨a36189, a36186, trivial⟩

theorem a36191 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0904.g36191 ⟨trivial, trivial, trivial, trivial⟩

theorem a36192 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0904.g36192 ⟨trivial, trivial, trivial, trivial⟩

theorem a36193 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0904.g36193 ⟨trivial, trivial, trivial, trivial⟩

theorem a36194 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36194 ⟨trivial, a36193, trivial⟩

theorem a36195 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0904.g36195 ⟨trivial, a36194, a36192, trivial⟩

theorem a36196 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0904.g36196 ⟨trivial, a36195, trivial⟩

theorem a36197 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0904.g36197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36198 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0904.g36198 ⟨a36197, a36196, trivial, trivial, a36191, trivial⟩

theorem a36199 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0904.g36199 ⟨a36198, a36190, trivial⟩

theorem a36200 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0905.g36200 ⟨trivial, a36199, trivial⟩

theorem a36201 : GoodAt (mkPar 12 5) tab12 [2, 4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0905.g36201 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36202 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0905.g36202 ⟨a36201, a36200, a36180, trivial⟩

theorem a36203 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0905.g36203 ⟨trivial, trivial, trivial⟩

theorem a36204 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0905.g36204 ⟨trivial, trivial, a36203, trivial⟩

theorem a36205 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0905.g36205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36206 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0905.g36206 ⟨a36205, trivial, trivial, trivial, trivial⟩

theorem a36207 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0905.g36207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36208 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0905.g36208 ⟨a36207, a36206, trivial⟩

theorem a36209 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0905.g36209 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36210 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0905.g36210 ⟨a36209, trivial, a36208, trivial⟩

theorem a36211 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0905.g36211 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36212 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0905.g36212 ⟨trivial, trivial, trivial, trivial⟩

theorem a36213 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0905.g36213 ⟨trivial, trivial, a36212, trivial⟩

theorem a36214 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0905.g36214 ⟨trivial, a36213, trivial⟩

theorem a36215 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0905.g36215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36216 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0905.g36216 ⟨a36215, a36214, trivial, trivial, trivial, a36211, trivial⟩

theorem a36217 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0905.g36217 ⟨a36216, a36210, trivial⟩

theorem a36218 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0905.g36218 ⟨trivial, a36217, trivial⟩

theorem a36219 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0905.g36219 ⟨trivial, trivial, trivial⟩

theorem a36220 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0905.g36220 ⟨trivial, trivial, trivial, trivial⟩

theorem a36221 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0905.g36221 ⟨trivial, trivial, trivial⟩

theorem a36222 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0905.g36222 ⟨trivial, trivial, a36221, trivial⟩

theorem a36223 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0905.g36223 ⟨trivial, a36222, trivial⟩

theorem a36224 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0905.g36224 ⟨trivial, a36223, a36220, trivial⟩

theorem a36225 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0905.g36225 ⟨trivial, a36224, trivial⟩

theorem a36226 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0905.g36226 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36227 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0905.g36227 ⟨a36226, a36225, trivial, trivial, trivial, trivial, a36219, trivial⟩

theorem a36228 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0905.g36228 ⟨a36227, a36218, a36204, trivial, trivial⟩

theorem a36229 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0905.g36229 ⟨a36228, trivial, trivial⟩

theorem a36230 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0905.g36230 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36231 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0905.g36231 ⟨a36230, trivial, trivial⟩

theorem a36232 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0905.g36232 ⟨trivial, trivial, trivial, trivial⟩

theorem a36233 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0905.g36233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36234 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0905.g36234 ⟨a36233, a36232, trivial⟩

theorem a36235 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0905.g36235 ⟨trivial, a36234, trivial⟩

theorem a36236 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0905.g36236 ⟨trivial, a36235, trivial, trivial⟩

theorem a36237 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0905.g36237 ⟨trivial, a36236, trivial⟩

theorem a36238 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0905.g36238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36239 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0905.g36239 ⟨a36238, a36237, trivial, trivial, a36231, trivial⟩

theorem a36240 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0906.g36240 ⟨a36239, a36229, trivial⟩

theorem a36241 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0906.g36241 ⟨trivial, trivial, trivial, trivial⟩

theorem a36242 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0906.g36242 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36243 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0906.g36243 ⟨a36242, a36241, trivial⟩

theorem a36244 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0906.g36244 ⟨trivial, trivial, trivial, trivial⟩

theorem a36245 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0906.g36245 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36246 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0906.g36246 ⟨a36245, a36244, trivial⟩

theorem a36247 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0906.g36247 ⟨trivial, a36246, trivial⟩

theorem a36248 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0906.g36248 ⟨trivial, a36247, trivial⟩

theorem a36249 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0906.g36249 ⟨trivial, trivial, trivial, trivial⟩

theorem a36250 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0906.g36250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36251 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0906.g36251 ⟨a36250, a36249, trivial⟩

theorem a36252 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0906.g36252 ⟨trivial, a36251, trivial⟩

theorem a36253 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0906.g36253 ⟨trivial, trivial, trivial, trivial⟩

theorem a36254 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0906.g36254 ⟨trivial, a36253, trivial⟩

theorem a36255 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0906.g36255 ⟨trivial, a36254, trivial⟩

theorem a36256 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 223 Block0906.g36256 ⟨trivial, trivial, a36255, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36257 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0906.g36257 ⟨a36256, a36252, a36248, trivial, trivial, a36243, trivial⟩

theorem a36258 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0906.g36258 ⟨a36257, trivial, trivial⟩

theorem a36259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0906.g36259 ⟨trivial, trivial, trivial, trivial⟩

theorem a36260 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0906.g36260 ⟨trivial, trivial, trivial⟩

theorem a36261 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0906.g36261 ⟨trivial, a36260, trivial, trivial, a36259, trivial⟩

theorem a36262 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0906.g36262 ⟨a36261, a36258, trivial⟩

theorem a36263 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0906.g36263 ⟨trivial, a36262, trivial⟩

theorem a36264 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0906.g36264 ⟨trivial, trivial, trivial⟩

theorem a36265 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0906.g36265 ⟨trivial, a36264, trivial⟩

theorem a36266 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0906.g36266 ⟨trivial, a36265, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36267 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0906.g36267 ⟨a36266, trivial, trivial⟩

theorem a36268 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0906.g36268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36269 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0906.g36269 ⟨a36268, trivial, trivial⟩

theorem a36270 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0906.g36270 ⟨trivial, a36269, trivial⟩

theorem a36271 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0906.g36271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36272 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0906.g36272 ⟨a36271, a36270, a36267, trivial⟩

theorem a36273 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0906.g36273 ⟨trivial, trivial, trivial, trivial⟩

theorem a36274 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0906.g36274 ⟨trivial, a36273, trivial⟩

theorem a36275 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0906.g36275 ⟨trivial, trivial, a36274, trivial⟩

theorem a36276 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0906.g36276 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36277 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0906.g36277 ⟨trivial, a36276, trivial⟩

theorem a36278 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0906.g36278 ⟨trivial, trivial, a36277, trivial⟩

theorem a36279 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0906.g36279 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36280 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0907.g36280 ⟨trivial, trivial, trivial, trivial, trivial, a36279, trivial⟩

theorem a36281 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0907.g36281 ⟨a36280, a36278, trivial⟩

theorem a36282 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0907.g36282 ⟨trivial, a36281, trivial⟩

theorem a36283 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0907.g36283 ⟨trivial, trivial, trivial, trivial⟩

theorem a36284 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0907.g36284 ⟨trivial, a36283, trivial⟩

theorem a36285 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0907.g36285 ⟨trivial, a36284, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36286 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0907.g36286 ⟨a36285, a36282, trivial, trivial⟩

theorem a36287 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0907.g36287 ⟨trivial, trivial, trivial, trivial⟩

theorem a36288 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0907.g36288 ⟨trivial, a36287, trivial⟩

theorem a36289 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0907.g36289 ⟨trivial, a36288, trivial⟩

theorem a36290 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0907.g36290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36291 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0907.g36291 ⟨a36290, a36289, trivial, trivial⟩

theorem a36292 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0907.g36292 ⟨trivial, a36291, trivial⟩

theorem a36293 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0907.g36293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36294 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0907.g36294 ⟨a36293, a36292, a36286, trivial⟩

theorem a36295 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0907.g36295 ⟨trivial, a36294, trivial⟩

theorem a36296 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0907.g36296 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36297 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0907.g36297 ⟨trivial, trivial, trivial⟩

theorem a36298 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0907.g36298 ⟨trivial, a36297, trivial⟩

theorem a36299 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0907.g36299 ⟨trivial, a36298, trivial, trivial, trivial⟩

theorem a36300 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0907.g36300 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36301 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0907.g36301 ⟨trivial, a36300, trivial⟩

theorem a36302 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0907.g36302 ⟨trivial, a36301, trivial, a36299, trivial⟩

theorem a36303 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0907.g36303 ⟨trivial, a36302, trivial⟩

theorem a36304 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0907.g36304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36305 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0907.g36305 ⟨a36304, a36303, trivial, trivial, trivial, trivial, trivial, a36296, trivial⟩

theorem a36306 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0907.g36306 ⟨a36305, a36295, a36275, trivial, trivial, a36272, trivial⟩

theorem a36307 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0907.g36307 ⟨a36306, a36263, a36240, trivial⟩

theorem a36308 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0907.g36308 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36309 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0907.g36309 ⟨a36308, trivial, trivial, trivial⟩

theorem a36310 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0907.g36310 ⟨trivial, a36309, trivial⟩

theorem a36311 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0907.g36311 ⟨a36310, a36307, trivial⟩

theorem a36312 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0907.g36312 ⟨trivial, trivial, trivial⟩

theorem a36313 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0907.g36313 ⟨trivial, a36312, trivial⟩

theorem a36314 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0907.g36314 ⟨trivial, a36313, trivial, trivial, trivial⟩

theorem a36315 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0907.g36315 ⟨a36314, trivial, trivial⟩

theorem a36316 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0907.g36316 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36317 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0907.g36317 ⟨a36316, trivial, trivial, a36315, trivial⟩

theorem a36318 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0907.g36318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36319 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0907.g36319 ⟨a36318, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
