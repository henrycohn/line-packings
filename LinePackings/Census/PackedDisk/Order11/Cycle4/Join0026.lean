module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0104
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0105
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0106
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0107
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0025

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a4160 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0104.g4160 ⟨a4159, trivial, trivial, trivial⟩

theorem a4161 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4161 ⟨trivial, a4160, trivial⟩

theorem a4162 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0104.g4162 ⟨trivial, trivial, trivial⟩

theorem a4163 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0104.g4163 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4164 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0104.g4164 ⟨a4163, a4162, a4161, trivial⟩

theorem a4165 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0104.g4165 ⟨trivial, trivial, trivial⟩

theorem a4166 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0104.g4166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4167 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0104.g4167 ⟨a4166, a4165, a4164, trivial⟩

theorem a4168 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4168 ⟨trivial, a4167, trivial⟩

theorem a4169 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0104.g4169 ⟨trivial, trivial, trivial, trivial⟩

theorem a4170 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0104.g4170 ⟨trivial, trivial, a4169, trivial⟩

theorem a4171 : GoodAt (mkPar 11 4) tab11 [4, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0104.g4171 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4172 : GoodAt (mkPar 11 4) tab11 [0, 1, 6, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0104.g4172 ⟨trivial, trivial, trivial, trivial⟩

theorem a4173 : GoodAt (mkPar 11 4) tab11 [1, 6, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4173 ⟨trivial, a4172, trivial⟩

theorem a4174 : GoodAt (mkPar 11 4) tab11 [6, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0104.g4174 ⟨trivial, a4173, trivial, trivial⟩

theorem a4175 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 8, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0104.g4175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4176 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 8, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4176 ⟨trivial, a4175, trivial⟩

theorem a4177 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 8, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0104.g4177 ⟨trivial, a4176, trivial, trivial, trivial, trivial⟩

theorem a4178 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 8, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4178 ⟨trivial, a4177, trivial⟩

theorem a4179 : GoodAt (mkPar 11 4) tab11 [0, 0, 8, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0104.g4179 ⟨trivial, trivial, a4178, trivial⟩

theorem a4180 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 8, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0104.g4180 ⟨trivial, trivial, trivial, trivial⟩

theorem a4181 : GoodAt (mkPar 11 4) tab11 [2, 0, 8, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4181 ⟨trivial, a4180, trivial⟩

theorem a4182 : GoodAt (mkPar 11 4) tab11 [0, 8, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0104.g4182 ⟨trivial, a4181, trivial, a4179, trivial⟩

theorem a4183 : GoodAt (mkPar 11 4) tab11 [8, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4183 ⟨trivial, a4182, trivial⟩

theorem a4184 : GoodAt (mkPar 11 4) tab11 [9, 6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0104.g4184 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4185 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 10 174 Block0104.g4185 ⟨a4184, a4183, trivial, a4174, trivial, a4171, trivial, trivial, trivial, a4170, trivial⟩

theorem a4186 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 2 Block0104.g4186 ⟨a4185, a4168, a4157, a4153, a4148, trivial, a4146, trivial⟩

theorem a4187 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0104.g4187 ⟨a4186, trivial, trivial⟩

theorem a4188 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0104.g4188 ⟨trivial, trivial, trivial, trivial⟩

theorem a4189 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0104.g4189 ⟨a4188, trivial, trivial⟩

theorem a4190 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0104.g4190 ⟨trivial, trivial, trivial⟩

theorem a4191 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0104.g4191 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4192 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0104.g4192 ⟨a4191, a4190, trivial⟩

theorem a4193 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4193 ⟨trivial, a4192, trivial⟩

theorem a4194 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0104.g4194 ⟨trivial, trivial, trivial, trivial⟩

theorem a4195 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4195 ⟨trivial, a4194, trivial⟩

theorem a4196 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0104.g4196 ⟨trivial, a4195, trivial, trivial, trivial, trivial, trivial⟩

theorem a4197 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0104.g4197 ⟨a4196, a4193, trivial, trivial⟩

theorem a4198 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4198 ⟨trivial, a4197, trivial⟩

theorem a4199 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0104.g4199 ⟨trivial, trivial, trivial, trivial⟩

theorem a4200 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4200 ⟨trivial, a4199, trivial⟩

theorem a4201 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0105.g4201 ⟨trivial, a4200, trivial, trivial, trivial⟩

theorem a4202 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0105.g4202 ⟨a4201, a4198, a4189, trivial⟩

theorem a4203 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0105.g4203 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4204 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0105.g4204 ⟨a4203, trivial, trivial, trivial, trivial⟩

theorem a4205 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0105.g4205 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4206 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4206 ⟨trivial, a4205, trivial⟩

theorem a4207 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0105.g4207 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4208 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0105.g4208 ⟨a4207, a4206, trivial, trivial, a4204, trivial⟩

theorem a4209 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0105.g4209 ⟨a4208, trivial, trivial⟩

theorem a4210 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0105.g4210 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4211 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0105.g4211 ⟨a4210, trivial, trivial, trivial⟩

theorem a4212 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0105.g4212 ⟨a4211, a4209, trivial⟩

theorem a4213 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0105.g4213 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4214 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0105.g4214 ⟨a4213, trivial⟩

theorem a4215 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0105.g4215 ⟨trivial, trivial, trivial, trivial⟩

theorem a4216 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4216 ⟨trivial, a4215, trivial⟩

theorem a4217 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4217 ⟨trivial, a4216, trivial⟩

theorem a4218 : GoodAt (mkPar 11 4) tab11 [4, 1, 1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0105.g4218 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4219 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0105.g4219 ⟨a4218, trivial, trivial, trivial, a4217, trivial⟩

theorem a4220 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0105.g4220 ⟨a4219, a4214, trivial⟩

theorem a4221 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0105.g4221 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4222 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0105.g4222 ⟨trivial, trivial, a4221, trivial⟩

theorem a4223 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 2, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0105.g4223 ⟨trivial, trivial, trivial, trivial⟩

theorem a4224 : GoodAt (mkPar 11 4) tab11 [5, 3, 2, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4224 ⟨trivial, a4223, trivial⟩

theorem a4225 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0105.g4225 ⟨trivial, a4224, trivial, trivial, trivial, trivial, a4222, trivial⟩

theorem a4226 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0105.g4226 ⟨a4225, trivial, trivial, trivial, trivial⟩

theorem a4227 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0105.g4227 ⟨a4226, a4220, a4212, trivial⟩

theorem a4228 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0105.g4228 ⟨trivial, trivial, trivial, trivial⟩

theorem a4229 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4229 ⟨trivial, a4228, trivial⟩

theorem a4230 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0105.g4230 ⟨trivial, trivial, a4229, trivial⟩

theorem a4231 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0105.g4231 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4232 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0105.g4232 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4233 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4233 ⟨trivial, a4232, trivial⟩

theorem a4234 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0105.g4234 ⟨trivial, a4233, trivial, trivial, trivial, trivial, trivial, a4231, trivial⟩

theorem a4235 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0105.g4235 ⟨a4234, trivial, trivial, a4230, trivial⟩

theorem a4236 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0105.g4236 ⟨a4235, a4227, trivial⟩

theorem a4237 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0105.g4237 ⟨trivial, trivial, trivial⟩

theorem a4238 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4238 ⟨trivial, a4237, trivial⟩

theorem a4239 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0105.g4239 ⟨a4238, a4236, trivial⟩

theorem a4240 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0106.g4240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4241 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0106.g4241 ⟨a4240, trivial, trivial⟩

theorem a4242 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0106.g4242 ⟨a4241, trivial⟩

theorem a4243 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0106.g4243 ⟨trivial, trivial, trivial, trivial⟩

theorem a4244 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0106.g4244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4245 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0106.g4245 ⟨a4244, a4243, trivial⟩

theorem a4246 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0106.g4246 ⟨trivial, a4245, a4242, trivial⟩

theorem a4247 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0106.g4247 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4248 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0106.g4248 ⟨a4247, a4246, trivial⟩

theorem a4249 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0106.g4249 ⟨trivial, trivial, trivial⟩

theorem a4250 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0106.g4250 ⟨trivial, trivial, trivial⟩

theorem a4251 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4251 ⟨trivial, a4250, trivial⟩

theorem a4252 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0106.g4252 ⟨trivial, a4251, trivial, trivial, trivial⟩

theorem a4253 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 5, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0106.g4253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4254 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0106.g4254 ⟨a4253, trivial, trivial⟩

theorem a4255 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4255 ⟨trivial, a4254, trivial⟩

theorem a4256 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0106.g4256 ⟨trivial, trivial, trivial⟩

theorem a4257 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0106.g4257 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4258 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0106.g4258 ⟨a4257, a4256, a4255, trivial⟩

theorem a4259 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0106.g4259 ⟨trivial, trivial, trivial, trivial⟩

theorem a4260 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4260 ⟨trivial, a4259, trivial⟩

theorem a4261 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0106.g4261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4262 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0106.g4262 ⟨a4261, a4260, a4258, trivial⟩

theorem a4263 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4263 ⟨trivial, a4262, trivial⟩

theorem a4264 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0106.g4264 ⟨trivial, trivial, trivial, trivial⟩

theorem a4265 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0106.g4265 ⟨trivial, trivial, a4264, trivial⟩

theorem a4266 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 7, 6, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0106.g4266 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4267 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 7, 6, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4267 ⟨trivial, a4266, trivial⟩

theorem a4268 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0106.g4268 ⟨trivial, trivial, a4267, trivial⟩

theorem a4269 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0106.g4269 ⟨trivial, trivial, trivial, a4268, trivial⟩

theorem a4270 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4270 ⟨trivial, a4269, trivial⟩

theorem a4271 : GoodAt (mkPar 11 4) tab11 [8, 6, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0106.g4271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4272 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 9 126 Block0106.g4272 ⟨a4271, a4270, trivial, trivial, trivial, trivial, trivial, trivial, a4265, trivial⟩

theorem a4273 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 18 Block0106.g4273 ⟨a4272, a4263, trivial, a4252, a4249, trivial, a4248, trivial⟩

theorem a4274 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0106.g4274 ⟨a4273, a4239, trivial, trivial⟩

theorem a4275 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0106.g4275 ⟨trivial, trivial, trivial⟩

theorem a4276 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4276 ⟨trivial, a4275, trivial⟩

theorem a4277 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0106.g4277 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4278 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0106.g4278 ⟨a4277, a4276, trivial, trivial⟩

theorem a4279 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4279 ⟨trivial, a4278, trivial⟩

theorem a4280 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0107.g4280 ⟨a4279, a4274, trivial⟩

theorem a4281 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0107.g4281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4282 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0107.g4282 ⟨a4281, trivial, trivial, trivial⟩

theorem a4283 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4283 ⟨trivial, a4282, trivial⟩

theorem a4284 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0107.g4284 ⟨trivial, trivial, trivial⟩

theorem a4285 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0107.g4285 ⟨trivial, a4284, a4283, trivial⟩

theorem a4286 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0107.g4286 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4287 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0107.g4287 ⟨a4286, a4285, trivial⟩

theorem a4288 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4288 ⟨trivial, a4287, trivial⟩

theorem a4289 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0107.g4289 ⟨trivial, trivial, trivial, trivial⟩

theorem a4290 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4290 ⟨trivial, a4289, trivial⟩

theorem a4291 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0107.g4291 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4292 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0107.g4292 ⟨trivial, trivial, trivial, trivial⟩

theorem a4293 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0107.g4293 ⟨trivial, trivial, a4292, trivial⟩

theorem a4294 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4294 ⟨trivial, a4293, trivial⟩

theorem a4295 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0107.g4295 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4296 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 54 Block0107.g4296 ⟨a4295, a4294, trivial, trivial, a4291, trivial, trivial, a4290, trivial⟩

theorem a4297 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0107.g4297 ⟨a4296, a4288, trivial, trivial⟩

theorem a4298 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0107.g4298 ⟨trivial, trivial, trivial, trivial⟩

theorem a4299 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0107.g4299 ⟨trivial, trivial, trivial, trivial⟩

theorem a4300 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4300 ⟨trivial, a4299, trivial⟩

theorem a4301 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0107.g4301 ⟨trivial, a4300, trivial, a4298, trivial⟩

theorem a4302 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0107.g4302 ⟨trivial, trivial, a4301, trivial⟩

theorem a4303 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0107.g4303 ⟨trivial, trivial, trivial⟩

theorem a4304 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4304 ⟨trivial, a4303, trivial⟩

theorem a4305 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0107.g4305 ⟨trivial, a4304, trivial, trivial, trivial⟩

theorem a4306 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0107.g4306 ⟨trivial, trivial, trivial⟩

theorem a4307 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 4, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0107.g4307 ⟨trivial, trivial, trivial⟩

theorem a4308 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 4, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0107.g4308 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4309 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 4, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0107.g4309 ⟨a4308, a4307, trivial⟩

theorem a4310 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 4, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4310 ⟨trivial, a4309, trivial⟩

theorem a4311 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 4, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0107.g4311 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4312 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0107.g4312 ⟨a4311, a4310, trivial, trivial, trivial⟩

theorem a4313 : GoodAt (mkPar 11 4) tab11 [2, 4, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4313 ⟨trivial, a4312, trivial⟩

theorem a4314 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0107.g4314 ⟨trivial, a4313, a4306, a4305, trivial⟩

theorem a4315 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0107.g4315 ⟨trivial, trivial, trivial⟩

theorem a4316 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0107.g4316 ⟨trivial, trivial, a4315, trivial⟩

theorem a4317 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0107.g4317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4318 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0107.g4318 ⟨a4317, trivial, trivial, trivial, trivial⟩

theorem a4319 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4319 ⟨trivial, a4318, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
