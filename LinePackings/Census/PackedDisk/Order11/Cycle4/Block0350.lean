module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0350

private def images : List Nat := [
  0x1131a0193119cb01194119ca442645468064c467240675482831489388c4d6005c8c22323302a86121e0232868384892e8c202514a9e71cc04608ce52215138c0a4d6c8a4a9232607544682cca102924322f2cd844d5c05c0c204d844c6833bd50009043514c74cc40094c7523348a0604ead72565138c09c1a9aaca271811ab533594947267002da611802511d0626759b880aad3068ce60094474189aca888a852780cd291cc4d6005c8c2611d302a861222230090921756bcc20111283e8d5808e9b1428d1067008c11a8a4426e610149a55138c061225022eae64c8988195119cb008d242891a31c6009447412cac8403408a4399493089981d511a0b9b080a452a79c70019c41498a450946266e02e061448c981543090f7008c11a0a44aa0342a22390a64dc44d410608d25c48aa0193119c90308ea2851920d2851c643402514061220e24e8c5308aa01d311a09a115203222339324514283c06694c2011107524d588c023a08a4d6d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14000 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 8, 4, 1, 0, 1, 0, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14001 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 7, 8, 4, 1, 0, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (86, 0xe31ddc36d1886da3240c96081919c385d17aff7305fe1df47111f83b67b0024c2287c41d5d226c3110757289b285128f8083ab33f085620eac8fc1d215629576a4386588e8b44f132376032c46eddaeddcbc6719623136c89865892ccb11cb76bbc5b1350d622499223eb08a2040abfea152a942a6320571d5d03f8b62c4d2ab93a057185510328157f942a6220571740ae369dd75d2ab94a2527c40abe6815c1cfc0e19f81c540abe47e06c4e2c37195b6136c89a656d8cb415415625a24af4840b200743370226851086a218a8c8315140549841904ce3209a01204b8a3bb514776e210d4031513013dcc0a930604f7341204c013987)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14002 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 7, 8, 4, 1, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14003 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 8, 4, 1, 0, 1, 0, 1, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (42, 0x81923c96b7d20648725adf88193210325ea2ac3440c9888192e588414ae30a95c6156b8c3257186538d01149fcd293f9ad4846ba4fe8b49fd1a8ab83d155f3a2abe53a070e740e2ce81b12064af34ad40819194b42dd2064a440c91a4a8a490325020648525452a3a42e4548298a90591d21762a417454831)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14004 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 8, 4, 1, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14005 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 8, 4, 1, 0, 1, 0, 1, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (34, 0x31303e5b81d3b703a56e0782dc0ef5b81ddc2f1a785e34adc0f8db81f0d0a9fd85e33f42a7ee681f5c8644f90c88adc171e43225c864416e0d07130415f6232b7034d7d8932fb1205b81a9beb0bd85e346fac2fdb81acb703c5720962dc1a1db81aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14006 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 4, 1, 0, 1, 0, 1, 0, 1] 9 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14007 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 0, 1, 0, 1] 9 86 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14008 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14009 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14010 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14011 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14012 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14013 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14014 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14015 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14016 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14017 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 1, 2, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14018 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 0, 1, 2, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14019 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 0, 1, 2, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14020 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 0, 0, 1, 2, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14021 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 2, 1, 0, 1, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14022 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 2, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14023 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 2, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14024 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14025 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14026 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 1, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14027 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 1, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14028 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14029 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14030 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14031 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14032 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14033 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14034 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14035 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14036 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14037 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14038 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 1, 0, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14039 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0350
