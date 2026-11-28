module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0800

private def images : List Nat := [
  0x1390c3009582a5733988100959aa373398810093a2a37aba035de40321a51299030097a393335188100938a9f73518810091929f705aa8119d19acad15aa6011d19a56d356e0122456be2a052e6122517b4ab04aa61220fbb4ab152c60118f8cd2b34ea0122056ddea3398810097aaa71352c40094d7c6693398810095b2a713598810093a2a2f700d5b424a121a51519030092b392b628537101441a1703a7651190aa467700d3a5a0a121a535988100959aa2f64e2022ac33be8803aaa23270ba4671214e30097a32339b1c34d6c034165341ca10097ab133341ca10095b313363a034d6c0349651514e30092b32290509161852521d61410c30095929f7b3a035d640321a55505161012419d6008d6611d2442aba31c34cec03416514115718125119614a0c200d4b396901a15611c895d6314a0c200d4bb969ace2022ac33bda803093718545221715ea033a655a62c35660232c34c5ea15e60232a78a56e356e012a457c52c9a8567101441a0d980d5b3a0a121a50522455a6d79c69028537101441a0d558537101441a0d000d3a3a0a121a515660332c54c5ea1566033ac55c52cac0d6610124094f03095818565224f149177181451191b4e2022a833bda804e2022a833bda898095718565220da0096718525220d70095818565224db0093718545220d98096718545220d00093718545220d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32000 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32001 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32002 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32003 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32004 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32005 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32006 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 6 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32007 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32008 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 2, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32009 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32010 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 4, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32011 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32012 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32013 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32014 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32015 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32016 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32017 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32018 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32019 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32020 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32021 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32022 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32023 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32024 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32025 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32026 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32027 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32028 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32029 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32030 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32031 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32032 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (38, 0x186aa830d5a06186e0c315808572850afb0a15f8142c9c28593010b060415d0082c20083bd0507980a0f32081dfc203a5030d560415d20c356c10585030c57040f02042b8008581010ae30215c4042c1008570810ae4021606042c1400047800090020eee041de0083bc80005f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32033 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32034 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (42, 0xfa8212063ec3ea15c798e2ce8c1e1d183e2e1c3c5c3898e46ca99304f34d9986cc110d366599306b306cfc5c2be4b85909707952c980e58aa00ab49b926f542954224f8bc8937aa91536021a19a24355c4886b0e5f931e0a5a243570488718e5fe51a0800302d405a2a98ae9381218b0223d6c39a8c0602f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32035 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (24, 0x519a62a33a41458f0a8cd30519d1ea2c78138c3ba7187b4e30fc862b1d0c563218acc4cd6428ea5f12b58d23a97b487d668ea5fcfa858970e29440c6c7d42c90c623170b25)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32036 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (48, 0x8243b9008635031f6bf63f25cdfa2fb9e2d38dc21d184a4e310ef47acde0f41271b93772d8cee4d69dca36b9984e75d9d6a8d4b9cd0c4b81b286e265ed64669b5664359e806868e6ac87799f9d0291e606468c8c4863d83087291e565cdedab52151336ee2fe7565cdfd2b5214d2b6eb2c5355546c66acb95d51a8f291e32306d0260da0121f5fa43ebb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32037 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32038 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x21439e42873b850e868818bd103192205a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32039 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0800
