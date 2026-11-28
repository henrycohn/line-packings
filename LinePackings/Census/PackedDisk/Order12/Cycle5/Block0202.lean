module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0202

private def images : List Nat := [
  0x3398810093546f43398810094546f2a3e2255a674b080129903009472676351881009153ef2351881009253ef005aa8119d3595b015aa6011d34adb0356e01224d7c544052e61224f6957004aa6122176956e152c6011919a56e34ea01220dbbd44339881009554e36352c40094f8cd2c339881009654e343598810094545f2700d5b4242434ab1519030096725736285371008342f503a765119548cf1700d3a5a02434ab3598810093545f464e2022ac77d10203aaa2327748cf11214e3009464676935e2452e78a880341ca1009562676341ca10096626746be22452e79a8801514e3009664533050916184a43ad31410c3009253ef4bbe22552674b080550516100833ad3008d6611c885573ab5e244ae78a880141157180a232d314a0c200d672d3501a15611d2bac6914a0c200d772d35ace2022ac77b502030937184a442f515ea033a6b4c58435660232c98bd4215e60232b14adc6356e012a4f8a5849a85671008341b5980d5b3a02434ab0522455a6f38d2c0285371008341b55585371008341b5000d3a3a02434ab15660332c98bd441566033acb8a584ac0d661008129f3030958184a449f7149177180a23235b4e2022a877b50204e2022a877b502980957184a441b7a00967184a441b3700958184a449b7b00937184a441b5980967184a441b5000937184a441b5]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 6 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 2, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 3, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (38, 0x186aa830d5a06186e0c315808572850afb0a15f8142c9c28593010b060415d0082c20083bd0507980a0f32081dfc203a5030d560415d20c356c10585030c57040f02042b8008581010ae30215c4042c1008570810ae4021606042c1400047800090020eee041de0083bc80005f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (42, 0xfa82120e3ec3ea15c798e2cecc1e1d983e2e1c3c5c3898e46ca99304f34d9986cc110d366599306b306cfc5c2be4b85909707952c980e58aa00ab49b926f542954224f8bc8937aa91536021a19a24355c4886b0e5f931e0a5a243570488718e5fe51a0800302d405a2a98ae9381218b0223d6c39a8c0602f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (24, 0x519a62a33a41458f0a8cd30519d1ea2c7813cc3ba7987b4f30fc862b1d0c563218acc4cd6428ea5f12b58d23a97b497d668ea5fcfa858970e29440c6c7d42c90c623170b25)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (48, 0x8243b9008635071f6bfe3f25cdfa2fb9e2d3cdc21d984a4f310ef47acde0f41279b93772d8cee4d69dca36b9984e75d9d6a8d4b9cd0c4b81b286e265ed64669b5664359e806868e6ac87799f9d0291e606468c8c4863d83087291e565cdedab52151336ee2fe7565cdfd2b5214d2b6eb2c5355546c66acb95d51a8f291e32306d0260da0125f5fa4bebb)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0202
