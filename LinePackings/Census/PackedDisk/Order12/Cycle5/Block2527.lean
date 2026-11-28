module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2527

private def images : List Nat := [
  0x3398810096acd5133988100969d151aba035de440190d1299030092bd1c935188100969c54f35188100968c94f05aa8119cc8cd6515aa6011cc8cd2b356e01224b2b5f1052e61224a8bda504aa61220a7dda5152c60118a7c66934ea01220b2b6ef3398810090bd553352c4009486be333398810090ad953359881008e9d151700d5b42445090d151903008a959c96285371016a20d003a765118685523700d3a5a045090d359881008eacd5164e2022ac919df403aaa2326685d231214e30092bd1919b1c34d6c401a0b341ca10092bd589341ca10092ad98963a034d6c401a4b1514e300889599105091618579290e1410c30096ac94fb3a035d6440190d5505161017920ce008d6611ca92215a31c34cec401a0b14115718179288c14a0c200c8a59cb01a15611c244aeb14a0c200c8a5dcbace2022ac919ded0309371856a291015ea033a6d2ad3135660232cb1a62f15e60232af3c52b356e012a4d2be299a8567100ca20d0980d5b3a045090d0522455a686bce3028537100ca20d0558537100ca20d0000d3a3a045090d15660332cb2a62f1566033acd2ae29ac0d66100e9204a030958184eb29121491771810a288cb4e2022a8919ded04e2022a8919ded980957184cb2910a00967184c92910700958184cb2912b00937184ca2910980967184ca2910000937184ca2910]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 6 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 2, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 0, 5, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (38, 0x186aa830d5a06186e0c315808572850afb0a15f8142c9c28593010b060415d0082c20083bd0507980a0f32081dfc203a5030d560415d20c356c10585030c57040f02042b8008581010ae30215c4042c1008570810ae4021606042c1400047800090020eee041de0083bc80005f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (42, 0xfa8212063ec3ea15c798e2ce8c1e1d183e2e1c3c5c3898e46ca99304f34d9986cc110d366599306b306cfc5c2be4b85909707952c980e58aa00ab49b926f542954224f8bc8937aa91536021a19a24355c4886b0e5f931e0a5a243570488718e5fe51a0800302d405a2a98ae9381218b0223d6c39a8c0602f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (24, 0x519a62a33a41458f0a8cd30519d1ea2c78138c3ba7187b4e30fc862b1d0c563218acc4cd6428ea5f12b58d23a97b487d668ea5fcfa858970e29440c6c7d42c90c623170b25)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (48, 0x8243b9008635031f6bf63f25cdfa2fb9e2d38dc21d184a4e310ef47acde0f41271b93772d8cee4d69dca36b9984e75d9d6a8d4b9cd0c4b81b286e265ed64669b5664359e806868e6ac87799f9d0291e606468c8c4863d83087291e565cdedab52151336ee2fe7565cdfd2b5214d2b6eb2c5355546c66acb95d51a8f291e32306d0260da0121f5fa43ebb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2527
