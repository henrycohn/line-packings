module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1852

private def images : List Nat := [
  0xbca8f500834c5863c68a93ee0121a50126cabae71a5705d6ce98d202322795e8f500834c586012cea9a035cda86455411017920ce64d561100fa20d05b6f0a8d2023a67552d1600834cdc604a8f500834c586b0d947266401a0b5c2cea8d2023267a3ed1500834cd8689e8a93ee0121a548dd764ea6011512026aab9871a6f074c0435e145090d65004149568190f2026a63ac71a6b048dd564ec60115183a573100da204a010c274ecd5c2a9120c0936eeac165120c09368ebc16554804156167190d3400274ed451189010c2732d25c2a982ecea8d202326775669600878d942a5dd33100d8204a0128cb19c35ce081a6ceaae60341a5032f1a11433be48659d3310158204aa3004149568190f75a153100d9204a5b6d0a8d2023a6710144a22513beed54aefa00834c58610144b49113be8d92aefa00834c58603046256568214f9aecea0d202322703846251969215102e8e98d2023227a4aef500834c586a4acf500834c58655c0414e147190daaece98d2023227045447d2e919db23d1f1936e0121653caef836a012165045849daa71a56e75993500878d1023100263ab19a937b008e131558191204d84abae71a570a5911609479b880700901315791914b5191500877c902040c2bbaad2ad336d2f289de0229236d9f499e2022923a4aef500876c102a008e13156819127299311017a20d0040c2aba655dd2c3da2faa660231631cd2ba46e0231e7040ce909056de8a1da29aae60339a53d22993ee0129a51da2faa66033165a299111017920ce1cd31baea0339a57d2ed99e2022923bd1ed99e2022923008d02399792154051ed99e202292355a8f900876c102652d1500877c90295aaf500876c102149105008fbd186122155008fbc98633a15600899d942359d3600898d14214112700cbad98462a9111017920ce038d0b11834ce8a50090132cf919140299111015920ce55991a00877c902b5111609479b8800388c808cbada48659d3500878d102a5991500877c902008d223991a215601848811cbbcaac45a91609479b88005191500877c90205111609479b880]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 5, 2, 0, 1, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 5, 2, 0, 1, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 1, 2, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 1, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 1, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 5, 2, 0, 1, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 1, 2, 0, 4, 1] 9 447 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 2, 0, 4, 1] 8 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 2, 0, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 2, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 2, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 2, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (30, 0x8253f929275232d4e414100823958f45e31c2dc63593846b2730d64ee1893922f8410248a38a049a1216f01843584708287d9900c1aa818354c306ab860d590c1ab0142bac248a402e29006bac20b8a4c0804780846e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (44, 0x1ac99e939ec91b91ca248572815d80b83e8828550f464d42d130829b0c6b2728d64d43f9a40502b64a057c940af82815d40b8510170931de2f9349396791500ef17d1c08f93495ea6d92a4d13d6940af22815ee0b84641708d192650324c9e649938c9df2193be53277c6609934bc7701602232a0c84503878a070d93062e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (25, 0x32989a6323b4ca626d950f0319eb4612d8e6d92a9786aaaf0d562815e6bad1396f3da2cb249593b42af8a255f10baaf387503cbca42ba540f30a712364c32a298654931328a5062f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (5, 0x331b2a5215d0cc765930ca9b31c36)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 1, 0, 0, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (95, 0x15eec12bdd82d7bb03af76015eebfebdd80d7bb02ad87fb5b0ffaad987ccc53ba8c6234f9d225dd8cd2ab22a384472eec6286fb850df729e45eb3b08825dd8b4cc5627592873314f25dd8d34cad56997bad32f726e1fb34cad6998a74d32ca1a6593cbbb17699338d3267651592bc9316792630f24c5dd5384b4a785694f06d2a8e1a551bb4a782694f0926dbbe173a643c5da878bab071bda4271ac84e328f8b83074ed23632ac552ab88120d0f174e0e9d7c2e74f83a75d036ae1f92a2be948d7d27cefa50a1a543d34a8796950ecf4cd41e4971baa7247925def24bcde4978bc92f07925e8ee1c3dd5393baa6c9754e46d29f59cc74f34a7d471045cde565dbcaccb696516d2ca4da594dae299b4cbc9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 0, 3, 0, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x1a65a3b4a8fcb4187b6830f2cdb5dd89d26)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 1, 0, 0, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (26, 0x3164fbe4bb26c7648f0b9ae3164cf6195a5bec9bf7d932e426d1de7259c1a3f17d93b6426df484db6bce4b51547e62045b42e6bebbd989036a9e06ccb3e939d69500372f3d1cc72edb8114)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 3, 0, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (7, 0xda60270cad0e595956d30116274aec4e98589d32)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1852
