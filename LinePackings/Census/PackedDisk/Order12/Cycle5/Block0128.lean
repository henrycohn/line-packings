module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0128

private def images : List Nat := [
  0x100a122477b6b08008674aed58d35100ca44af1795b522ac063a7548cf150082652ef89d3395e144080c339650094623acd9a6340008254aad79d31100c884aef69575008c4652ef8a57312004952e77b57020154119c99ddb001048652e78cd6e02563acdcc200d000806522857c66c0008a119c99d5b030048232cb9c5f40114263ad59a4f1100ce22a8dbc5331008a33acdacd310080654aa57c52c03080a3a6b48cf10004622a898bdb240a54011878dd6e4d563bcdcc200d050804452e78bdb265880a3a6b48cf19d523bc58a200ce73080b42ab48cf301046552e98bdb2010c2732d19a575acd23bc58a200ce01046532c99c5f400004122477b5700104a33ac99d5b00008063a6b48cf101882742cdaad331014623acd9a63400886442cbab5f20104c552e989df22028a119c99ddb01200a952e7795b00104a652e78a66e0118271a17aad333008e1224bbb6343004e232cb9a634011c262a9789d33100c822a4dbbe341008833acd9ae340114063a7548cf1000462328b8a5f20014411a09ab5f20400674aa558d2c50916011c79d5b05090c01207addf223a0062ad499c695080c452e7895f20184483ac9aadb2201cc122878dd7201844752e99adb02018a122477deb001a0412ac99bdb4008865224dbbe34010cc12a898bef2008c48224fbb57500904819d3aadb72014c11a09addf2011c062a9289c690104c33ac99aeb00004433a899adb00104642a51bbdb5000805323348cef010483328fbc5733004443ad19adb51180c2220baddf2100c463ad59ad315008264af579d311100a3220fab676100c8742b769573008c464af57a5711100833acd9ae340088652213ab5f7008c472217ab57310088619d59ae37201cc3091195d7523140b3a7548cf10184443ad19adb501046532938a5f7231c0b2a9289c690104a3328f8a676000443328f8a573000035a5cc200d0000002322b48cef0184463ad59ad311008642a51bbdb52004652213ab5f7008c4732978a573008c443ad19adb5100883328fbc5730184472217ab5733080e41153a45b711008619d59ae370104662a55bbd31010c242a51bbdb540804542d3ab4ef01046442ab6bef2310026522f4ae76138c0855692b6f2100ce44af1695753080475a6d5a6341180475a695b6b011006442af6ae76338408556d2a676010c26522b4bef212080549f13b6b65104095ded3a6341200485aab69df20104654aed7a634008c46522f4ae763004475a695b6b01180e44ae56c68a100c475a6d5a6340104654ae97b6b001048652e78ae6e00886442ab6bef2008c4442af6ae761008833a6d5c6f40000072ca76a040,
  0x188284aef6ad35008865228d7c6760104e65a6b49e3420182342cfaad337120062ad499c695098801a457deb00104c75a674aeb0201861224bbbe34000c412a898bdb20090433ad19adb50098a01a457d5300014223a8d9a4f1bca8d82c674b880008c4532c99c5f4611c0b2a9289c6901882742b76ad3340a92019c55de2c2300ab522f38d3310106232cb9c5f400886442b35b5f72018e11a495de34bca8f434a35c0c01008a322517b6b6300901228b6be760184483ab34adb7100ca2328f8a676100c822a8d7c6760004623a6d5a6340100a6522f38d33008c444af17b57510088342af6ae76000c22328f8a57300082342af6ad33041c430913a35770004a2322f3a6746004a23a713a6b610106511959c5f7008c4822577b57500904819d79adb5001c430911935750104c33a714aeb60004433a714adb551014122076de6e3004483ac9aadb230044752e99adb00184c22a497deb0100c48224fbb5755100c122477deb0100865224dbbe349a6a3bc58a200ce0100a122076d66e100c4742cdaad331008654acdabd3161140b3a7548cf110086442cbab5f21594801a056d66e0288c11a09addf270086b42ad58d330184c22a898bef211808552e57c66c1181044ae56be8a3004e85aa9595b21100a44ae77b6b050082a4aed79d3103a0430913a357751016122477b6b0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xf888)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x89250078dfa0606350512510498df0392510212500118df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x98635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xf0dfa0e12500d18df0cf5d10b98df0a9250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x159251148de9130de9121251118634100634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x1686350e06340d0bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x198634180635178bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x2112512092511f86351e92501d98df1c12501b0dfa1a18df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x220635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x24788b237889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x2e924d2696892696a72d124f2c18de2b4dc22a4e1329c5c22845c227cdc2268ad625805e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x36922735861934063333c67b3246811f876e310d943085a02f0741)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x39133e37930c39076e38000b378746)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x41bbe940472740472b3f199e3e999d2b4dc72a4d932a4dc33dcf2f27cdc43c83ca3bc6bd3a836b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x5b4af23db2ad3db2c341e4033d9db03d9dbd58198f5a64025998e158199b5819895a691559934b5819975797a356402556402e3d8d5e55996f55997555996355996c27cd8750f5bd5464ee53c72853c60646cb4c27cdb75245f651e4ef5092394f12384d05595092094f13074e03c74d03614b04074c83364b040645114a27cd78430d084adfe649e293430d5848dd62477245431d9e46d3e1431da44253ea4539a3431c8544c5eb431ca8426980)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x5f3d3e3dbd3f7496f25f30ec5f1d6a6216f1753753748b113d8d52739af0676ef96339a0676cc16339a172052d6a014371845970808e6f45e26e507c6d92b16c12ad6b84006a014269008d665f9f6339a2665f9c6339a45f0d5168b76b676faf665f98651aec64376b6339a3620b0f61ccc6603a842b4dc15f4e4f5e00025dc6fa5c002a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x82c6ab8a5f90898d4684bc068863b186d3dd870aac858df884bc0784bc0482c6e186d39c858df784bc0583505c82c6fa7bd4d17e69817bd4e9815d67770f577d538f804f467f02e17f03d47e69807687827d538b7c4e147bd4bc7af59179538b78836b770e1c768da2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x970b12969a0096a90696bc1194061a9592559405f58c1ca19327f49231e68c1c7c91a706924e938c1cab8c1c8991caa9902fad8c2fac8f007a8f008f8e0b0f8dc5eb8c1ca88c1c858b8782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x9d3c02404a70404a7f9c19969b996d2b4dc43dcd932a4f2f3dcdc327cdc79a03ca99cb139883ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0xb24aa93dafacb12fadb0ce933d9c893d9cabaf1912ae9486adb9a427cd92ac75d45464e148dd67ab54e9aae981a9ce4f27cdc1a8e91b51e4eca7a76ca32744a583d2a6048da583d4a41486a32d42a30f1f4e03cea284d4a103ad9ef245a05d629f849c9ef243)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x9d3c1ab3cd944050403e9a792b4dc52a4ee127cdc53c83cb4063eb4e03d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0xc15adb3db2463db252c0f2093d9d9f3d9da5bf64f15a6405af1971bae3ebbf64ec5a691baf276cbe4b135797a5bddd61bc62903d8d59bbe4e6bad040bbe4e1baca7f27cd8fa7f63b5464e6aad541aad3eb2a4e9c27cdbfa8e40551e4f1a79971a33bf1b90570a79912b8a7444e03d2a2848db705514c833eb6049c45114b27cd7e430d0b4adf9449e290430d5948dd63b577b6431d9fb47209431da54253eb4539a4431c892a4e93431cab426981)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0128
