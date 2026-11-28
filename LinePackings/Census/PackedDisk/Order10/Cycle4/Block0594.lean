module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0594

private def images : List Nat := [
  0x12200231477cd2b1cdb02bcc0341c0129056cc024119332e2f019c0129056c40f3c5aa2a0408bcf36a8a81014404a0f434e3610125450f38e6c8a480508ce024715b8ad3000402a0f434e30100c5450f38d440325143ce3008c45490d7c5f26c502598043080e84d0d59446041d3625658b26a201c6121f28a8806184884daf40966012127a88061848041af40966010107a880618481180874d91594c2031d344165110085499179c48040ce64d6512808341d369406209519a5ed2018e9a6271ac022199193d2b0104c33a135a4041291074da71008a646693bcc01410d93cab008c46466b4bc402214f944ed8180e2315348c0611152835e9010464424f6ae2f1cd2c2acc020182341c95cc003004a415af0104a44a0d79c00008ce6256550980241c74cc06209536262f1290033e256ce2f3cd2c1ac80010c244a0b6bcc08090d92caf0088674d914ac8a049913392320182546693be0e3004a415b3010ce84d0d58c04331d3441630114243e276cdab1cd303b8804ac738b8ec200025008e61d3101182341c95cdd362480508d0008c464dcb4c4024114f934f10458920142338023288c74d3151012644ce48c485008e61e33201cc9a60b19d8e011521222712980241c74ce69730808184a8a66c201c6128ce8004a415b302882341c99b6498b0807184a2280c74cd048c805325143ce38be69201423327162480508ce2380c5484889e2f92480508cc0100a644ce48c805091199ded9c58a201c61222f9a8806184893db14096601004508ce626338a4737b0ea20002311536262f00900231477c65162880718486466a201c61224f8a88061848024717b0ea200022199253e29001af40966010001a5ec3a8800000d3a86920000020cc01163935f14096601006111519a5ed0100243e276adb27c502598046c9f13a86920080309519a5ed3008244a0b6bc40219d383569200466464f4ae4f6c4ea1a480008c444a0b6bc0a2090f89db36008e3411258c0231152835e96100e9a6271ac402221372da7018446466b4bcc203a0b934a91100853e513b4805090f89db301142341c99b4002090f89dab20142341c99b400208d07256d000076a8a8100000350259804,
  0xb618024140000804625470118a1221279cc0209109adaf008c44426b6bcc013993545250114233a299b480508ce8a66d0008233a295b400034e91ac80000091acad300c0141d362565308104364f2ac061208a64e2f01006121517b4c01220e2326b018482299193c040184853e0d201481198e84c0003542418040104674e0d5a4003bdaa2a0400000453d0d38c041221372da700040231477a402419d22322b7c4f36a8a810004628483424f941ea20186120801199253e29308104494f694c202152645e51180e64d51494c203910549a51100a645d349c403208a64e2f50082341c99b400208ce6262b008c4441cb9b4c20221353da51180c9454f49440311519a5ed4ba6c20206129328b0807184a0308e9a6271ae2c92480508ce7c6692014233180238d01224b71a00129056ccc40325153d233100e64d5148c4a4008e61e33]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23760 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 3, 5, 4, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23761 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 5, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23762 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x584800308d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23763 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23764 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x18179830b4d0585e608c7700e5a68171dc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23765 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0xa1a3c0bd4622768f0484e908c9d2108ec005c46c3e06e870b4b0d3c6c1926ec2ef1b02cb4b0a97ea1226ec20296038bf5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23766 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0xac79a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23767 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x37c22c6b8478c87601801ba2ec46c583cd00308b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23768 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23769 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (26, 0x1816a8302e22a237c534caca2467138ee525109a4e3b989a08c9048b425109848094c8f89091f17e22a5ee4122588244b90d31721a62a4122648698a1048951f630e3d0858758568e30a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23770 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x15b1cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23771 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x1d52ab393b1071650cdf6641b6cfe313ad66ba58cd2b7219d44c32d2b05b6c3cc4eb7985b9e2e3ef4616e88b0c731618e52f31f05c7e30b6d9f1618de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23772 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 7 126 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (54, 0x128522a8e5d14325ae9da4c1411f61891664325889e973d3b499a6de043122c29b720528529a50a4f404b1e864b21331f5a5d4a84ba18694297d28530a50a60493c028e8ea922b76239a7646344e8c68a11459a9d81c3444bc676075cd2b6a9283e13f39ae695b88cea2521a0d942e6fa3ec4b4d2b5a9d81d141966e809610fc6211f90de3b03ca7d3104ec0f09eb36d2b621c785268ec0f695b10f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23773 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 4 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23774 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x324c3f63d4c6c468e13d2eab0ea334db540be2fb9331f53049ca5f17e6a7529922b752f49c95e93a28a2d097550da1737b5c4780832cc96c4dc2d0bf03d66d8754aa4e4ec32ce3e936d9fa616e6162d0bab9ac42e3f140c0bb8185a3ab4066559676a9c2d41817529d0c129a65408c4648a97b2970a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23775 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23776 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (64, 0x84395f13b38e234a641d6e687bc7308730618fb9c298dd8439850872c20eb73c15a1281b54d0368fde4c254052a7793092ff0e99e209a3f631b719764fb5b8c9a4a4be08a97be546f4cb71e4c28b8d02c788270f104a1e209dbbc2ff763f1aebc4f1d387e39430a72860ee7c475ca18438d48267937ccc0311944e7380ee1701dc6e03b91c077137817b6c9164d922c5ba5e7b648b36da624db4c59b244c3548776b11bed62381aa43b34b1a368e32ecf269198061b28a88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23777 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (63, 0x4d045e64c61cc98b3993169354d21caa2b39545e72a8a0f12589e24b34c98ba729f9ee53f51ca7e5cc5c7f7296d8e52db9ca5b5cb4bec6b11bcd62371ac46ecbc8789694cb2a30ea3edc54a29ef83adb51f3f16484e0c7db8867b4332709fe4e06fc909c38fb7191f3f1e44d633c97c84505bafdac81de5ae0171420f84f2ef2d79d8fc5bbcb5975e436e7c77e40294b80ede701dc0e03b7dc076eb6d3138f9f871dc3de3604c3282418c133d1702748f8be4500db)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23778 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 6 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x13e2a3672539cf82469e617b3bc2aa721134df09e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23779 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23780 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23781 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23782 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 3, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23783 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 1, 0, 1, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23784 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 1, 0, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23785 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1, 0, 0, 3, 5, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23786 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 3, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23787 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x5847d03090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23788 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23789 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x52549ba601bd4ac47292a415180c4a2621f432d2a865b5d0c308)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23790 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23791 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x1817a030b4e0585e808c7740e5a70171dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23792 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0xa1a3d0bd3fe2768f4484e988c9d3a7293605c4703e06f070b4c0d3c041926f02ef0102cb4c0a97e81226f020295838bf4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23793 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x30b4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23794 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x155c23ea784954549b1801bc2ec4700e5a550308f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23795 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0xc0c1c18185030b6ead83da08c77eb2530d5f1cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23796 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0xa1a3fb1b9856168a0484e888c9cea7290557c43ebe062070b6c0d38fe19270c2ef00d6ca600a97e61226faba294838bec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23797 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x18184030b6b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23798 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x166c242cd847d4549a1801be2ec476b252fd9308b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23799 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0594
