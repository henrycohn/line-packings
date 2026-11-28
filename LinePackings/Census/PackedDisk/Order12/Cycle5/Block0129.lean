module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0129

private def images : List Nat := [
  0xa1140b323348cef100c4822577b57530082742b76ad3310086522556be3701140a323348cef0008271a156ad330114063a7548cf101810121ab2be74100c4742b76ad331008654af56bd3161140b3a7548cf110086442b35b5f70004433a714adb502894122076de6e0308e342a35de4860086b3a7558d3160086742b758d337100c855271aef26101674d271aeb002ac411a09ab5f270086b42ad58d3315248011878dd6e100ca44af1795b58008674aed58d350100c74d271aeb000086742ad58d330308e11a495de34308107556d2a6760184e2326b4c6f402052229ed3c6b61100a449f13b6b610088542b369df70008663a7558d3170086642b758d3322ac063a7548cf10094623acd9a6340104665a6b4c5f401048551ed3c6769de27aa58e2004a50914011c79ddb09d523bc58a200ce5008c122477deb00008a122076d66e7008c342a35de48a2880b323348cef03563aa60e200d24b563bd60e200d2010c2652ef8a5732028a119c99ddb020154119c99ddb063880b42ab48cf302563acdcc200d003080a3a6b48cf10014411a09ab5f203804855271adb265880a3a6b48cf101142742cdaa4f3201cc122878dd7273080b42ab48cf3010c2732d19a5752014c11a09addf22014263ad59a4f10008063a6b48cf101046552334bdb70104862a2f3ceb653080b3a7548cf1100c822a8d7c6764d563bcdcc200d0100ce2224b6de344dd63acdcc200d01008a3220f6d67601802849af2ad350008c11a095d5f20094801a056d66e0114263ad59a4f11008a342ef6d5331008833aad5ce36000462326b4c5f455080b323348cefbb563aa60e200d2040c2711979a575500482322f3ceb600048229ed3c67450804452333bdb762880b3a7548cf102880a323348cef010c2732978a573acd23bc58a200ce201cc3091195d7501046532754c5f7001639a5cc200d00104a33a714d5b7000805323348cef0188284aef6ad3540a54011878dd6e2300ab522f38d332018a122477deb00088685aa95b5f220154122076de6e2018e342a35de4812ac801a056d66e0114c11a09addf200906232cb9c5f495df44080c34165011861224bbbe346100eb4d2b19e34231c0b2a9289c6950916011c79d5b023a0062ad499c69259c062a9289c69bca8d82c674b8800184483ab34adb701a0412ac99bdb40008a122477b6b00100e64d2b19e348008e34ae35b6880184475a714adb5710106552b19e7600944342c9ab5f20008e342a35b648100c8552e57c66c1008884ae76aeae1008885aa76ae6e0118e11a495de34ab2d3724655c0c0041c430913a35770094c012074d5f203142242cfaa4f3,
  0x18828224f6aeb60104e65a6b49e34201823220faae765098801a457deb00104c75a674aeb0201861224bbbe341214091a15695f7008c4532898bef201882722156ae77101062328b8bef22018e11a495de34300901228b6be76100ca2328f8a676008c442a517b6b6009043328f8ae760100a6522f38d33000c222a4d7a634000823220f6ae74040c07119348d7530044732c99aeb00184c22a497deb00100a122076d66e0288c11a09addf21180854ae57c68c0184c22a898bef21181044ae56be8a50082a224d79e36008c462a8f8a67651016122477b6b0000825224d79e34100c884aef6957501046532898bef200004122076ae6e018827220daae76301c222a8d8a6760088643acb9b6b00104c552e989df20104a732c79a6b00104a652e78a66e01142619d59a6373008e1224bbb6343004e232cb9a634011825225579e37008c442a0fab6761008833acd9ae3400082321cd9ae340114271a0daa6761298041a557963701844732c99aeb0019c412a898b6f220142619d59a637201825225579e37008c462a557a6370104a3328f8a67600000119c9595b0010466522b4bef212004549f13b6b601142442b369df7300446522f4ae76100c4442af6ae7650082442b369df701882442af6ae76010c254aed7a6340088675a695b6b00114233acd9a634008c454ae97b6b000904652e78ae6e0008233a6d5a634000035b6083008e00000229ed38d3100000122076956e3004e85aa9595b200082442ab69df2008c454aed7a6342014233acd9a634200cc12a497deb03008e1224b6de3422a80b323348cef2004a3322f4ceb6200cc12a898bef201186742b758d3361016552233be480118254af579d312004c33a714aeb611810449ab2bef430808849af2aeb61180e855692b6f20184e65a654c68a1100e532693c6f4100c442a938bdb76100e55a633c688bada3aa60e200d21008644aeb6be340118a122477deb062856012074d5f200906511959c5f73008284aef6ad35100865228d7c6760284c012074d5f202da3aa60e200d2000c412a898bdb2100c484aef6ad3510086552ed7c5330100e532633c6880100c552233be483004483ab34adb73004475a714adb5008c822a8d7c676]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5160 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5161 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5162 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x4914b03f7b6025d63018551007245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5163 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x164d861b5b85164d7e1b5f941a8d0b164d8f19763b164d94164d9218f5d417ca70164dbf164dc5164dc1164dc715cd8614db850a5d610cdd6313dd6512cd2d1177a30cdd650a5d6310dadb0f55410e033e0d03cb0cdd620bcaa90a5d6709d4e90883ca07bc1a07bc02061a7905196d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5164 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5165 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0x20ce9c1f32461f325220cee1224e4f1f2fac21afad20cf2f1f4d931f4dc31e99961d17a51ccdc51ccdc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5166 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5167 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0x263c11262906261a004012683e0d52310b113fb7533e0d503c5f202b0d3c3dc6b43c59cf3b89bd3a5f902b0d463946ab3804592a008e37814336052d32013d355050344be72b0d3e3309263202442b0d5c310b772b10e33061042fd98f2ec02e2b0d5e2ec0252d813b2c40282b0d5d2a009029c94928115e274db7264b4c25003024cb4e230001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5168 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x44d99543b1f6439d9a50c94c4f97a44d11484e8aeb438d544d11473c5f284511433c59e94511464c045c4b00ae3550574511443203b44984514a833b4984523c5f27461149451149480c453c59e51f0d011f0d5745114b1f1da3475f9f4639a245114a1f1ca144d12928117d274dbf43ce9c25003142505c410002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5169 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5170 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (55, 0x2190443109d41d0b781f10d61f324c5b27f45b199e1d17735a9a79310b125a999d3a5f932b0cee3a5b845308dd1a8cee1b5f9359f2143a5fe52b0ced3a5d3f58d9e52b0d013c5af23c59cd571044563d2a3a5f9454cd7e2b0d0b3a5b8554cd8655011b475f9c3a5fe654cd782b0d0809d4d12a007a2b0d54530aeb0491482b0d532b0d57310b782b10d63061052fd9905162902b0d59025d6152046e5162932b0d582a008f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5171 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5172 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5173 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x65b9a16327a1640df8633c07640df9633c036299156119756119985e46065e472860f5bb5f03635e46055d4f455c538d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5174 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x659146634aeb693bec693be76dca626eda826dca6e6dca606eda866dca6d6b46016cbe986b46006a917d6aba846853eb6855416976ee6604046853ea5d4f465c538f6783ac660370)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5175 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5176 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x72178971cd946f47277045e36f50406f472b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5177 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7f16f672182c963d4c963c1a81a70681bbe9958de8940de47f182c936fa5751d9a7531f69259958096c4751d99809458916ccf751d6e6eecd17531301a9d6e6eeccf191af785e954751d6c192d6b8fd1299073868e1d9c8fccc67531e68e1c7c751da375324c8df386751d9c8c3d4c8b7209751da5751d9f8adadb7532527532467b011b89846e79033e880551870404860d5185d3e1751da4751d9e190f577902e179033b8404518303a68303ac7902cf8303a9829d6a82b0ec7f16f2753d3f82bd3e6316e16316e380a0d8808e1c81968780a091808de57f182b629afa751dbb7e27ec7d6917751dad7ca7a97d6403751dbd751db07ccaf27532c37532ad7b011c7a049a79033678840773832d770ac576c5f2751dbc751daf748912738235),
      (2, 0x753d2a97d990)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5178 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5179 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x9e17739e17a59e1789a045e39e17a49e17889a49c95d3e989fc60133127733149c9e17729e17a39d92659d92759c69049b63eb99c6bd9a49ee9a4a6e99c6ae98a7ef98999b989999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5180 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5181 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5182 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5183 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xa4bc00a3805ea285cfa10ac3a11685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5184 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xa57889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5185 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xa7f88ba6f889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5186 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0xae45c220ce13adc5c2ac924f1ccdc2ab1689164dc2aa124da998dea10ad6a116a7a8005e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5187 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0xb28ad6b288aeb28ac3b1924d958de6a800d9b005cfaf9689af96a7ab08aea380d9633c00af9685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5188 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xb4124fb318de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5189 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5190 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5191 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5192 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5193 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xb785bdb69685b68ac3b5f889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5194 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xca45f2439daf439dbcc7198dc9c5f5c891ffc71999c6c028438d5dc5998cc59998c4198cc3c605c245f5c1998dc011ffbf1200be0552bd40281f0d5dbcf2431f1dafbbc5f21f1dbcba4605b91998b89999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5195 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xd89268d7061bd60090d1cbe7d58d3ea4bc01d1cb30d4d38ed30a8fd28df9a4bc03d1cb4ed0891269538dcf4f45ce8235ce83adcd0de5cc1687438d50cc0ac5cb0001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5196 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5197 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0xe345eb439c85439ca8e21209e1b9a3c41963e0e980dfe915c19989de134bdd9307dc83c7db8361da036bd98406b9196cb89997)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5198 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xeb53e1439d9e439da4ea64efc9c5f6e21239e946bde86293438d58e7e4eee6c72bc4196fe0d3eadfe402c1998fde18e1dd9238db8559e5c02e1f0d5ebcf2451f1db0e464031f1dbdba4606b91975b8999b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5199 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0129
