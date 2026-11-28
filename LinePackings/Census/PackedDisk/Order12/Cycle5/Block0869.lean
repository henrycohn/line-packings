module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0869

private def images : List Nat := [
  0x902c233915595b01028a2325149df780946011cc9a6b799df68d1481008ca022a232c919df202a64655c71a6f0419c20114c9c6d489d979aa840090fa9df38d9481008c13a6033091bd14833aa0230538d948702cc22a7138d3512280228d68cd8e02ae2450cf2b650919820110a8bed400ae45498f3a634019820110a8be920028c22a2f38d33009860120e4ae7500246121d069575339820110a8de9248e359d98a200ce58d2dbd60e200d2201ca65a7548cf1142e0338954cd8a03ae23410b2b65468d375d60e200d21ae09bbaa601193b01ca2327548cf158e774d5cc200d012ac0230d34d5d034a80120967c54c5020c23ab748cf332280128968cd8eab8cc2026255a2903aa464d4919e36740cc202a255a6948e6bad9cc200d012146011cc8ceb701286122127b577341c20114c4ced433a04009486de9348e6bbd5cc200d0122040198e5d6762019455a3348cef34244009486bed501a0c23ab758d3312150302e474ead1410e302a465a6b038cc202625522900e6b4d5cc200d0009567126c89d35201d65327548cf1008d66126eaad31010d450ae8935f1b4d247540b6c0c20115030ae893db5011c811a50aadb72014e30ac8836b32015030ae893db58009230ae8a3daba809030ae893dab8090e302e464eabb890e302a46466b0090e302a46466bacd2475c0b6c0c2012a685c4d7c90a012e6855cb1a66c012e2448cd5d60e012e24494f3c68c0012464c117a84648e155bac601193012e23410b6be54012a2341176be4a48e175baa601193122c0230d3aadd058e576c2a6011c92022c54ec71a6ae201eaa46c71a66c12ae0340959a5ccb54cc2026253e29009e6436455d6d0702461220d2aeb67592464c11a284650ae0340954cdcc502e23410d2be5400aa0338934c58a012e2440d55cdcc00aea450913cd8e002a23390b2b61210266655c92aef030264655c91aef000e095baa601193302e25510f2b6500122aa5c4f6c906102a675e0b2b64810264659513be88054cc2026253e290392464c11a2846102e45510f3b65000a80230d34add058dc9ac2e401a4d58dd54c2e401a4d2026a646c919df4009e6a36455a6f0502a474d8919e368392465413b284612a60238d5bb608bb8cc202a25466948d959bae401a0b012aa658538bd060126aa5c517b506122e0338959c58a7552464c11b2846202ac74ec919e2a019e2459519d584adccc2026253e290326aa5c512bd06702845599138d33019b2a5e0b1a5c4012e2448d56ae0e81a80128969a58e00aaa95c913a58e012c2339155b61200aa0340935a5cc002646454919df4139060118a95e910508c30a2875a6b,
  0x141060118a7de9315146011cc8a6775504c2022675a6914a040198e5a6b60308e30a6885eab1490e302e4646ab040cc202a253e695584e20266836a9aa664658117a8460094e23274bc4e90309030aa893eeb139060118aa5e331550e3026465a2ba02445598f38d3161ac20110a8be92331c40094895e9189df3bd1481008c010d450ae86be33add2464c117a84671ac20114c4c692010cc50ac87c67548d73addd03008c754cc2026255a2950a86011cc8a677509860120e9a6b7bb924654138a8460188812accace2f12904019d06deb31290c202c6756713020a12292695f701057a3a66835693021450ae8695f31011671ab06957350992302e4826af0189240aeaa45ed201c812a8c99e372018812a5489df7121c40194c9c6d4011c811a505b6b733a0012092bd14c339820110aa5e5091a80120967c54c99d91b2a840090f58db54de123008e00a14349b74acaf2014e65a7138d352028c55a2f38d3358da9ade123008e819c20114c4ced400a08349b6aacaf758cc202625522981a44009486bed51010e342f2695751020c33ab75953301057a322a93ce99d9247540b6c0c22019033ab348d77332820110a7de50b4d24650117a84612a46011cc4c6d5342e0120927d14c042a6121cd2ae7604a06121cd2aeb615aa0338934c58a05aa23390b2b61260904019d0baeb378952302e4826ad05a2454d871a6ae15a60238d55b608b8950302a47266d152e0230d34add0052e2448cd2ae0e332c20110a8be9234ae0128948a58e90950302e4726ad74d2465811a2846719040098ab467561a0400948a3ed3bd52464c117a84603a6a232c919e3433ac20114c4c692132860120e4ae77600d450ae879633122460118a7c6d501146122127b6f5129860120e9a6b712a86011cc8a67702a8612212795b730094942ee48d6d341c810244552ed00946011cc8a675122040198e5ced40118811a0e9aeb7142c40198e5a6740090c22ad479e3301a04009486be930552464c117a84600914612ea79e339d524658117a8460119240ae682eaf008d4512ec9a62facd24658117a8460114e30ac8836b304d24650117a84600950302a47266d34240120947d94c122e0340955cdccb552464c117a846129860120e4ceb7a01c811a50595b75020811a92695f750a040198eaa676101d2512ec49e3501246121d06aeb6101c85128c99e3700a0a2229269df700a040198e5a674a9d919aac40090f502ce2327138d35838cc202a255a69702c234115595b21a5d3ab2c60115171a4012094bc54c409860120e9aeb7819820110ab3e92102c833a13595b500aa6441cd2ae76702861221269577,
  0x1aef34d5d03008c011d2342f548d6d848cc202e253ea915aa0238c95b612152c0230d34add0359820110a8be9234a80128968a58e151860120e4ae77]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0xc39e0061d0c000c5e0005a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (95, 0x3cc938716e4e37afc11b47b00dab5c809132234a89b1adc198c67208695d5628143919ef888cf7c2065226c318cf71829640bfa4f460cedc2fe93c1829598bfa2c858c6f61571c70375a58b1a14c5cc16a2d47ad0375a60534f9827e79e2b59b007a8540b18de819c2862b5acb155eaf02187c452073c2808e013ed5789a040841980a156edc12c5df093a5f03a091e2383101134628853fac4154fc1f4bf80f952c87a138c3a091c1c09af0dc14406583f82ae38c0d10c30d312081bb80034c45e1960fb0ab9db0602ed42ec4701571c50b1f5301bb8042addb614d3ed09f9e804912a417d2e6116273082f59834f64c1ea07a0e637c067147034c73819c45c06f13105f4b3829c60c13908208628704309e81c3a680e59c406f13002e90f0125764060972020124)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x7b9d2a3c4a7a10b1d80ed34bc759422390039)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0x8a15c64431eb22274a90c44c08322a24210d92108731023d78811eba408f4920c8a91023d287f01643eefd2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (62, 0xc4a3b26b2e4c2f74d91a83200c4a3b65de3c53128e71a57c20a619ee695f1134089b19d3680c4753666afbc3357dd195baa8c4744e64ba27319d159779084c4740e5de420311d09986bc4cc35d6260b9ec2f75f997bb8ecbec1525eee092ef1e3177a390b867845c33c52df76d95db804b46e4e59b24e2c17e095dad30ad4cbc56a6622b505e950baacaa706654289b298e4114ac0b4a2d2f83eefd5286a7513e3c989d091e4d031026729092d99dc94c83049e3b01f77e9923bb308e7b6646cd2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (77, 0xe63c53cb4d9216b930c9a39c64d1db4346401d59490bbd2c08329fa0731e68398f0cbbd2be85ae4f30e68aa13a2410653ee82c614073470a051851005f78802fba4017dfa00bef5005f807f9f173f23089f6a624bbd1d47c435a3ba28b9c4e7a8f886ae7745113ba1f81ec7e0c1cc78c74b3c23cb5f99e5b8ece273d80e68e43a59e29eb82a4f2dc1278c2243ba27e9c4e0b4f1844c78c2253ba2821d82b7ceaca4c74b3b72ef4a4977a530e270627133420731e71d2f9481cc78874b3be2ef4a4177a52ce27400738a0b30e73c186c488e4b8fc5de8ba389c17839a3a8ce531270c6113781571ba0490db09726c0102)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x27c79593e3c909f1e4a4f8f274561f8226fa9911e38a87c7ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (28, 0x4826d7a5a69981cc79e904d7248269d25aa7dd2ad120904d154a345924f4accce9b6266afc0481789a40bac5255eb692af5a4957ae182e0bd23b8fc0e68ba48273c240c4891ea43c5771304704c8a356abd19135e8b0288)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x3ee6d0192ea6cfb9b5c7dcdab3ee6d8aca9ad81cc8420e6420595356992e81cc97426b2a9fb5f34b3177907d6553c80e641f07320f2caa7fd705eb6b82f5a5a31bf2f783f57974e8bcbaad5df4a92eb4af168c6fabad2bb5cd6542e0c695063044b71bc5305c18adcb998c16684b6e8085aef7aad7635568d1080e69490734a6182e8001cd2900e694b2e0f1617078f16534bab3e5262ef1e22caa7ccb8676e5c33be2e1f291778f3934d134b16967582422ac121054fc27aaf63012bb898abb9d295be306a7e28756447e2ac3d81565ae4a9caf7556d65aa69ec5507abca7e1f1531ddba9037289f1c32a5839e2b5333a90820d47287252b031511368a69a265439680a1cbf850d52ca8208993e09c64e848e4f4cb4275a4dd3935b69b19844d344c2645ac53009b29783f6),
      (35, 0x2ca69b4c39b5e61cd722ef1e7a0c69998c271896a9fa5a344b839a580d65c9e0e695f594d2aacf9490bbc7865de3cd62b43b251a4f528d278c4c53f49e96424f9db8ce9b68674dae33a6d599abef8cd5f7e66afbd61cb3325a6089843d90c11f176024c399d45257f28e6669c99)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (90, 0x1e23776d6b82d45627722b13f5158a08f0929877a1123bd0895de844cd715944eb45abbb7acca1a632ed697372b1173b18c01d7c4e650d3827339e83958a38ad4cd4eac4a96958e7298eef9c8a7dae9e37c2ce81eb4af64dd19416e8c9cd73ecd81434efdcce79ee56143531ddb3914f999bc6f459d0a8665506a75a2d1baa87ae34fd04eb4599273faca1a85ce2e8c565953f38592c5c1a7a8df3bf26f7079275a2c5baa78adc59a26da4e936d2845b41416d9ace26cc74d28e2381b12b28d720b5470aecb5ae7a9158a2e8ac5116ae1ad3570d5da9c45ed4e24169f11c33db80111e38c88f3b6694861b462ed5a1c1fcd0e0fb67b5a5a23c71d9dc16acde37b66f429b32c0a511ddb8cb4c056505df3278da191dd96c7ca7a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (3, 0x3d22b7de71b26f29f83)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x1f0bf20f8555a7bb76d3dbc82dea1ab0f50c59)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (37, 0x6b2e512df493a4f9e55823deebf94698276752f2e9ce07598860b9f381172c407a090b83c6c5be92658241f16fa4a201ceaa59cf4e7ea3981673dc0b3686aff8acb2df4973faa605faa086fd472c2df20d13e3659f860da5be92a7d857c3ec1e4dea1ab2f85f947a862d3ea3d71f0aabaf984e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x305cf8c1f69acb7d2525be92f2df495c1b69fcb7d25b05f3ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x1f615d4fb0783)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0869
