module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1296

private def images : List Nat := [
  0x29f2202881199102880a4a22435e78b2962014e309127aa962024c309107caf5409503008c3100295d486be919bab7010d162848040c2add6893da5130c0bd26453e29bbeb22014c30910130c0bd224549e9ac5332018e3095630804a5d0a9c5ed01848bb6127957511006b558e5a67130804a5d0a8be4d11804b4dcc8a6ab4c6762018e3095483af5010d362848bbab3010d16284862880bd26243e279a880bd222435e702880aca22435e78aa9701053638c87da342014811993138c09daa46452bbd1f220148119918bef42014c309127caf42014c3091013080ade6672d31959f4201481199102046bb650595f411006b4d8e5a6344da332018e3095430804a5d0a8bdb24c6752018e3095611804bd5cc9a57011804acdcc8a577008d09350b2be968cd352018e309561008c75cd54ae12a2ad101053638c84ce362018a119d5045332018e309548d9f42014811993100ce65093bc548051f220148119917d2f12014c30912b4aaf2014c309107d2f2201481199132040bd244545edaba16010d36284832040b4a0453ead4ba7520190309568a880bd1e2449a7a32362014e3091211006b554e626716008e50a90322578808c50a8e32257abad3010d16284862880bd222449e77d10d95c455c0c09808e509903229660804950ca45a0e31002b518853e3311006b4d4e62634b2291509923008ea32d12014e30912a490d85c455b8c0138c085644626eb138c0b4e04626ab138c0bc6a46266b2028c8dd2a93ce334002712a8532d37540430a0c5225734840429e465a91010c2742a8936eb00984b46aa79e69202ce9d5268356300a46bbea8895abb30041194e849145300411ace84914934d400a164288e012ac9a6cb19e2f81840921a4552ef10206bd5ae9a565408c0941a4756ebab80430a0c5225705cd01208f9514c0588c128cfa49101200651290732d30194223208b4dd5bae50a19a40090f0104a32216a3e4d140064124e62a970380430a0c52255855d6010d362848246cc5500f9204624d8e55811a204685cd2009d44288c1480651110732d40404652092a598eb2e0e91a840090d01046522d2a35f12018eaa67758cf1201969a63558cefb0184aa66e58cf1056d353c512b5069b080ab92685d63011968a66f38d755de50a19a40090f9c516509943008e011d69a6b138d6d05ea974c833c58a010c284ae8a3dabbd60e919640090d5599301055740c8120066115283af5231c98580bac8c2201969a5d138d75201967261338d75a454c40ae401a4fb454c40a8401a4f01046b21526d1f10088a730d54de12b4d11509943008e0388c128d6a4910bae0e91a840090d,
  0x5522220192419d675a662019040954011961195574112011931195674114742f5010d3628480119450a4e32217a2880b4a22435e762ad301055740c89228d85c455b8c0a2acf448456c0c0011d650990322541008a950d64360e62634202ca119d362676201ca11a15b3e2a40a8401a4dbc902a29e02322753ef22028811991a2880bc9e2441a753e362028c30912646762014e309141225701214530ce626362026a119d5ab0809d92253e27559f42022811993545f62026811995200485459679e75551f2202c811991545f4202c811993a2880bca22435e764533202ce3095474d35201903095650804a464c49df700912228d7a458e40804a3e4a89db73100262a68a3ed1a008c11956741125c2ee91a840090d11006532ceaa6710388c9a6b138d771100663a70baea9730809d922552275008c11a96741128a297509923008e9808c119567411445a4d854455b8c09a2d1509943008eabacc81a440090b32040a5a44545ed310025518893ed17aa3620268119958aa7620188119d5320409520453eed7aa34202c811993130c0b526453e29a2a3620188119d38915365809ab8c28d9ea40a8401a4db51ea40a4401a0d929f4202c81199144a8d85c455b8c0018489360f2aeb644aed854455b8c05228f95c456c0c0a224d85c455b8c0b2a8f448456c0c0ba9f22028811991bd1ea40a4401a0db2a8f2024c30910a1151658099b8c2138c0b46a46266b4b233202ce309544b234202ca119d37da2a40a8401a4d051ea40a4401a0d7aad12028c309128b2d32014e30914110066554eba6714b2362028e309524ba7620190309543080445a4a8be8d118047560c9a6eb1180474eec8a6ab7aad420228119938aad420188119d3308044520ab3e4d7aa92202c8119917d2ca40a4401a0d62880b5222449e7100d0239554cd96018489360f2aef5008d04368b2be567d102b2a20232678b133202ce309549b93520190309567119355811a20464b080b526253e279b880add26835634b2362026a119d5b38809d526835634b276201ca11a15011d3626cb19e3462880b526243e279a880b5222435e78a9f4202c8119938a9f620268119959aa3620188119d5100ce23113b455462a3620268119d5b29f420228119931008c33915bae12029f4202281199302a3420188119d3a29f2202c811991008d044895bbd4c0091033895b4d8a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51840 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0x18ed0817729316657515728d0e5dc914721b136fbf12c5551161dc10624a0fd2e40e5e4f0d5e4f0c433d0c433f09f0c90bf1e90a784309f0c108e6ee07f2dc005a8e005a90005a8f06ecb905ecc6006cd704b4d50261af0261c40261b30261d20261a70261ae0261bb0261c103b8fe0261c80261cd0261bf014fa6004383)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51841 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51842 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (43, 0x29dd7529de562fec030e5d6c2fec0405ecc31b5d3e2ed844196cd92de25a1ac47e1b5e1d196cd81addc5196cda29d7482c69b82b3d852abe2529dce2286c760e5d45286c7e23742227d4f8264fbc25546223742424e20e237423225e972110392005181f53e01d5b811e4b6f1d5bb01cdcb41ac49b1b5e1b196cd31adddf196cd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51843 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51844 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xd44d6356cea37e36636bd1a35661c34736833321932b72d3164b330738a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51845 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51846 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51847 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (43, 0x41d4d541e9eb41d4ef403a314d1b1a46d23345c68e41d4d34c54e241d4ed403a324b13284acf2e43b0ae4acf71439d5f473669499d96488ae846d22647301e46d23b46d22d45c6a1444732439d5742367641e9ea41d4eb403a373facbd3e26523d61443d61263c8af93c8af83c8aea3c8ad93b269239a3223ab4ee39a328389f0f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51848 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51849 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51850 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51851 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 5, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5ccf4e6ecd3144473043987759beac59be5358ce2a6d473958ce296c46fd58ce256ab54f6ab54e6aab1b6c47296c503e6c503d6c503c6bc2266aab215483ab6981a15317ff5318235317fe531a685318d063873c6387434d214b4d21ab68e4a468e4a368e42868e4274e159e671d30671d3266aa5a66aa2e6515a5648acd648ac863862f622a9b622a9c61180860bd005f27284e15925cc7295ec64c5cd0a95cd03e5d2b215cd0a75cd03c5bb79a5aa7e54e15954e159358cb9058cb8f58cb9158cb9259be5058cdad58cdaf58cdb258cdb058cd9f58cdaa58cdac57ba9d55650056e4595563cf5564595563cd55645854839f54839d531821531a67531a65520e5d510114508ada508adc508adb508ade508add4f862e4b1e794b1e9b4e1598),
      (66, 0x4d186c68e40068e37968e378671d2b74cb8c74ca7474ca736515a1648aca7aa46a4b11bd794fcc794fcd7945f77946b938c590671d26780ee87787a776873a7585ad74ca7274ca716118095ccf2d648ac96eccba43a1c26ece905ccf7043987b648ac7648acb648acc7137277342265cd0a85cd03d723d934e159459be5258cdae58cdb158cda058cdab57ba9b56e3cf5563ce56e3cd54839e531822531a66508adf71313271314870215f4450066ed00743a2f443a15c43a15f6fa8a743a1e34e11e44e159c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51852 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 5, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51853 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51854 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 4 12 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51855 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51856 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 7, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x98bb7d8dc2848dc2508dc27b8dc2518dc27c9742858dc2668dc26796c7df96c7ff95d75a95d75296c7fe95d76296c7de96c7fd96c7fc95d73e95d73b95d73796c7dd96c7fb95d73a8cac0a8cabb78cabb88cac0996c7e795d75696c7e895d7558cb5e78cb5e89455c793ea4e9162c9926dc4926fb091631b9162b58f711d9067c38f711b8e62ba8dc2728cabdb8dc2738cabdc8b17208b1731893e37893e2b8a1836893cd08b19c28940608a1a7f893fe7893fe486173c8810a6873e3c86174185a98f84011e8303198213b4818e6e8015a87f00e97e81d17c8ac07c8b177c8af17c8ad37c88037c88e77c88957b0e5c7c8ad17c88937d8ef77b0e8d7c8abe7c8b157c8aef7c8acf7c88017c88e57c88917b0ef67b0ef77b0e6e7c888f7b0f1e),
      (96, 0x9d16249ca9a1a017c49f3b8f9d16259caa06a017c29f3b8e9d16209d16219ca99d9b9cc87c864a7d8e149d16189ca996acc5834ad328acc64f4ad4469d150b9ca9d796c8c096c8c896c8d095d91295d91695d90f96c8ce99579796c7a295d6ed96c78f96c7a195d6e295d6dc96c79695d6dfab62c48f709eab6305ab62a68f71358f70628b19c1aac05c8213b3818e5c8015927f00e8a9824fa88b3ca88b7da88b5aa790b8a790b0a790a6a88b58a790c9a01807a017bfa632d89d161d9ca9a0a5c578a4d315a5c649a5c633a4d427a3332d9ba4179ba4189ba4009ba401a017ada2b3d8a1a0f99d150c9caa05a01803a01805a017bba017bd9f3b8c9f3b8d9e18029d161a9d161b9ca99c9b9cbc96c90e96c91996c9279a590f96c926995727)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51857 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 7, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51858 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 7, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xb9a845a01802a017bac2a5fdc11ddbc11dddc03ee1c03ee29d15e89d16619d1619bf14d8bf14dabe1bdfbe1be0bab7acbab7af780eaa780ee7bd880ebd880fb81741bc3e3c9d16229d16239ca98cbb9b6abb9b56bab7b8bab7b9b113a0b9a83ab81740622a9d9d16179ca98eb319fd4ad327b3192d4ad4459d150a9ca9a796c8c595d91396c8c695d918b71d5496c8c796c8cf95d91195d91595d90eb319f9b65670b4402395d6ecb51ac896c7a095d6e195d6db96c79495d6deb440158f709db319fbb319fab26503b265028b19c0aac049b1139db0a8018213b2818e608015d17f00e7a9824aa88b7aa790b9a88b7ba790cda88b3ba88b7ca88b59a790b7a790afa790a5a88b57a790c8af86423c8e1e9d15e99d16629d161cae957ead9f08),
      (10, 0x9d161e9d161fc31cc6be1be2be1be3bab7adbab7b1b113a1b9a847b1139e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51859 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 7, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51860 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51861 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (29, 0xc7aa42c7cbe5d0a8c2cfa711cfcab0cae8f3cae3dbc9a602c56251ce4385ce4384499c36cd2c2dcce78fcb6949cae3d8c9a888c85c7a9ba3919ba396c7aa41c7cbe4c5624fc61ab7c56250c4264ec4264f39a31439a31a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51862 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51863 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 9, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0xd5c98ed5c98cd4d9f1e66302e57132d29517d71bdee4b80ed6bac4d6bac5d6bacad6bacbd71be4e325ace191e2e191e3e2139fe19539e08b56df90c7de98add5ca72d5ca42d5ca71d5ca41d4da6bde98aed6a14ed6a14fd6a135d6a136dd6317dce929d6a144d6a145db1826db1809db17c0da1ddfd9b9f1d815ead81663d29526d71be1d6a2e4d5c98db5190bd4d9f0b5190cd36302d29519b518ffd11bde)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51864 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 9 383 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xefaa34efcbdaf0a74cf0cab9d6a282d6a283ea1b71efcbd9e8d2a7e8e75fe8d2b5e73939e8d2abee5f6fe8d2baedc538eca3d7d6a32ceca3d8d6a32debf25ad4cdb6d4cdbeea19e4e9644ee8d2b4e7393a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51865 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 5, 2, 0, 2, 0, 5, 2, 0, 1] 10 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51866 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 5, 2, 0, 1] 9 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51867 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51868 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51869 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 2, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51870 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51871 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 2, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51872 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51873 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51874 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 2, 0, 5, 2, 0, 1] 9 511 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51875 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 2, 0, 5, 2, 0, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51876 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51877 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51878 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51879 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xf263ebf263bbf2646ef26448f1c6bdf1c6be)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1296
