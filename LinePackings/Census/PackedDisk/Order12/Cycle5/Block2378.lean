module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2378

private def images : List Nat := [
  0x448d050815b388cbc66c1a6a0339659404871817a288c85848718159288c12152011878de8e0124a122076d6ce1020644acb2b6af00a4822a8d3bef1321d01008b9d994141483008fbcd9501a0e009056d64a01910009457d64c341d61008b4cd94121523008f8d196019d01008b4cd940266e1aea0341a5858ce408159b08a12154011878cece14112011477de8c3418e100899d95433996100898d15258e696d6c401a0f1291201a056d6ce34112009457de8c658ce2004bac112638d02004bbc9142028c54ae919df0854ce40813b308a33a15009056de4a13ad3019854c68a12212019c55d6cc141d5019854ceca940ce40815b308ab4048718159288c12910200cdacdd6b8eaf4c6440198b98e295d6c4019cd89e697de840094d139103008dbc9540308a3090fbd61348e715d6c4019cd81a57009056be8a34002b38949a58b14806a28968a58f41a57009457c68c80ad2019c55a6ac01994100898bd5201912009457c68c88eef4ce840198b848ce40815b308a030ce2004bac11200eaf4c6440198b141d6200cb4cd9463ad3011433c68812212200cd5d5d612216200cd5cdd49c6ac1a6e03396512804920d6ab60f12912200cf6d6169a6ce1aea0341a585448718179288c9a6ae1aee0341a5010d0509156be5712994300914cdd6121543008f8cd968484871817a288c7580481852ab50b201d0532c919e744484a81817a308eb3291011433be489c6cc1a6a03396503291011433be4812004940d6aadcd3400492054bbd4d12806a30969a5d19a68c3c6e0129e512006a28969c58f0188c409538be97019d41008b4c592020d0508159b88cb466c1a6a03396585cce408159b08a0466c1a6a033965040ce408159b08a40a15011477de4c20152122076d6ce01152119898de8e12215019c55cecc01257119895c68e01194119c95ced050a57011874c68e201503090d9d9d4202163090d5cdd4409523008f8d19620194119c95ced012910200cd9d9d4121d6200cb8d19222994100c99d9d001994100897c950009d3019854c68a20194408d15cdd6000ce2004b6c112201523090f6d616bc0ce408159b08abbead3c642011498beed3ce820114903ead3c64201149009103008d7c954141123008d7d1568ce8a3bee0121a51400692094bbd4d0380481852ab50b9c68a3bee0121a5848ce40817ab08a04048718159288c20194408d19add6100ce511959a6378de4a3bea0121a50080682092abd4d01048a30d69add1bc64a3bea0121a5a46cc1a660339650104692916ab60f0088c9215789df5a464a3bee0121a50088a719978a6750464a3bea0121a50026d3be0201149,
  0x1152122076d6ce008d0231cb4ced40091022a4d3bef400910019c55ce8c009126114f3c69601194408d15cdd6008ce511934c697011523090f6d616009523008f4c5940266c3c6a0129e5602d4119c92ae7070ad3019854c68a809d5019854ceca2024a652e71a62e3020e1224b2b6f41020833acd2aeb301046629177c6932018e12a893c6f289eef4ce820118b48eab8cec60118f010ce509136d617301d61220b2b6b21011233a0d2aeb60088a719914ced50188c409517de552019412a493bef050a92011874c6ce58ead4cec6011d150994011c74ced071a15009056de4a40a12019c55d6cc7400491854bb50b40a15019c55cecc51257009076d60e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 5, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 5, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 7 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (85, 0x1721011721021907550faae10faae20faacd0faae30faace0faadf0faadd0faade0faae00faacb0faacc18286b0faadc0faaca1721001721031720ff16343715019b15019915019c15019a14805807a45b07a45003a46503a46907a45a07a44f03a46303a46407a44d110bc812b50b138c1212b50312b50207a44e07a4520fa64f03a4670fa64c03a46611079a07a4510181fb0181f60181f90181fa1001990181f50fa64e03a4620fa64b0e2aac0181f80181f40d818c05874c0a9f8f0a9f920a9f850a9f900c93f00a9f8e0a9f910b125a0a9f8d09004c0812fc079f86062080059312041aab039f9d0296da01818e01818b01818c01818d01818a000012)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (28, 0x2b87412b86c72a07461f06672a130c2985bd280d942785a026876e2046811f074125c67b2405a0228d942305bd22a06c21933e14804b20467b1f06c71ef5a91d00cb1c004b1b930c1b874619076e19133e1a800b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (92, 0x4a1ca34a1ca54b0b0e4b0b0b4a1c7e4a1c803eaadc392e78392e76392e7f392e7d492a74482742392e7a392e70392e77392e75392e7e392e7c43a4623ea64e47334947334647334847334a46d3fa45542d334b1e33504344683044688b43a4644268ab41d42c110bca3fcb2e3fd047138c13138a733fcbe53fc9b83fcfee138a723fcae640e9203faa4240e91c3fa79b3eaade3eaae03be8743d21023c5c9e3be84e3a14ba3928673a145b3a14523a145a39286411079b3928663800fc3800ff0d81f82d025310019a2d025537aa5c36684d3567d3332a2c34e918334bd311079d32500231048b0d81fa10019c3004c92f2e820e33460e33490e33452e286c2e286a0e2aad2d02b02c02af2c02532c02520d818d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x43a4673ea64f572a2c6a67d33eaae36a6783696920612a423d21015730ed68e92328271167945267945b67944d669c7e679441669c7d6513126420805985f75985f663945e63945f6205f76205f93eaae2600a73614be5600a75284ab05f2e755f2e715e9f915d460c5d463d575042574b1d3350425ae46f5750ae574cee43a46943a465575043574b1e3d21035750af574cef4f0bc94f0bc64f0bc84f0bca4f0bc7110bc95c066a574bd24f079c5b458d5ae3ec3fc72f5986f03fc6db5806ed43a4664f079a574bd34f079d574e50569a1953e4bd569c79569c77569c7a55e3ec54458d334bd211079c53e38b524bcb3250805101330d81fb10019b50849e4e2e704e2e7a4e2e6f4e28644f079b4e28634d80fc4d80fb439f9d0d818e4c004c),
      (8, 0x6c1c776c1c796b14506b145e6b14466b14576b20936b2090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x67949e669ca3570f65669ca26eaa746ea7f35e9f9065074c6d8b0e6d8b0c5f2e765f2e725e9f92)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (79, 0x67949d669ca57ba7427a13f06d8b0b5f2e7d5e9f856c1c7a6b14516b145f63a0903ea64c3be9183eaace3be87269691c61279b67945a67944c669c80799aab5985f96394576205f63eaacd600a72614ae65f2e7c78925a2046073350ae1ef5af110bc677638b76cbcb72c67d5986f17581330d81f674848b4d80ff0d818b4a1ca24b0b0c4a1c7d3eaaca392e74392e724927f3392e6f392e73392e713ea64b4733454733474553f83350af446778110bc772c95372cfb6138c14138a7572cab073692372a7113eaacb3eaacc3be8713800fb0d81f42d025271049e0d81f57004c96f28622d02af2c02550d818a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x334cee7ca44f7f688b93d0807ca45193d0024e2e7e4e28669216da330f653a1441392863472aac2f286a472aad3330ed334e507db50291dc9e34e84e334cef7ca44d90542c0e334a20462025c61585d3f472c5c08f684c4e28656b126f8ea8656794b484926f8145c081461c2046151ef5aa8dc61572c61c8cc5c08b126f3a14b43928658a926f37a86534e84c8945c04553f488461588462026875587c60c25c6077ca45b86d3fa3d210085d3f84e2e784e2e747c9f8f84945084945183472f81467d7db50b7daae1834b2e835047823437814953814fb655e46f8075af7ca45a7f68303d20ff7f67784e2e774e2e737c9f8e3a149e3a149d3a144d3a144c2f286b2f286c7e286235678334e8727daadd34e87434e8710e33480e33477c9f8d),
      (19, 0x87c63d7ca45085d42d7764bd7ca4528f684d4e2e7f4e28677c9f866c1a197ca44e8eaa5c6794ba9492fc8494468346db7db5038349b8834fee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 8 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0x669ca0a113095f2e7b6b1272268d9c5985fc4d81059a0d9c6b14599a2073269322696916a01b006392726205fc6394592849489f968e1d00ca9e03624d80fe4a1ca09d9b00392e7b9c93099b168e72c94840e9169a13223801053800fe2d02549983629884d52c02549786ed9606f09606f1950c12950c13950c141c0058)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2378
