module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0213

private def images : List Nat := [
  0x62880b3a833c64802880a32433be08010c2732c95ceb0acd23bc560339a501046532917de48001639a5a0341e50104a33a156de4800080532433be0840a54010d75b9b0008868590d7ca8a20154120d79ba2c2018e340579228a12ac8018959ba2c0114c119177ca3400906231517d2f29d9d548d9151006011861214f8d2766100eb4d478d102259c062a671a6b00008a120cdac26e0100e64d478d1028008e3484da22ca0184475a0b6d64871010655479d902009443410d7caf40008e3404d9228a100c8550919b2ce10088848cbabacc10088858cb9ba8c0118e119178d26a6d25779511508060094c010d57ca2803142241c93cef401882849cb4d6cc00886521919daae0104e659478d24810146239898d2f220182341cb4cef42028a119176c1f27120062aa71a6f25098801897ac26e0104c758cbac248201861214f8d276000c41290f6cab00090433a0b6d6f20098a018954c26e001441190d7ca3400142239893c6b250916010d56c1f25090c010d77ca349d99589d4f40804008c4531117d2f2201cc120d75cab02018a120d7ac26e01a041290f6d2f2611c0b2a671a6b00090481a4b6ddf4011c062a671a6b001882742cb4ce8c40a92018978b1ea2300ab51c34ce0610106231517d2f2008864424d7de8a2018e119178d26abca8f434503008a0118271acb4ce3423a0062aa71a6f21008a3220dada6e300901214f9daac0184483a4b6de88100ca231c99dab0011c262ac74ceb0100c8229919daae00046239898d24a0100a651c34ce06008c444a0d5d6ce10088341cb9da8c0114063a833c648000c2231c95ceb000082341cb4ce8c041c430a4d5dd350004a231c99d2066004a23a09ada4610106512917ddb2010cc1290fbcab0008c4822cd5d66e0090481acb6d5f2201cc30a175d53323140b3a833c6482014c119177ca34231c0b2a671a6b0001c430a0d5d5330104c33a0bada480004433a0b6d64851014120d79ba2c300448390b6caf4300447510b6c2d20184c22917ac26e100c4821cd5d6765100c120d7ac26e100865218f8d2769a6a3bc560339a50100a120d59ba2c100c47418b4cef4100865498f4c6f461140b3a833c648100864414d7caf415948018959ba2c0288c119177ca3470086b41834ce8a0184c2290fbcab011808550919b2ce118104488fa2acc3004e859056ca8a1100a448cdac2ce50082a49874c6ce03a0430a4d5dd3551016120cdac26e0100a120cdac26e80086749834d6ca100ca44a056d6ce22ac063a833c64850082651c74ced0bca9079d496100200946239898d2f200082549874c68e100c8849c55d6cc008c4651c95ced0,
  0x10466514fbca081200454a0dad9c601142442477de8c30044651cb9da08100c4441cb9da8c50082442477de8c01882441cb9da8c010c2549898d2ce008867590dac24a01142339898d2f2008c45490dac2ce00904650cb9bad000082339898d24a000035b52023a2700000229834c5c600000120c55ba2c00082441477ca8c008c4549898d2ce20142339898d2f2200cc12917ac26e3008e121578d26c22a80b32433be082004a331d3ada08200cc1290fbcab001186742c34ce8a610165504f922060118254a874c6ce2004c33a0bada48118104494fbd18430808849cbad9841180e8550dbc9440184e65891a2a481100e53111bd246100c442a4f6deb06100e55851a2246bada3aa5e034a25100864494f8d2cc0118a120d7ac26e62856010d57ca2800906512917ddb230082849cb4d6cc10086521919daae0284c010d57ca2802da3aa5e034a25100c4849cb4d6cc10086551914cece0100e53051a22460100c5504f922063004483a4b6de883004475a0b6d648008c8229919daaea1140b32433be08100c4822cd5d66e30082742cb4ce8c100865228f8de6c01140a32433be080008271a8b4ce2c018101214f9d184100c4742cb4ce8c1008654a8f4c6cc100864424d7de8a02894120d79ba2c0308e340579228a60086b3a834c64a60086742c34ce8a7100c854cbbc9026101674ccbac10202ac41190d7ca3415248010d75b9b00100c74ccbac10200086741834ce8a0308e119178d26a30810755899d9440184e23151bd2480205222991ad9c61100a44a0dad9c610088542477de8c0008663a834c64a70086642c34ce8a01046659517d24801048551919d9c69de27aa5e0129a550914010d76c1f29d523bc560339a55008c120d7ac26e0008a120d59ba2c7008c340579228aa2880b32433be0803563aa5e034a254b563bd5e034a25010c2651c95ced020154119176c1f263880b41433ce8802563acda0341e503080a39433c64803804854cb6c90265880a39433c64801142741893cef473080b41433ce88010c2732095d6f22014263a893c6f200080639433c648010465524f6de0801048629d3ada0653080b3a833c6484d563bcda0341e5100ce221578d26c4dd63acda0341e51008a321d59da2c01802849cb4d5840008c119157ca2a00948018959ba2c0114263a893c6f21008a341d54cecc10088339938da8a00046231517d24855080b32433be08bb563aa5e034a25040c2712c95d5b250048231d3ada0600048229919d1c6508044524f6de06]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8520 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0xcc6ab145f90138d460ebc061263b110d3dd110aac0f8df80ebc070ebc040cc6e110d39c0f8df70ebc050d505c0cc6fa05d4d108698105d4e90b5d67010f5707538f0a4f460902e10903d408698000878207538b064e1405d4bc04f59103538b02836b010e1c008da2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8521 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x210b12209a0020a90620bc111e061a1f92551e05f5161ca11d27f41c31e6161c7c1ba7061c4e93161cab161c891bcaa91a2fad162fac19007a19008f180b0f17c5eb161ca8161c85158782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8522 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8523 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8524 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x2c3c022b4a702b4a7f2a199629996d284dc426cd93274f2f26cdc325cdc72403ca23cb132283ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8525 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8526 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x454aa926afac442fad43ce93269c89269cab42191241948640b9a425cd923f75d43e64e13ddd673c54e93be9813ace4f25cdc139e91b38e4ec37a76c3327443583d236048d3583d4341486332d42330f1f3203ce3184d43003ad2df2452f5d622e849c2df243)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8527 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8528 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x2c3c1a48cd942b5040479a79284dc5274ee125cdc54683cb2b63eb3203d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8529 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8530 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x5e5adb26b24626b2525df209269d9f269da55c64f15b640542197155e3eb5c64ec5b691b42276c5a4b135997a558dd61576290268d5956e4e655d04056e4e155ca7f25cd8f37f63b3e64e63bd5413bd3eb274e9c25cdbf39e40538e4f1379971333bf154057037991253a7443203d231848d52055151833e50049c4b114b25cd7e4a0d0b4fdf944ee2904a0d593ddd634d77b64a1d9f4c72094a1da54953eb4b39a44a1c89274e934a1cab496981)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8531 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8532 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8533 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x62914b61f7b62f5d636085515f7245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8534 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x6e4d86735b856e4d7e735f94728d0b6e4d8f71763b6e4d946e4d927075d46fca706e4dbf6e4dc56e4dc16e4dc725cd864fdb85685d616add633ddd656dcd2d4d77a36add65685d633adadb4955416c033e6b03cb6add6269caa9685d6767d4e96683ca65bc1a65bc02641a7963196d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8535 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8536 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0x43ce9c4a32464a325243cee15e4e4f4a2fac77afad43cf2f4a4d934a4dc37699967517a574cdc574cdc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8537 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8538 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0x7b3c117b29067b1a00931268910d52850b1192b753910d50905f207f0d3c37c6b49059cf8f89bd8e5f907f0d468d46ab8c04597e008e8b81438a052d86013d895050884be77f0d3e8709268602447f0d5c850b777f10e384610483d98f82c02e7f0d5e82c02581813b8040287f0d5d7e00907dc9497c115e284db77b4b4c7a003079cb4e780001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8539 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x96d99526b1f6269d9a9fc94c5997a49d11489e8aeb268d549d1147905f289711439059e99711469c045c9b00ae8950579711448603b49a845151833b9a8452905f274b1149971149990c459059e54a0d014a0d5797114b4a1da3985f9f4b39a297114a4a1ca196d1297c117d284dbf26ce9c7a003195505c940002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8540 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8541 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (55, 0x7790448509d4750b784a10d64a324caa27f4aa199e751773a99a79850b12a9999d8e5f937f0cee8e5b84a208dd728cee735f93a8f2148e5fe57f0ced8e5d3fa7d9e57f0d01905af29059cda61044a53d2a8e5f94a3cd7e7f0d0b8e5b85a3cd86a4011b985f9c8e5fe6a3cd787f0d0867d4d17e007a7f0d54a20aeb6291487f0d537f0d57850b787f10d684610583d990a062907f0d592f5d61a1046ea062937f0d587e008f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8542 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8543 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8544 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0xb2b9a1b027a1b10df8b03c07b10df9b03c03af9915ae1975ae1998ab4606ab4728adf5bbac0363ab4605064f4503538d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8545 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0xb29146b04aeb073bec073be7b7ca62b8da82b7ca6eb7ca60b8da86b7ca6d124601b6be98124600b5917db5ba840853eb0855410776eeb304040853ea064f4603538fb483acb30370)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8546 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8547 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xbc1789bbcd94b94727ba45e3b95040b9472b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8548 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xc616f6bc182cdc3d4cdc3c1ac8a706c8bbe9db8de8da0de4c6182cd96fa5161d9a1631f6d85995c796c4161d99c79458d76ccf161d6eb8ecd1163130729d6eb8eccf711af7cce954161d6c712d6bd5d129d67386d41d9cd5ccc61631e6d41c7c161da316324cd3f386161d9cd23d4cd17209161da5161d9fd0dadb163252163246c2011bcf846e32033ece0551540404cd0d51ccd3e1161da4161d9e710f573202e132033bcb0451ca03a6ca03ac3202cfca03a9c99d6ac9b0ecc616f2163d3fc9bd3eb016e1b016e3c7a0d8c78e1cc89687c7a091c78de5c6182baf9afa161dbbc527ecc46917161dadc3a7a9c46403161dbd161db0c3caf21632c31632adc2011cc1049a320336c0840722832dbf0ac5bec5f2161dbc161dafbd8912228235),
      (2, 0x163d2addd990)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8549 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8550 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0xe41773e417a5e41789e645e3e417a4e41788e049c9063e98e5c60187127787149ce41772e417a3e39265e39275e26904e163ebdfc6bde049eee04a6edfc6aedea7efde999bde9999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8551 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8552 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8553 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8554 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xebc00e9805ee885cfe70ac3e71685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8555 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xea7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8556 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xecf88bebf889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8557 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0xf345c243ce13f2c5c2f1924f74cdc2f016896e4dc2ef124dee98dee70ad6e716a7ed005e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8558 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0xf78ad6f788aef78ac3f6924ddb8de6ed00d9f505cff49689f496a7f008aee980d9b03c00f49685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8559 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xf9124ff818de)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0213
