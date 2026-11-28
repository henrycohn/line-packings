module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1302

private def images : List Nat := [
  0x88e91a89bc16d2018e940c35de8801046ac1cd95d6958e0eadd202326758e0ead920232672022ab51834cdc6302ae858456c90a10288848c55ddcc85c04ab92a64ce31028a448c56de0e01142819cd44af5202ac838c35de482026c758c35d608012345304fbc9065326e01055b40c8231337580bac0c201ab01208fbc94c01234128cdbc90e01af5740834cd8a00af2520878d18eadc049b92a644e3201cc128d1b511220194128cfbc910010467419495d69349a800a17a288e0122c11955b391200a06231137595400a48228d1a598e02e0e9d06023127001c4128d1651129350230216511d520193726b138d7701046b3a6d82ea9b544071a6a232299d5cc010d1b28486de505d46023927ace2c010cfb28481008abc68999ded5d60e9d8602312701194128d1bbd12ade0e5cc6023127100d243697595f16c84081aea23aa9b8804a2a2e62667a0048bb632595e750804b3270726a7040c2229d445993711358580b6c8c248dd0bd560349a548dd0ad960349a51291201997ac08e934c040aee22a9175502302d25119175a6c010d1a2848859cc010d3a28482018983a471aef485d02301d45119320189756071aef2aae0e9d8602312701048819d46caeb0088e341155de4d0104871ab26c2ebbb6505d460239270088c33a554de0b1225001957ab88c011d0119576c91412004a2a2e65a679344081aea23aa943c4091aec242ab934c040a8e22ad101048552326dde7b2e0e9d060231270388a30af49220d0284623ab285989a454c9d8e0239230388a30a16a224d15006449ae85d6515c04921ec55227bd402819aa449e5bb44081aaa23a6900af53408b4cdcc102d1231133bd540344081aaa23a696113574c0bbc0c2b4584a2a460090f12806451f095da585902301d45119334248009d7a288c854c040aec22a4f201d6650478c94801046a322b75a690088c81a49abaeb742ac010d3b2848849cc010d5b284834802a21ec55a2520195838c35de484484081aec23aab85cc040a4c22a8f01046a398b85a6920193758c35d608bc04071aaa23269b404071aaa23269b466c0104bab8c8ab8c06126812ad164eae0104bbc0c8740c0612a812ad38d14c9d8e023923ac006bc9aa121e5b4e2c010cfa2848231c050a903225743d42302566121523a6c55811a20467566c010d1b284885406bc9aa121e57d84051270332a994006bd1aa121e5bca0e5d4602312754440612b233ae9611347580b9c0c2611337580bac0c265a84301d25091075984302145091274cc0612c812a912020e658479d148010c292a8d442efb3a6c010d1a28482018e858c35d648754c06126812ad1,
  0x2315375809ac0c2a3220512e61224f3004eb4e04626ab3004e85644626eb70086b4262436ab921a6b42a2011cbba1e292a86011910185075492ba58a921e2a2ac601191b3220512861224f8915365809ab8c2042a2229c645993200ce658509d1482004e858cc5d6486115375809ac0c2b3a0c010d3a284875aa43020c5091274d20612c612a919180fa5c4d2c50a5080fa5cd12b5129b095758095c0c20118292a86442ef011c262ac644a9101202629c6452d310088349ca6de156d24f458c58a8402004c758ca4d61210092341885ddd5755206126612ad120053658ca4d5d0546cf450456c8c02455365809ab8c224d95758095c0c2050514588f3cd4c04493650095b8c200202229c6451935c24ead86023127710149dd2a644e39b14ead8e024123610148dd2a93ce32004ab459479e6940816a45aa99de50114261a9043ad333aa040a0c22a57009043321654dd52004a646b679e69122005124e33297030959a63758cefa99c040a0c22a5795e0e5d460231276890081aea23a7565a6e0104bac0c8a5a2c0104b9b8c810086a491782daf0090623957855939808271af4441ab4094081aec23a75819c040aac22a57819c040a4c22a97100869411575d6d100864495585daf7100c9d92aa44e303089b4e8b19e2f1181095daeaa56502054b3632595e71100c5562eba6675da0e9d0602312705a71650833bd4805e2f954833b548231347580b9c0c271a00612c812a930120e658479d1480118e858c35d6489da2c010cfa284871a00612a812ad312a8c01113b38d001a121208fbd14c100869411772e8d300829221453eed100c442a566468fada0e5cc60231270118a309d792215100864429672e4d0560e5cc60231276008271ab2442eb69a0040a4e22a970104881af47c9ab011919a6af38d77bc0c040a4c22a8f011c9bd6071adb2b008c9a63558cefa494c8d8e0239236c8c040a8e22ad1b8806ac16c74d2540806bc9ae855659204081aec23aab90806bc16c75525011d3aa6f138d6db8804ab27072d275ca0ead86023127055c4128d165912b522c0104b9b8c82312e8580bac8c2202d3625d138d75012763404dabd0a01274128cfbb5108556e010d3b304801189b4dc71aeb0a5e2c0104b9b8c85522c01053b38c8011d585cc35b6488496e010d5b304820189b3a071aeb2012b01194d7c9160128a30a0f6a2560126e119576c11401233658c35d5c81a5d0ad960349a501af21208f8d14c01ab3758834c58a102f1231133bd54054049b92a644e360271a5c833bd4898d8ead9203416562a6e01055b40c8a2a2c01053b38c8010c2a2acd449f11014891a056d2ee,
  0x9228d85c455b8c042a8f95c456c0c0011c6509909229610088950d66ae0e942ed450c57a84085566bc9a0121e56caef450c58a84071009b4d8b19e34ba1a610250711545004624194925d6a21e61015281196ba1e61015281194a114c758099c0c203089bc6871ae6e03089a46c71ae6e811cc55813a204645e4d854455b8c05228f95c456c0c084aed450c57a8405c2a6bc9a0121e58a1e2a2ac60119383aac010d3b2848552cf448456c0c08a1e2b2a8601193ac166b3a620118925151658099b8c20185074c97aa58aaba66bc160121a5ba1e23024a612156008292a8643ef1936ef450c58a8404baa06126612ad1bb220512861224f24d4c75809ac0c243e8d95c455c0c0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (18, 0x138e7c08c8070464048091b8c048dc40775be033b78817274008e6e20473740065db0094ea0078a92024ff90127fc007c3dc03e1f400cbb5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0xa407e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (17, 0x1345d409a2e904bdb9023f00000cb88082bc783d1c801cb1340e58be07a81903963a41cb1840d1a8b05f84d03187d817e13600ca5b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0x1480960a40840cf27b86793d83196fa17f2510bf92805b6a502aa9121554930aaf750557bd028b1d414587c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (43, 0x231eb0118f6e2cc8421664230231ea4118f5e23552111aa9008984e042ea0e2bf6570ff1ef8792cf83a42182af42214faf38a37c7051b3821fe3e413a4aa811cdcc4cce962511d711b08e0926a5c46bea6235f5211313e085d42041e25c1fe3e30f259e074847803e2001ce2fe0dcf2a86e797c353aac1a9d570d4eaa86e76cc373b641a9d75)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (88, 0x286b1293d5d989cac4a4e562211aa8f93d5cfc9eaf724f57b3272b3f13959ec51b3844d71a8262ce112fd65c46bea222627b2529d3125844414ee6c48f3e41df8d38efc69074b6dc3a5b7523faf811baa148ba44e45d22b22e91491748b48ba45845d22822e92f11749808ba4be45d25d11afa788989e86ae31c44705f1ab8c60d5c6286ae3443571a11d2c210e96da487dc5635718920f99e1098ad883e6863bf1a0206054902e4007e829e3cc14d1fa0cd0f3066079831a3eb7621e60b20f543007981143bf0dd1d2b0e0e6d23871a43a3749541b1e698d5c61868a25e33c33d1906828c8340c617bce30bde9185ee00c50f306287943143e9185e9a0c2f88c617ac630bd62179e9b0b8dc705b066e2d8339)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (53, 0x3a5ba430fb968e96e54c1d82c1e4b822f917e8abd0e83ced0a30bd38185e9b8c2f6f0617b7430bd6b185eb517a5ba0bd2dcc5e96b22f4b579754e201e8e3c0f503009a2e8167490c1ea05c15718f2e79a016d17901e8e3e0f50312d1aa51679bb0b3cdf60f50360ab725961b904afcdcc57e6e72b6125156fa84a4dff25435072a1a8294efadca77d701e4b661570ea82fb5b4a4c0240bed6e05f6b782fb5b068b15a51dd38)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (73, 0x4f5757483abb23fa8588ba6ae3571b11ab8d9107ce911d87988edbf94761f4a3b702d1ad62a8caa804666039c341f0d7ddf28bc5e2452fcc2297e7cd7df5e89cdc144237d0bcf4fd0e6ed6638400434296a143bf908216c83f1dc41f8ed20b8e29038f0680747b3fe05b1fbd2b441dc0c7d6a543e778d9efbd24f530a608d0740468361e72f54ead68877f5073c0d491dfd418ecc6fc67e0b539f4299d5ad2ce9e38e73e37b3932009c7c82ce1c8846fc6be3722fa1b538d8d97a626befd222f403117a01c8bd00a6a5ef934a7d19a1b410cfc21c6692ae328ecb99276b8c7099a620469)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (35, 0x26b8dbd33e16092e3a53bfa761dfd278efe9e877f5023bfa7a9c390ecd7de6a6befe935f7b6a63ac4d31d62870e42c4bf3e09afbf452cc7da8a58704abaa92531dd0b3a6b61571b30ab8da055ce9527c6d292e38748f72a968fe10b3cff059e80f0ab744855ba28b0dc2057e7f2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x17f24d54b6cc8f305cc74bae03d50ea1e60460efc36874ba5aa35d5e0cf27d2a323454e9af6a1d6e40cf27ca9b5a5939a8d8a5655b0cf27e06793ed4acab29b5f9152341b8d162b0a3ba4aa35d1f0cf27ea8a438d4521aca1d8830bf92928397cd3f22f49f918a4f6c842737b213ade909cee294dafc902fb89c68b15c51dd26)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 5, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (37, 0xaa54da60b5972ac94698188a6bfc0d95f1bf3973cd097ba43e15717b5e07392ec1c097590bc4a46b05cfb0b2e1cdc094a7264a4fc15bf8852d916d56bec6eb4e3b62cf3941679cccb3cdd659e6f359eceaacac0ed62d810156e43581854abf9b915c90f2ada812564256aac946154a50c5cf341)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0x2a95398b9e600ab253267a34a341974954a99c5cf2ff559291b3d1a559ddc4ccdbb5265f1b824b8e3599e380b7ede265f1b89679fdcb3d014cac3ed0ab73b055b9e15fcfe2ae487b649e5fb20a5ed9052f8c54d004971c630bbb118fc55ac54cfa5bf6ef3192548b3cfec59e80462a596312abe187d77ac2ee87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (16, 0x2cf3fc855b9c82adce657e7f36c71603638c9db1c65ed8e3646b1f7535ed4fdac7dc2d5121f6a22f6b4e73f9a56f58d11345)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 7 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x6d76d0b6fce656b9c22daee806cba78b6bba05b2e9e4b5ce0c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 3, 0, 5, 2, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 6, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 6, 3, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 6, 3, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 6, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (9, 0xe08b7670b09fb7e42d9c2c280e097716fd8de37a45f1bb0234dc846f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (47, 0x3cdcdd1c7976ceac5497827fc3cbc3e9c7976af1c80778e404bc11b89deede2eec9d075cec3bae7605d73b00eb9d7575ceba3b7d3c5dbe9e4e3ce0c7639ccb8f3845d77b00ebbd8875debe3aec67dd7631eebb18a7215803a3cde9cde88ae3ce0b72e10d38a875dd58a86eac53f74e9643a74b19cb688ee9e76e74f3b63a3cdf9cecae8e6f4c672df623906a6dc79c04e29895)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x1eb2e96f4e145)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] 6 55 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x89073944562fa1aa1430c552b8878ebc5aec122b8a6b14c53b87ac5f43540ca1eb1d30f58c289abc7c351c821eb1351226e6891648445b20e1aa13f10e94a8874eec3db21e16af230d5035872b2a42d5e4a16af270d472385abca4261fea16af1f0d50a2862a83c2d5e421576090abaff855d80c2aec0a1576070abb05855d8041c96be13275f0725b084121ac1c97ce0e4be90725f78392fac1c97d8948ba506f80081e5c437ef5d1bf7adedfbd6e6fd8bcb7ec5e0948c6d05e6a28279cec13cc1a0798dd03cd842522e9be54aae05120cfcbf2f80de31c010d01ff75b8e09724704b8b3feeb79fd1198fe89077f448d3fe8bddfd1164fdbb0a25231c12918e5f97e64fb62ab7d78813e10af9eea5f6f952907ca9553e0fbadeea668f688e47b44a53da2549ed1258f6895b),
      (35, 0x8d4f1c46a070234725911460488a30a445183222ef691177ac85b1b046a88520d8d58f74a4c7ba7723e72451ee9488f74edc75b1b5e375e4f1bafe78dd883c68cade3467e0246377479bec73ce7236d8b0eecca3776652c69db8e1aa0691977d78c3c0344d5e461a8e451777ff)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1302
