module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2584

private def images : List Nat := [
  0x332481008eb455465a881008674d5112ad5818089308e33a8a2004cb4112122cc200ca941d5bbc0244a8d3c544142cc200c892dd5142ac200c892dd713aca200c8855933416da4ae02392333977942a0231234cc04646c35d5c64d40474ec35b60660ab371016520d005a3361142451e7332c81008eacd513494400910bb68f12aae30088b4593052f03090453e4d12a6e30088a599105a08119c464eab12ace300889519115d84019c882eb33514400910936cf7c80455a876c102645020115599df693c801229769e2a141b7a224033965349440090e83696332881009074d568c80455a877b50203a7651182342a971ad3610158204a122d5718109288c35184009487c6d39c440232c93be8a9bc4022ad13b68815dc401a126aea9051b23090ab45e505da811a0e9d56515584019d0bae696444022ad33be888d404626635ddc699a966100e8204a9dc04726a35b60604d2e232aab44e3a9ad36100e8204a4d004646c77c9426c402452cf3cd4470af58100c520d244c8012acf89eac0526c22ac243e27b0ab37100c520d04d00464ec78bd4215e0401a487b6ab7cc02552d13a5840522c22ac2449e7351840094893ed10552c23a6685d6374c40232c93c68a359020114c9c5f434d420118eaa636351020114cb45f26500454ec78bd0235c8012a887c66c03502351f2bacb18d00453ec76c9024448012ad479e6c14dc60118ab4535932c8100867555194402552cf3a58498af57100c520d043aca10086855939d004546c77b50293c02452cd3c54415584019d05a67614d440198eaa63635c801224d7c68ab480453e876c10214dc60118a8a6b7359020114c8be9235c80122506be8a35c801220dabe4a1548033ad05a66c35c4022a8c8be48649440090685e8f14cc0232ca8a6ae35c4022a4ca3e0814c8033acb4c68c3580244a8d7c54498ab67100c520d0a45020114c99df635c40232898be4a14cc0232d14aeae35c4022a917b6480480453e876c10204440232893be4a03c0244a8d3c54400ab37100c520d00440254a8f3a584045020114c99df403c801229269e2a15006646c97c9441500664ec98bd443544022a4fbb60865004546c77c90214cc0232c98aeae14cc022acf8a6ac04804546877b502144c022ad47a66c151860114893ed114c06756cb4c58414c04652d14adc6a32c81008674d51b4944009068368f04944009068368f8d14400906936cf3414400915bb64f12a6e30094b4589730699da8022a2712a2e30092a59897c404552c34cd868cc04652c34adc6bc004552477b502332481009674554b4004552477b502012f58184e62912012b37185662910,
  0x13a8a200d34c59613944019934c6d4151c60118a4c6d3340801224d7de8a04d0233acb2b6b015c80332914be4a932881008675951148c02328a4c6ceb1a504080ea308a14480332897de4a35c4022a4f6d608354801220d7de4a149860114f4c69615cc022a4f4c68c122cc300907c95485c801224d3be8a1440665a897c94435c024424d7d14401a924080e8b08a148c022a8f4c6cc12186011507ca968bc0455a876c902332481008e8d95414184019c85d6d341a9250810b388c85c0244a8d3bd44149860114885a8f129c601188952d1331020114e8da9281a924080eb308a70ad5618109208aa8ad36180e8208a70a96618109208a58a96718109208c582f58184e6111258ad5718109208c982f57184c51110982b67184c5111098a966180e8208ab0a936180e8208ab8a936180e8208aa0ad36180e8208a98ad56180e8208a00a936180e8208a15880332914be4ab8a546180e8208ab0a546180e8208a50ad461012820ce8cc02552cf3a58401275bb98612151bc80453e876c10250ab67100c920d050af37100ca20d0bc804546877b50250ad37100ca20d050ad161014920ce7d80454a834c586648698d2e0229e78dc40232893be4a7dc4022a913b6489514400906836cf122cc3008e8495412a6e3009045196122d3718158288c71a96610138204a122ae200ca936173428a2004ebb5127d004546c76c90212a7681808a308eb4d420118e49e3412a7781808a308ebc40254a8f3a584a4480122cd79e6abbc801229269e2aa3c80122d269e2ab45020114c99df48d00454ec77b502332881008e9c556]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103360 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 6, 0, 7, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103361 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 6, 0, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103362 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 6, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103363 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 0, 7, 7, 6, 4, 1] 5 21 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x10c54000771)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103364 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 6, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103365 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 0, 7, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103366 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 2, 0, 2, 4, 0, 6, 0, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103367 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 2, 4, 0, 6, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103368 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 2, 4, 0, 6, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103369 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 2, 4, 0, 6, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103370 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 4, 0, 6, 0, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103371 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 0, 6, 0, 7, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103372 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 0, 6, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103373 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 0, 7, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103374 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x68ac0068b17068af1068ad30688030688e7068895088e5c0a93b3068ad1068893058ef709a41c088e8d079f8105a73d05a72206864a058e14041f7603159d021f7c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103375 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103376 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 2, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x3ba69f3ba6963fea56376a8b376aa83ee1d02aade13d1a7f386db2359a26363fe7386dca39e335386dce3ce5d03636433bca9b376d703a3806363fe4386fc539e316386feb386fd7376d5736363831173c3431b2359caf3410a63410b03410b8330b5a330b7d330b3c32a2e9311741163e3c2f25c92e953730a98f30a99130a9ab2f203a2ea0a02d9eef2c317e2b22f12aadcf2aadee29a824281ef22726e326964d161dfe25674722a74c2120af104ad210277d2439ba2439b90fa73d21193c161de723632922cab916333516330421156520011e1f04781e81361303191d04ca1c848a1b02f51a815219061d180838171215161de015c59c148b481301d81286631189ed1027d20bb9ba0bb9b80fa7220bb9b40e33350dae140c82a20bb9b2),
      (16, 0x3d1836446d6a359cb1363cd0386f6439e355432b0c432e0e386f6e42693e386f6b4269584121e9362c5040428e3ba698)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103377 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 2, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x59570459572658bb7d58bb7758bb7457253057252257251955c7de446d6656361755c7fd386e9f4fbfcf53d73b386f65386f63386f6f386f6c4a6a5355c7fc386db14fbfcd53d73e386dc9386dc6386dcd3ce5684a6a8253d737386fc4386fb9386fea386fd44a6a8055c7dd54e88256361e55c7fb54e7fa4fbfca53d73a51e94251e94551e94151e94451e943376bf452e00151e94a5062c9386db34fbfce386dc4386dcb386dc7386dcf3ce5974a6d69386fb0386fc6386fba386fec386fd8376e0a4a6d6850631b5062b544708b4b675a4fbfc74fbfc94a711d4b67c34e73904b67d448f1624cd8164df2604b67e13ce54c4cd9284a6deb4b67b84a711b4562ba49730f45632248f11a47c93d46e82645631f46e8db47cb9746e8254562b8),
      (22, 0x55c90e5deb7756362955c91955c9275c62c74470985b1a394fbfcc5a590f5a59165a59125748d05748c85748c055c9265957424fbfc5595727595744595705595743)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103378 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 2, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103379 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103380 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x10eaa010eb7010eb4010ee7010eed010eec010ef2010ef1010ee15e8f2c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103381 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x813ee2886e7387d33e86e32f7dd2b882354985bee9849b83839dea8234798134d08018028018038018057f15a47f15a77f15a37e1bc07dd3717c929d7b45f05fe3c76ac6bc6718076717bf7832ce7a99257832d87832d9792de87832db659bfe612431770a0d74c57872675e4fbfc873d3157267d976e1717267e475d5c573e79c74c64974c6335c64bf5b1a5e73d4277267d871aab56637bd659bc96639bc70332d70332e7033306fadfd6fae1b6fadde6717ad6eb3d5359a246eb3d86eb3d96d2ee66eb3db6d2f0d61241a6ca0f96ca0fb6ba0166920566aa0966920476639ba68b9ba6717c26717c4613b8e613b8f6637b16637b9659be3649b56612432612433621d2c63afc7621d2d63afdd621d2e6124035fe3c960515d5fe3d05fe8eb),
      (37, 0x6718026718036718056717ba6717bb6717bd8ba5d95c64d88de3137a99287a992c7a992b8ba5fd613b8c613b8d8ba5fe8c68185fe3f38ba60086e33186e3308ba5b36637c46637b5659bfa659bf9659bf861242e61242f6124308a1ddb8a1ddd5c649989d33b7a99237a9922813ee1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103382 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 6, 0, 7, 7, 6, 4, 1] 4 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x908af68fcbfb8faa708e8d925fe3cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103383 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 6, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103384 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 0, 6, 0, 7, 7, 6, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (54, 0x6717c89e4539921917613b9296458a9645896637af659be06124348a1de98a1dea9363269a52b892193b921922813ee8813ee99967e799533e9de49c97533b82354085bee2849b89839ddd9c917985b4d0621d27621d28621d2991b9b69754e89646a99646bc9b17169a52aa921920983ade99533497532e85beeb839ddc9822f79754d096468296467c9585bc948d8a041f770315968a1de793632992193c91b9b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103385 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 0, 7, 7, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103386 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 0, 7, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103387 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 6, 0, 7, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103388 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 6, 0, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103389 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 0, 7, 7, 6, 4, 1] 4 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103390 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 7, 6, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103391 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 7, 6, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103392 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 7, 6, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103393 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 6, 0, 7, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103394 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 6, 0, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103395 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 6, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103396 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 0, 7, 7, 6, 4, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103397 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 0, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103398 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 8, 6, 0, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xab0ef2ab0eb4ab0eecab0ef1ab0ebfab0ed6ab0ecfac8e36ac8e35ac8e37aa904aaa9093aa9049aa9092aa904caa9095ab0eddab0edbaa9048aa9091aa904baa9094aa8ff7aa8ff6aa8ff9aa8ff5aa8ff8a808b2a9092ba9092ca9095aa9095ba8091aa90951a90952a80907a909d6a90a99a90a7ba809c3a8098bab0edcaa904eaa9097aa8ffba8099caa8f2caa8f6fa80910aa9007aa9009aa9023aa8f8faa8f8eaa8f91aa8f8daa8f90aa8f93a909d8a90a9ba90a81a80995a80998a80999a78810a7880ea7880fa7880aa7880ba7880ca78813a78814a78815a7880da78809a78812a78808a78811a78823a7882da7882ca7882ba7882aa687d2a587cba48838a587d0a48839a38b48a38b47a280689f86a49f86a3a105bba0869e9f86ab),
      (65, 0xaf8c7daf8c7caf8c7faf8c7baf8c7ead8bdead8bddad8bdfac8e6bac8e6aac8e6caa905baa905aaa905daa9059aa905caa8fadaa8facaa8fafaa8fabaa8faea909d7a90a9aa90a7ca7889aa78899a7889bae8b5fae8b5eae8b61ae8b5dae8b60aa905faa8fb1ae8b66aa8f9caa8f9baa8f9eaa8f9aaa8f9daa8fa0a909d9a90a9ca90a82af8c83ae897eaf8c82ae897daf8c85ae8980af8c81ae897caf8c84ae897fad8be2a786e2ad8be1a786e1ad8be3a786e3ab0ee1ab0eaaab0ee7ab0eb7ab0eed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103399 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 0, 8, 6, 0, 7, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (49, 0xcd0b12cc08f4cc0af7cc0b1fcb9ea3ca9f77c98d8bc98d8ac805b7a105bcc71bf0c69e82c5121ac40633bd0619c31227c29227c18619c08633bf88f3be95e2be95e4be95e1bd0614bc9230bb0106ba8616b98b13b98b18b98b1fb71632b81cb3b81cb5b81cb8b0191cb71633b61f9fb62473b56365b0191db494d5b494d7b494d6b494d4b494d3b38641b28e26b115edb014ea)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2584
