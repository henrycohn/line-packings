module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0986

private def images : List Nat := [
  0x1a677ab960341a51cec9ab960341a51de899b960341a51de51a3120339659b0c400950451f655de8954456c0c0419c201153646d45326475809ac0c21a6f3ab220229e71d6c99b220229e780946011d4626763de51a312023963b004e3227569571551e895c456c0c0819820111653e92a2a24658099b8c2b30c400950449f4951e4558098b0c295de4550098b0c212a80230d1b4dc812980238d3b560813a6033091b5148141c033093b5148159c033091a494815a203308fa494833a6023051b5148920ca1028e23237132c0238cb9d608342401208fa594c35a001208f9514c12280228d1b4d8e12140230d3b55d012980238c9ade1212ac0230c99d5d002a82448c56de0e15140230c99d9d033982011165525033a00120979514c1220033895b4d8a139060119255236359820110f5525014946011c965ab0019820111153e92030c400950449f4a49e4558098b0c2141060118f5527655224658099b8c2a29e895c456c0c0049e4550098b0c202a24650099b8c295da8854455b8c0049a8854455b8c0b55a884c455b8c0adda884c455b8c0bd5a884c455b8c0055a884c455b8c048e75b31ca200d020194b4e2b48cefb01ca2327548cf11d2c99b960341a5339820111155a928484e302aa2313748e77ab1ca200d0658c400950449f4638c40095245236545e8a5c456c8c0142a0338899d98ab8e754b1ca200d0b881251234624efba0503026c23975052e4545834cdc6052c4545834cdc604ae2440c55d5cc05242440c55ddccbc04e3026a23135940c81028c229f7a3e24558099b0c25466465809ab8c2a3da895c455c0c0bbda8954455c0c003e24550099b0c21220a2028e332d2bca04550097b0c20115040acc33a931220a2024e33297ada0874c455b0c0bc248754455b0c09daa8744455b0c0a8088119d262e366008e30ad042e745008811a15736f23004e61291526766522eb4cc55a0405008811a13736b685aa4548097b0c254a8885c456b8c055a48854456b8c06008e30a9042e7765e2ea4cc55a04080088119d462e765090401993746d4809040195663e9284ae4550097b0c265a245500f920461220601192552ce33ac0120958494c13ac033091a494812200228d79518e8090e302ca23293a008e30acd42e32331c20111655250a498eb44c55a040121c60119054a96331c20111155a92332c20110f55250619c40095044a9684d6eb50c961002009040195163e9295a04550097b0c29514885c456b8c055244658098b8c2122060118f54a9604a04550097b0c204944650098b8c285aa874c455b0c00520874c455b0c0a5e68744455b0c0ada68744455b0c0,
  0x14814411f6544edac012309b643cab1a6d59b960341a56c850302aa23937b404e3026a231350404e3026a2313503086121d7855730504a221f6934f10584a221f5934f1012eaa3e433b6081a6d3a3220229e702ac464dc34d606934c81028e22a3795008119b682caf702c454d9138d35a28440199674d311c693b312033965029e8954456c0c000ac88564569dea0544e3022a2313364cc400950451f6bc9e4550098b0c2bc9a8854455b8c085412309b643cab951a885c455b8c0550440199674d31550440199774d312028ab3e2d38d33b544e3022a23133adc4e3022a231331028895e076956e730c400952452368a9e8a5c456c8c02029653e2d38d337de24550099b0c220156a3e2d38d33120165123564cef85c4e3026a23135848c81028c229f77d224558099b0c28aa6465809ab8c27d1a895c455c0c07dda8954455c0c0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39440 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39441 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39442 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] 7 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39443 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 5, 4, 1, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39444 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 5, 4, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39445 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 5, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39446 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 2, 3, 5, 4, 1, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39447 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 3, 5, 4, 1, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39448 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 3, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39449 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 3, 5, 4, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39450 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 3, 5, 4, 1, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39451 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 3, 5, 4, 1, 0, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39452 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 5, 4, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39453 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 5, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39454 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 4, 1, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39455 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39456 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 5, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39457 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 4, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39458 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39459 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39460 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39461 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39462 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39463 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39464 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39465 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x1d91a1228d8f1a05c02498391e11a1239e8d0c96021d9e83228d992185b51985c01985c1200d951f0d8f200d961985d5200da01f0d991c85a81c85a61c85a71e11af1d9e6a1c85b21b0d911a05d61985bf078d891985d3078d870c966e139f881815e81816551816611816191815fb0c966816922618166818162e1507550c9661139f95121e651815ed18165d18166018166e18161e0c96191816011816131786191692271506330c9660139f871487550c965d0c9655139f94121e64111616109e64109e650c96130f85970e1cda0d14ea0b1f940b1f950b1f870b1f880c96010c95fb0b1f930a00480986420986410985d1078e1e080dea078e260686ab05804804809d0305a50305a70305a80305a60305ab0305aa02004601058900058c),
      (9, 0x261e8d258d961a05c12611a5181622181602258da01a05d52391a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39466 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x1d91af1b0d891a05bf1e1e6a1b0d871a05d31985d6078d910305b21c85ab1c85aa27858c1d9e721c85b31b0d8e1a05d41985d4078d8e0305b3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39467 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39468 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0x2e0b122c87392c86c12b07422b074c2d85be2c873a2d85d22c86c22b073e2b07272a05ad2a05ac29063a28058e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39469 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39470 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39471 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39472 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x338cf2338cf3338cd0338ccb338cd3338cd4338cd6338cd5338ccc32911732911832912a32912032911e32912132910d32910e32912232911f329106329104329105338ca5338ca73e10fd3e10fe3291083291073d4c8b3c365c32d1be3d2d233c365a32b9a53b4f7235a61e3ae73e39956a38964e38964f37156d3617e63617e732b95b32b95c32b95a32b95235a62c32b94d32b94435a62b32b943342de6338cf0338cce338ccf329102329103329100338c8b338c74338c763290f73290f23290f33290ee3290ec3290ed338ca33290fa310cb4310cb7310cc4310caa310cac310cae310cb2310cab310cad310cc6310cbf310cbe310cbd310ca9310cb0310cb3300c05300c07300c02300c04300c06300bfe300c032f80972f80952f8096),
      (69, 0x3e39813e397e3e397f3fab32471107338c8d338c78338c793e11293e11243e1126338ca63e1125460c303e1123310ce4310cd8310cdd310ce1310cdb444c89453f36444c8a442d20442d21442d223e396e3e396a3e396c3e39933e39913e39923fab2f338c8c338c75338c773e11163e11103e11143e11333e11313e1132338ca43e1112310ce5310cd9310cde310ce6310cda310cdf310ce2431cd2431cd4432ff132b97c42b65b42ac5a4138b232b96832b97d32b97b32b96335a61f32b9624093993f9bd4342ddc35a060338cf1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39473 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x690c3568072b6705a16663716566c264e84b3ae6a8342dcc342dc8639d436295b23d4aa751ce9251ce4b51ce9151ce8951ce4851ce6951ce6851ce4551ce44342dca342dc7618b89609065342dd55ecb1c5fdb435ea7ff5d3dcb342dcd5ca8b95b160e5aa0b75928fa502ecd3f9bd95885e5431cd75714e2432ff2569fc13d270151b1e551b0e251b1e351b1d751b1b351b0da51b0cc51b10d51b10b3f9bd13f9bcf342dc95501454e828a5480e6538b7a538b79538b7b5389ed5389ee5389ec5190b950100c51906c5287d25190cd50100a4f80794f80754e80a34e80a24f80664e80a14d07ec4d07f74d07d94d07d74d07d64d07fc4d07fa4d07fb4d07f94d07db4d07da4c00704c006b4c006a4a06934b06884a069249068a480052480050),
      (96, 0x342ddb3428107119db724cfc6f93c6431cd6722d50722d51722d4c722d4b722d27722d8e722d8a7231067231013f9bd251ad8734280c6d88c46d88c56e89376e89016d887b6d887c720efc720f35720f36720f2f720f2e720efd720f76720f716d87c6720e76518f6c51cc8c51cc8b51ad2451ad2375c7436566e334280a76a88976a88834280975c742724e4134280b74684473452d39956c38965037156e3617e851acd251ac9051accf51acae51ac9a51ac7151ac6a7230aa7231887230a972318651ac9334281d34281e711b7470aedf6f93bb6d88c06e89316e8932518e87518e72518e846e89f26e8975518e7e518e79518e42518e416d87c2518e746cc5b56bd394342dd45a95ba59473151cd32594b4651cd0651cd05342dd36a0790),
      (26, 0x6663706566f1796522656726342dda34280f7119dc6567316f93c7639d4151ccbd51ccbb51ccb351cca051cc9d78dc7b78dc7a342dd834280d711b7077b4046f93ba5eca54724c94724e63724e5e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39474 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 1, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (67, 0x724cb7724cb5724e8e724e8b3fab363fbc797119bf7f4c207b974351ad5a51ad567231df7231dc3fab317231db711b5f7f2ac07b973d6e89f86e8978518f3f518f3b6d87c5518f284d088b4d08844d088375c744724e493fbc787e30de7230dd7230dc7d4c8873452e7d2d1e7d2d1f7c07107c07127c071151ad3451ad2d7a2cd87a2cd77230d07231bb7230cf7231b93fab2e7230ce7231b8711b6070aee07b973e6e89f36e8976518f0c518f037a0e8c7a0e8b6d87c3518efb4d088e4d08874d088d4d08864d0885)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39475 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39476 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 1, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x9407f59407f49407f39407f29407f19407d8920b4b920b4a920b494a068d4a068c4a068b93431e934320502f7051b1d6538b585010345190c993431f722d576d8879720f3c92098485a3aa85a35d85a3ab85a35c538b575010245190c891202591200e90205b90205291202d90205d90203490205a90205190205c8f97d8518f6b8e9f2d8e9f2f8d9f538d9f508e9f2e8d9f528c14fb8a396d8a39698a396b8bab30838c8a838c71838c738a11158a110f8a1113838ca28a1111810ce3810cd7810cdc810ce0888bec898b70888bd4878ac18638cb82b95982b95185a62782b94c842e06838cef838ccd8291018290ff838c89838c70838c728290f68290f08290f1838ca18290f9810cc3810cbc810cbb810ca8810caf810cb1800c01800bff),
      (85, 0x70ad3370ad2b5031ba5031b75031b65b150951af6f96973f431caf51b1b296973c538b7d538b5a5389f1538972708f0b708f015010b45010355190b85010b35190325190b0538b3c5010b25190215190a6431cae722d2e96973b6d88c36d887a720f04720f056d87c4720e7b940889940882920b71920b6d920b6c9209879209869209859406d76d86d670acd170acce70accd70acad70acac70ac995031875031858428375b1607502f304093c1431cd351b1b14093979588bd53893053892f708e86708e83708e82538b7c538b595389f05389ef538971708e7d708e7c708e775010aa5010265190b75010a95010255190af538b3b5010a85190205190a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39477 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 7 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7230cd7231b570aef26e8974518f024d088135a39035a39935a39d42b4d735a38d35a39635a39a35a38f35a39835a39c722d4a35a38c35a3956e8900720f2d720f7035a39435a39135a39335a3ba35a3bb35a3bc35a3bd6e8973518e78a6a35342b4fea6a354690c3435a3e935a3e442b4e442b4e335a3e635a3e1608fb735a3e835a3e351b1e251b0e135a3e5a581f14f80744e80a44d07d34c00695886d6528bd4920b70a406d7528beca38beea28bfca28bfba38beda28bfa9dc1e09b1fd27231d9a114169b1fc59e41db6f9fba9e41daa08e499e41dc6f9fb972310c9e41d89fbd679e41d99dc1e19cbf2a9b1fbf9a0c2f7231e47230e354818f9900a54c00768d9f3f8d9f438d9f3c8d9f408d9f3e8d9f428d9f3b9893de9781864e809f),
      (17, 0xaa0cc1aa0cc0aa0cc2810cbaa7c339a7c33aa9433b51ad557231daa828ff6e8977518f3a4d0880a7c3387230db7c071351ad2c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39478 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39479 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0986
