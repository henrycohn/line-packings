module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0597

private def images : List Nat := [
  0x38cb8b00448c0451848945ed000881198e82c0451848835d3332420122953d40220467424d440cd9380458d4241006835d300904019cb644403494483989008ca221d0935b27ae0640804011461224f8340241006835cb3bdb1928a81006f4c24c2acc0308104488a7b4c01308a449f1719820126b4c44604592229e93080e4408a934460399222a293004c2291093dc241804829927100c5484889dcc9808958cf18b24920142338091c5ec3a8800101053ccc48c0402991339231008e331528a4488008a69df27198201229548023111072e6d709060124a6440d3ba0a1a480009060120a63c403208a64e2f100c82299193c0a2184864e2f118087488c8acc203a0822a4d028861219193e4883d42698043080c7408892c460220e2326b7c9a78a8a8100440214c33a7111008548cc8bc08111503366f9ba2d40966010023308a72213041a77a8a81020e9b50259804019c400a085340e8b502598040184a2310e944f26c5ea2a0403c1af928a8100735c52e2b4c03c9e98b0aa1016e9a4808184c1c52f930ab3014c2464e0192364640225e71ad8e9008989c6b030903395348d4813250019e563a4920206128c89004a695f160091509c6448ce8080492d897a251509a6011b09bd02598041cd698b8ad300cc7080482d33310137304a8a62c924807184a331c20120954c727a62c3a880310107304a9a5c6810029214d8b24a201c61220e32e6c011238204f9280461c0e908cb8a4ad9100f5404869e4403e0a121a7121c60120a648cc708049ad318b269201c61280a1388c44a2763a69202061280403d50121a7510116484879c040458a121e76100e9284889ccc708048a5526bcf0928692000461848829d35100f9404869ccc708049a551610119284879dc404d8a12227610115484879d8671002821528b26a201c61224f3b60a1a4807c4ed928692026f3b60a1a48003ced828692004e8100692d89008cc22a0893c0452046931d1838c89300458d0a1464c011c7129060124c74448818049298f5100c9404879d44039921222763a6a20206120040398a122270100c5404879c0e3220c011630322a201c6120460410e2326b308136388882c440410a3324f,
  0x9808e3098a441c0240c2629129008e3098a44000240c26290f0008e3098a4408061848829f3201861220a74c48710069b571121c401a2b649840424f32d2301142331e98cde91ce2c3a8807a471930ea2018404951339238a46b9b8ec201440424f331236100a944ce48c40238d05224d9c4ed7a8692022f3b64a1a4807b4f092869201cc9a88081848849af40966011d03224c0116364a2a201c61221369dea2a0401008c3394884c803204a7325101191509c6448c02284863a13509060124c745109bd42698047426d4096601102019d022a4d74e2d4096601080138cc42a51100d2411cc5466e82d864080493a0b619020100022046531d1008ca2218e84cc204e08229ed01852639105944604dcc22a29308104288c93e024100672d92308137208a835b092dc640804118107308a9a60022046531d311012530ce8a5402204663a1333242011e95404e980cb69531011461220f6cd424100683db300904019cd5c5919808958cef]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23880 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 1, 0, 0, 3, 5, 4, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23881 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23882 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x149c30101be0526f00406f0149bb0101ba002744004e98009d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23883 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x138f0e4f0e746e03e1316b21983ac189794622cf11d8551783d02d5a8c96b9a09c70d148d84271c384a36008f16d11e2d8271e284e3c18dc07a1983b8189798931ff91d85320e27a45c3ac860f690710f0fa9343f0b98312eb06d6db0fa0dc1f2f382608c07494a0dadb2150ea8312e805d2a80dadb01304682217a03711c0fa9360dc50c1787c0272a504e5483b18f07631d0ec63b1d8c7a3c18607631b8ec6381d8c7c3b18e4701d78dc07b1a0ee2330750312f20c459d07a7082f079c5abc78ac91a138cee2918d84e33c09463411e2a423c544400330625d50dadb40f3b743e5e784c1170e92c41b5b542a1f08625cf0ba5880f3b981e77285484d098232110bcc1b88d83c76006e2840bc3dc1395181f1a3),
      (82, 0x783450ec6c71d8d903b1b24783048ec6c31d8d883b1b2c763630ec6ca1d8d8a591e9cb23d31647a32c8f48271e884e3d009c7a1138f54271ea04e3d489c7ab138f4a271e8c4e3d21647a52c8f44591ea84e3d39647a8138f4c3313b0ac2f28dc07d1789ea5617905e2798cc4ee2b0bd03701fc5e27b8cc4ed2b0bce3701f85e27b1585e61789e855107ca603c9440721a0ebe330760312ee8c459f0c4bb62f07a45abc70625d9188b382f0798312ef8cc1da0c4bc2311684312f00bc1eb262d8c330764312ef0c45a00c4bb82f07a85ab508625da138f1a271e2c4e3c609c78e138f0c271e104e3c289c78f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23884 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23885 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (77, 0xd075e462ed48c5da514b81229704452e068a5c1506011a0c02244b3a689676912cec9316c5435c5c85b8610602c20c05716ad446b66ec98b58a02eff3bb0a82d5a90cab989fe6cf3ed8a4776148f6e611ce9ff39d40805bc14eec301cea023cdebc776168bab741957371a0ee0759c98d86af0b57902d91d62d604cb64771cea3139d4666eb3f4d897b1c29333759fc6c4bdcbac5996c8dc359c426b3880d0b660b56a532ae6467695cced1417da3d2fb5425f7814bab74995738310f262d5e44b64761807fc16b028601fecb647797da3c2fb5405f7810bac5a16c8dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23886 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 6 11 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (40, 0x512faeb046f544beca897d85304a8a25f5944beaa94bce579322ac735d548b0aa9d6b5452c6a6094d2844b2508975297649a21dd44c32a814a24f136a5f72053a9a42688784c93221d252d2795225b2b64a11661d25992845a05484c49e5b890c65c0a4d10080dc47133c02036c00547000a8d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23887 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x688f72655db9aa0fc3640836a8132d32689ac4493447e23611e4be18e57c30134c9a3688fca5b3459aa0fbb54098699348d11ee9a23f30ec69e1d8d383b1a757c31e2f86031d8d4a3b1a8c763522f861c2c8f06591e287639c8ec7385f0c743b1cec7639e8ec73c2c8e94591d38b23a68bca0c5d9016bb20d59e9fb2f863d5f0c76be18105e52db2a68f1794acbb2035953572ec8382b256ebe18757c30d8bca5d1794b8cc5f305e52c32a6d01794aec8c4958d875b1313d5a04ec2f296896bb80bca5511e2eac308e56f8be8ec6171d8c2a3b18587630c30404c159b142f282d764060acd8e5d906c2b36357c31c2f86375f0c02bd07dc5e52c8acd491794a8bb2038566a60acd4b5ce288b7c61d6806e2c80c3),
      (15, 0xd11f857c31f2f86056e980ad11f91c4baeaf861e708010de2b29ba6043447b84180a4da59b99536c34c9a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23888 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23889 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23890 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x2c8e9f080f2c62a5f3c0e51781c8ef61a31eb26a0c51692b25982d5c90ac965bc0e4f781c85005cd8665243318576630b23145acac9680cca467ac9a03145a8ac9670b56712b259e2d5a20ac966c112a6138ed6271da84e3b616476b83021e4c5a4c665223d64d279d25e3145a0ac9690b568a2b25a3044a92058903ac276199497005dc866523b3189566312e564b4dff8ba9071cc1f967aec8efc7e59a3ac27a0c598c1b5ae47e59cbf02de06e3ba0dc8ddf78a18ec61a1d8c32c101685ab8e8c54bd781ca8f039247630e0ec61b1d8c3a3b1879f00378d06f57b0d44f59359e74960c51672b25942d5c98ac964bc0e4c7761c43f2cedd91e00fcb327584fee9961036b5a8fcb377303a20dc771c990db9313c),
      (24, 0x1d8d403b1a7c783468ec6a61d8d4e3b1aa4763541647872c8f08591e14b23c796478c2c8f1c591e18b23c696478b1d8e750a1a087639f0ec73f2c8e98591d2cb23a8964750)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23891 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23892 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (75, 0xf038ede026b460023462ebc2d5c95e071d3c04d4418033202f5598c2b33185886b6fc2d59c85ab44a0c053869f6cac31021adc0c6a9f016ad170d3ef62c4deb3189466312d1e07e23a0624589be8981bd1626f22c4dcc35b8902b430ac31161adc5c6a9f18984f45d5b6e1a7e30b571e781c7af01362300110d06f486b723159aec5ab93bc0e377809a11303762c4ddc589b886b73005685d58621435b9e8abef51309e4bac28c34fcf88825f1104c622098435b83869f82cc624e1cd62c35b8d869f910d6e4de071a4441297809970e6b121add1434fd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23893 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 6 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x3ac529950a572a14b158870a897d1512fa0a541b95886f4a58e694b1caa540b144c31c34fc493b1f10d3f2e4b87c4970fc91813323027400123800246)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23894 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23895 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xaa00ff5213b6a427753c716a68dd74d1bb29a3745346eda68ddd4d1ba69a377d346eaa68e9f4d1d429a3a5d34751a68e994f1e4a9a3a6d3474ea68e953b78048653010ca612194bf3b7808225a6044b4e089695455bae8ab76844fc6089f90113f128ab745156e9a8294411512c22a2684544909929413252e9e340534661a68cc54d197a9a331d34664a68cbf4d19969a33052c603a58c094b180696302d2c6029dbc6c112d2c225a6d2479aa2add5455bb0227e2844fc7089f87455b9a8ab73d19316a2adc411512a8ab7204544ca3262f464c568ab7184c949a191bf4323825a5f9cb4bf49697eb405ce680b9bd017389f136b3c69da76f1cce5a12991131378366694ac4c88999811532e21da5a5394b4a73),
      (12, 0xae07915c0f26b81e55683b4ad076b5813d2b027b5604f7ab0bcd56179eac2f455007e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23896 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x2c4002d88002aa00f9640e743a08a07410f0e82316200383a08f5880080e82701d04a03a09dd803afaa00df5401d2a803d57c07b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23897 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 1, 0, 0, 3, 5, 4, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23898 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 0, 3, 5, 4, 1] 7 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x2d007659800f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23899 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 3, 5, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23900 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 1, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23901 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23902 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23903 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 1, 0, 0, 3, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23904 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 0, 3, 5, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23905 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 0, 0, 3, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23906 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 1, 0, 0, 3, 5, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23907 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 3, 5, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23908 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23909 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23910 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23911 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 2, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23912 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23913 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 3, 5, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23914 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 2, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23915 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 2, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23916 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 2, 0, 0, 3, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0xb806e7700e46e415b5c82aab9047f700e4adc10adb311bb662396cc476d5887dab116)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23917 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 3, 5, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23918 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 2, 0, 0, 3, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23919 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 0, 3, 5, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0597
