module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2511

private def images : List Nat := [
  0x11008551f69c4ed12012341b6aacaf0188254af14bdb500886652377a5730104c33a76aad310104a452376bcf30104a449f6ab4f11008a6523349df730050449b779575008c4652335a5f710088549f789db55080c23a76aa4f101844552376bd3301046442b77b57300082442af3b5730004033a6d2ad310104675a756ad31001336100e8184a000046453358cef0104895df55b4f10100c5522893ce350980242b33a6ef201ca6566919e362018ab4e2919df40104e342b2bb56930202451b7595f310106855b7795730089033ab69a56d230165522893ce32018eb4d3138d750104c55232bbce9201825523349df701142442ef3b6b39d5366100e8184a12900342ef2b6b370090b553338d6d0094023a713a6ad0100e855326ac673005095db479569008c465a755a62f00904551f769e3304d346100e8184aacec34b1c401a0b6101674d30aac670100c74d30aac670114244af13bdb5011c6856e91adb234a00232eb1a6afaa6777100c508d02380c55a68a44e30184465a747c52bb26757100c508d002882342f34d5af0284475a706d52701882552f34c5ed010c244af55b5f1201ccb4d3558cf1008c475a756ad310104685ab27b569009446523779d3303886122548ddab0088675a748a56d12a80342ef2b669bcd357100c508d0009002328f3c66b50ac023a713a6ad01a00232ab1a66f00940342af2b6690090033aad2ae7100044752706ad27acd366100e8184a000446523279d2b000c012a4d2be29001337100c508d020186122548beeb2014244af13bdb59d6376100a408ce008c4552f34c5ed0008244ab13bdabb4e356100a408cebce356100a408ce0008233ab14cd6d0088665a747c52b002336100a408ce000078b1440090f0000d8204a200ce0000f6a04b81804a46f25100c718480184454af14bead01002442af3b66b0104a451f769e33000403326b2a62f1008675ab06ae692004665a347a66bbd5f36a04b81804008c4442b35b6ef02882442ef3b6b3ace365100c7184800904652ee5ce27bce345100c718480118244af13beab03082342b34aeefb4e345100c71848008c4552f26be298d6765100c7184802044551f769e33100d044aeaa3da5b56715100c71848056715100c718480184465a755a62f2018244af13beab20142442ef3b6b30114233ad14cead9de345100c7184800082442af3b66b1224033aed2aeb101182342b34aeef046745100c718482014233ad14cead40a4033aed2aeb120182342b34aeef04e345100c718480008233a714aead000446526e5a627b46745100c7184800044551f269e29002325100c718480104a65a6eaa627,
  0x308eb4d3138d754da757100c508d01100ca5e335a4ef6008e342a895d631290023ad13cead0288244af13bdb53005075aac9a56561016a453279c6b14240332eb2a6af7009034ae8a35630100e64d3489c6b0100ca453279c6b6100eb4d3489c6b01186122548beeb056634b1c401a0b1008885aae9ada711808855b69acaf3004e65aaa8cd259da356100a408ce1100aa5df34c4ed008c454af06d5e9a5e336100a408ce1008885aae5cda79de356100a408ce052336100a408ce056336100a408ce0184465a355cd2f3080e85572bb4a9]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100440 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100441 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100442 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100443 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100444 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100445 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100446 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100447 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 8 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100448 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 4 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100449 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100450 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100451 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100452 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100453 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100454 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100455 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100456 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100457 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100458 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100459 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100460 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100461 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100462 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100463 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 8 158 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100464 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100465 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100466 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x110ee01008b4100ad90ea6491016aa1014100ea64d0f88b10ea64a0d00d30c0f5b0b8c5803b5180a82f309940c082d6d079b3d0682230580da04013a03b51702813c018022018021001a78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100467 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (38, 0xeaad80eaad90eaada2312742292762120fe05805f2085d01caadb1f168f1caac817b8ea19aaf31896dd1eb01d0f968a1d1aef1caac91b1ad006826b06826c06826706826d06826819aaf21a9b3619aaf412170818a0de17b8e9169af506826906826a068266150de714b8e813830f120e23)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100468 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x100ac4101686258d4f240000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100469 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x29788a289f9c2705cd26005c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100470 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x2bf88b2af889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100471 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100472 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x1008d8100aea3431ed333a31333a3230304f3030503030510f89c02f30442f30433209b93100ac3102982f369a2f369b2f369d3036a23036a42f369e3036a32f369c2e81032d8b242c00272c0028)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100473 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x110ee510091e100af8112d151016c91014924153330f891940689c3f823a0c0f5c0b8c5a3ed55d3d04e2099489082d6e079b3f3c04c83b023e3a049b39ef9038848c37803436003a354dc6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100474 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (75, 0x63cd806ae1444edd6439ed014953b54968c85d59a9695cfd684e0e684e3a684de848ca1b63cdc063cd906764e566d50e66d3e4653bef42a743649a7863cdc663cd956050aa4f704c62ccc262ccbc61e4f060646e5f16b85f14325eeffd544cbe5d5ac50c0f87584b0e5cdc8d4bbd5f5cdc8a5b84125a0465595ad30c2daa0b9b3a4f6cc35819935827cd544cc857997057990f56850d5303c25538e8544ced5303c4523db551ce3351ce2f5073ce4f6fd34ee6774de4184c6ecc4bbdb34a6521434d2f4963b047644546640848e3bb47644046691d454b1244e404434d2e42cab3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100475 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 4 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x6b83cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100476 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x6f16a96c9b2e6f0ad86e80396d002b6c8c4f2c0024)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100477 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x7ec02c39ecf27d45db695cfe684e1248c6fe7b196e66d3e37c92377b19747ac02b62ccc779998e79999a5f16f37864ac5b84117753e00b9b3976124e7518e05684ff523d3151ce3674720b4f6fd247644273c5f47246be44e401100b2010170c0b8c59079b3e70002f100b103430e6333a307100812f3699700026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100478 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100479 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (68, 0x984a565eecb55eecb39bcca69bcc9f984a635eecb45eecb2984a6f984a7a9a6ecb996368984a7c984a7e97dabe963d6195dae51b0ebd1b2cf9925a7f18998439e8980f96b11d19685ee9371b1adb3c03f65684d918cae318a79594c64d0f94221d1906930d5f925a8191840b9083678fd0aa8e4d958d030f8c997418bbff8bbbf0800df67f199c89304b89304d89304e89304c8a8fcf84304084304289304a8430418936a18936a088198b87923d8626c30f96e78598d6842a111b1ad383022c82022b811271800df57f1b30)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2511
