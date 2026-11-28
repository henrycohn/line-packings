module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0905

private def images : List Nat := [
  0x14e8e200c8835629d1840191072c51a3080321cb99ab25080473131a2040229f13b649011948cc6b71a4a200487d5a78d4801224f69e2a351440090e849a28a8803310eacc53ab8c02214c8c880122916bcea4808e8cea35b4d44080453e713b52023233a8d6e3494400914835e7652335100e30906ac902011cc545e022a3591da813c0454ab03b502a3d4400906849a06c902341d55945361006742ab4d1af8c902200cb4d2336100e309406a046855d3595f38d144020466488012a9179d2c9d2296100e3094caa66e20142342934c5840284672ab38b080408cea4e2f51008119928be8a20102332747c544030c24464fa28806184805606121b27956f8d64c2010232e2023269a8d6e348801228f69e2a32880122926be26a2040229938bdf38d1840204659802535f58cd244d6717100a119a61008a9d62f6a0134c5c4028466c6757b080408cb9d62f61008119609c5ec2010232e517d1840204658aae3008c54669008ce9aea56c1029b8c0231548a66023131a1dea14a345080433989040c2449b4795699c68c2014233984009148c9e7502514b0807184a12880332ae4ce2271804651519a6802322998d6e3300474d351ae063100254aad7c5327a0402299489db3ac1c811006589c601193a452b8d5336100a119c02004893da78a8c0129b59be292004684ead595e892040229f489da09a62c2014233a748bd4402046608c022a51abd2c11804752714ada9ace2c20142338c201152ac5ed40004645331adc61100664ea98bd4d9d5f04088032c4a200cc9d5317be558a88061848118046522f4cd62019cb9d1316104c3008aa49f148880332354be4a7cab051008119937d60a2010233054610067416998a8a200cc74d318808aa3e476a0426100674eab4c44a200cc8d66978984019d582d33128803326eaa633011517d0ed4085561804521f198a6c3008a451f17d6481008662a327d102010cc546af920402198a8ceb0408043314f03e481008662a223008aa4df14b0138bd4402046608c022a9193d2c12880332334be825100664dc98d1f0ac944030c240a6c3008a43e913080454aaf6c10093e2a2018612051618045225479880122556be2a110067566b4c58c011538d0ef40a54408045322779902011548bdb2118045522f4cd82019938d12f510c012215935ea208c0232938a56e0008a8be476a0519d5ea2010233232abd440204663e3592880408cc,
  0x2a4d6e30208230155cdc61308880271a30c25110e9808a7c6834b0d30118f8d469598159c5c6128886c40463eb31a566056716184a221c2a466c301c822a20229f590d2c33c04542b21a58634ead5081071126abdaa1025022591a204023a6a3c9ea20048855a703e33a2886121af20048955a78a8d2ab502041c451ab3510027410da900244a2d79d46ac944009d0434d592880131c881a55820407308a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36200 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36201 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36202 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x64abcc3274201430880b201502c9ce428610e1236f8091b7c848dbe82057f40c0b180594130180a7c1e17780c0af50593f70180a341236a006028c00047b01026fc0412aa000964)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36203 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36204 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36205 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (55, 0x118a76894386e480dcd2314e4918a7408c5376441b582105e50f0c3607861b23c30d6200f350f84a106866c23c30d71a19af0d0cd90001b3a3b15df1c894c8e44a7072253c342df10593988c8b6ec604e22362db91813880d8b6e8645b8c342dee1916e20c09c5c1817460b27ea1701738246d240c05cc0601e50605d103025145a1fbe2a00da14854d06c2ee0361774260bb612080688c9e1842201a0c0baa0f140a8740bc81e17541b0bb6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36206 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x3faaba00033fcf862d27c316631105b8003400f611b8795f8e3b31a09d98d08001a0219292d0c9cca19161342c8052623dc5322c3219161cc127f5c6239820c9ef31506bdc3c4fb67502fe0785d99506bc4c4960e61060e048da79b015c40011f00409ce0104b780025d4c8bfc4164028311ee01918aa4c8c7d8093f8f311cbf1cd5b7ce295da6e309f04afd319194fcc8cbf86229102a0d6c9892c00c20c1a091b483603051b01980081f90020cf13509a78b43f545401a2690a890b2c29058e2acc4495e6462aa3231f699d253cc4477264669b3232a019197f4c4444e6105712f050400833c808269c5d0c202d094c88c9c00464dfe59291d2c948d0788124b2523859291b2b92c68787e0ca835bc1e27d70e817303c2e98a61b9a1d028c00054514024e89c142e4c0a16),
      (7, 0x20d7a28887fac193c0d41af44a05ddb8f27eac000cfe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36207 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36208 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 3 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (66, 0x80d0344046fa0c9de524a0d1121069e8e4d980006c09fd55a0001b048c5a5f462cd41888304001b064e0c723b302c1d98d24ecc694000d840b2013988f72c127f1062398639ab701c52b7d1674c4095fa33232a69919824c4522e541b46312584a24204412368c6c060d36033200835e4d4273a2d0fca15006c8a42a302c71526224b633a4a71888ef4c8cd4464654e32330518888acd80c1c020d7a0209ce0084ab10c2bbe2327032c948f0788138ae4b161e1f892a0da48789fa83a05ce0f0ba3428e1b8740a349c14584c0a2b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36209 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (56, 0x57969a2d9293c88746e441b5a2105e61117f6c887fb2193c0941b28c205e754f27ebcb416d859b3532c4cd755e80d2ac4bcd550bbf05980642c8060a43ee15334cf299a708127f1ca43a1b54abdc9c52be4dc6150095fa55334eea99a7c9485882971b5b5225bc184199012368e61066051034c1784825402dfc9e17891687e9a70044cd21510951b5a4d0b6e0982ee0b4253823218f1190c6a6479a92e36b85922670e80f283c2e952a36b0500b75)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36210 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36211 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (60, 0x5899b32cd8161a4bf1cd54d98691fab348fd79a237a2b1336459b1a62c4cd9566c694b3634956220e2cd8d0966c682ac40696509b6a651be92a7fac953fd95f09c1a54e8dd781ab0bb30d65c94ddb3e14356261b276634c3b33533284ec19a949ebc0db55d986cae4a7406861b23433661a19b28d0cd74001b40ca13b75c94ed13028b932d034c25e8a4aafedaf84f1d93069ec78344623bb73097a2588f3aac26518600f482f84f19585a68bc0dd95d986c2c4cd797661aeb929c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36212 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 5 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (25, 0x34301a0006cf35cbc45ae5e1e6220740006cf93831e0685d900b21a819174b82c8e68645d3a342ec719174e18887c05c05fc020d8a0209d10084ab8b252f01e202c2b92c40787dc83a053e4e0a30)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36213 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36214 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36215 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 5, 0, 5, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (27, 0x3ad6149c6bfc4eb6019749d32b8d6135be6110e363ed71b15538d8fb1c6c552e769c273b4cf390c261c86134e3587371ac32384dbe1be610edc292d6e1579b68a475b45236da291c6c1380360863db03ff6d81f98)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36216 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 6, 5, 0, 5, 0, 5, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0x1626034f855687c2aba3d8bc3deab350f3316678974e2c4bb1dc6cc14e3654e71b2feb8d9501b87794dc3c0d6e1e04ba4eaf1c6cc12e3654d71b2fe38d94fdced3e4e769dd7218513a4e991b87bccb133617896e22c4b7b9de57f4b12ec8759c54bace2add6804eeb402875a0183a4e999d68052b12df175a015370e651b87420da29786d148f368a469b04e06d826ff6c10c6b607fe5d817b2d82786)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36217 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 6, 5, 0, 5, 0, 5, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36218 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 0, 5, 0, 5, 5, 5, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36219 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 5, 0, 5, 0, 5, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x7b1788bd5697de662d2f12e9d71b35138d9a6df8bf46fc5fa67e2fd2b90c285e25b8cf12e977f24a73f9253df87f10fc3f8f7e1fc7390c265f87f5cf12dbb709b7cbe89621f44b16fa258d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36220 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 0, 5, 0, 5, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36221 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 0, 5, 5, 5, 5, 2, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36222 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 5, 5, 5, 5, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36223 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36224 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 0, 5, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36225 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 0, 5, 5, 5, 5, 2, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36226 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 7, 6, 0, 5, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (37, 0x11656e08b2b6fc515ee5c8614f0d2db9891d31444c27e2261510f100b8696dd40086a20a496d0524af829ee5c14f702127dc2e43097829ee2c009cc6004e730a4b0982a5804252de20e748d054b078013f54009fba064fb700282681901640c813a0640930327ea8193ebb68899db441d5002815)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36227 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 7, 6, 0, 5, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36228 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 6, 0, 5, 5, 5, 5, 2, 1] 6 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0x12d1b46968d6cca86d6e3c179d2d1af18e85d1c742bd65a35ef1d0b18968da4cb46b7a5436b91e0bcf9405914742eaa4e273b27134f928bc4c8833963a128b1b0d8a8d86bd46c33ca361af31b0cf1908b7f4782f123612df1d0ba28d84aac6428c2321459190a17)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36229 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 6, 0, 5, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36230 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 0, 5, 5, 5, 5, 2, 1] 8 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36231 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 5, 5, 2, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36232 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36233 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 5, 2, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36234 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 2, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36235 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36236 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1] 6 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36237 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36238 : ∃ w, groupOk (mkPar 11 4) tab11 300 [] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0905
