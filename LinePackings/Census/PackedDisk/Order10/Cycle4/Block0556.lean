module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0556

private def images : List Nat := [
  0x3c9b17a840224ef6c64a100893c1af92840224c014d847c5491c52f930c02280614dd0695693004e61251524c01458493d496008e30a5042c0813e50595a733a020113362848680d05cdc401a0a120af93102540c09b08e9180d839235940c988ce2ae087009030a4d42cf14b5f2009458094e3026923186710029c10a61a0400a6f4280c7115219e285090401a71730126115019de88080d921477954c9808e1a60633a620113162906828409b88c71a04009b242806710026c10a01a04009af42804518486ce0e12246011f1531ed51e33011237005361227525b251df101123819c81026c228403410493d4d8090e3024a2317368d31011c7019c81022c2280a8808c1a5c67809040a4c32de2428809c0cc3c94d7c00241540241029b8cd300517324a2257370d31011879808e40a0c32e0023902930cb5009040a4e3357270d31011878c9834bc0451c1060d2f01147941834bc0451dd260d3101147331c201232520d0710026c90a12204019737304a918044c58e04982338ab82012888cc2adc8332620122f52202428809b8cc34264009af42980241c69a84833222011f252050580ce4cd8433a64009b04284e990064c58a1224e3022a23048818047c94c6cd477c40448e00239029accd0114c30a7043942430809c0ce0090a2022e332127808a1a5868cd634bc0461c04538c29b510041e0228696181158d2f0118748df38b08032d237c64c200cb1200d819d35964d51df101123941e02286961a6b70d3101187945834bc0451e3360d2f0114748e517b08032d2392e2e200cd48e0f9308032c8092a0f48ced89e6d7a880121e78b64a20048834c81026e228480454474d8754a2023069718809414f48ced48e2b9b880334805424f48ced7ca202286961a0b70d33011878c94023069719d360d31011471400f4119251ced945ea100893b60f92840224699be2c3008a0124c544e34ba0d138c09288900a0c339654cc6f62633019658b80d309524162d138c0928899b44e3020a2240c708d02ae488380d309524166e034c25410503224548677a00d138c08288900e2b4b880335e39262c200cb80e497b08032dd00204664d650126a83ce34b003825ec200cb,
  0x114e309b244048710068c98a33a681022c22804620465cdd0121c401a7162804520468cd8e0118811a6b74048838c09288c121ea2027033048828809b8cc0115040a4c33804641029acce0289093d233b67160d2f01147999c4009b0428f05366e0090530053611f14acf1535f2009053bd4d9c002414127915019da81c9e98b08032d8404dc982c679900f8a58b19d840466972c679100f8a58b19c0b70d3101187045834bc0451daf3c24a200487c4ed92880121067a8409c08c70053612274ac4a918048a58e819a81026e22802438c08288c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22240 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 1, 0, 1, 0, 0, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22241 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 5, 4, 1] 7 94 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (91, 0x5a00acb401616001b1b09803613786c26f8d84e41b09ca3404b06c26b95d27c2a2e38545c6c82b8c90571a2a2e32415c6c82b8e0f927c1b1ca436394c6c71e144e3c289ca65139486c7160d8e48289c585304b0a226b9444e52889be511390a226f1444c02780364d00b09a01592801e1c02444813289071991800f23001244046c7878a90d76b20ae1c2148e882b878f92781e1e2c313c88766ae8e094f1b1c52342570661680c4560178aae2d0428540778a80ee140e18261ae04c35c8943c010a444214890460e685d21810a44610485c3c1b38703c00d24321948642491185d2170a86ce1248902491104121807039a0dc9241590b82002903001a051a04060370030e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22242 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22243 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22244 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 2, 0, 0, 0, 0, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (74, 0x11c5f09a0fbf340aca8004591a61e9f168d1db6f03b6ddcd07df1a1b84341f847a2730ee4e6229a2e3436f68968b8e812221c16642812a8230f4d07dc1b47ae36873c6815910008aa0010d3f97c27c5a30f8b398edb843436fe686ddcd07db9b47af3436f0683ee4da3d89c40d53d139e7814a8ee4e79d00d5398a546e59ccd07dd9c4244372d186e5a34d07da1b47b0318f5c631ec0c63d898c7af35012a3b3ee0767df8ecfb41d9f723b3eec767e10ecfb71d9f7c683ec8cd87a19411532822c650434762b218c39e1d8aca600598bf87a17711e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22245 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 2, 0, 0, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22246 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 0, 0, 5, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (53, 0x29c68852899a800490f8b981a1b8f529c72a5134d4a71b2944ce4002648004acdcb9826ce304d898a8004a946344264e30509c6ca138e53271726c4c13282486504a8ca095a844cd4c898aa11338ca0992844d34c89829d005d3a00a2740164e802a9f001932673a64ce44e803a9b130d000998cc2c54c880a330b25321ffa5c0174b802a9700592e00a2440ef4881dc95c37d260032440fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22247 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (19, 0x9b339d36202aa02c54d99c89b0ffd501649941334c898697007556077aac0ee5581f89933955607a26c401540594330b2932200a440f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22248 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 0, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22249 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 0, 0, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22250 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 0, 0, 0, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22251 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 3, 2, 0, 0, 0, 0, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x3d1388e88e85b2537229a601db6f4e78fe912d15b96b8f5b21aad72d78f44e0b8df8b6b96b28a6b1876dc4225a193a0482e109d5c213ca1409841186e8230e97676f2ccfe36f1e52dd5a459159036d7c86c94d6d929a5ae5ae3502dd691d36d0043876dc10edb8c6726263b6df476dc00edb8a5d9dc0b33f819b267accf2866c9a2caa7b9954f7aecedf599fc4b33ca9915b9b1d18e63a318b643516c8692cceaa38818e7a271cf02943171d15f81be7a270cf0294b0f1df5c2ce0b33f6170b37ad90d6600400bf09fd70b41ae16855e2db4bb3b75667f0ae1682599e52b85a116c869ad90d1599d52b407bc767e00ecfc71d9f863b3ed4767de0ecfc5599fbeb14a95629519771795764365fc3dcbb88fab7142),
      (15, 0x8e2f6d667ecb96ba86c94e0d23a7876dbb2ccfd666c99ceaa951667ebb96ba963a320b6435d66753364a74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22252 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 3, 2, 0, 0, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22253 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 2, 0, 0, 0, 0, 5, 4, 1] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (35, 0xfe19a9f8334be861f7c9630ee24d59b269bb89367b908ec7333d8e8c6ad90d97b902eee3a21e85963ccb0b771270b85c4d6c86c3b8e89789274ee24dd42727284e4032825aa11349422702844db5089c4ed2485dc49cbb490850881ca110212e0098b4102)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22254 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x3d137b0d5dc9b2523c2d89385b1290b625616c4b42d8978125a6d72cf4f44dcba23bf6b96688a6b1476dc4a25a183a048ee109d9c213d21409941188082311504870acc78f6f0ed6dd5a4e1166336d6b96c948cd92911ae59cb502de598ea2d0043c76dc18edb8d83b0c63b6df876dc08edb8b83afa2b31e319b2682cc76a66c9a4caa7c1954f8c1d7d0598f1cb31db1cb497b1d16a63a2d1024b3a049692cc7503881887a26f9c2294b171cc5f81bc7a26f0f0295b0f1dd5c2ce4b31e1970b38c092cf6003f0bf09e970b44ae168b5e2db70541b9663c6ae1688598ed6b85a2a04966c092d1598e9eb4014c767e08ecfc81d9f883b3ed8767de8ecfc6598f16b14a996295240717561e46e5fc3e0bb8902b7143),
      (15, 0x8e2f55663c3c357366c9490b31d3216c2b2cc78485b0af0b6161663c2c2d85963a2d7024b41663a5b64a4b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22255 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22256 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 4, 1] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x7b8796ee1cf970b92bb86a95c2e49024b2ddc39fa84e3a770d50a1393d427211941315089a9211bd24237ac7c6a21db7263b6e459b26b4526bb72d258c7459e049652e17275c2e4d024b254271a284e37509c986504a542265a844d0770c38ee186ddc30ebb861e8e00deb85c79dc3503b861a5c2e3ac752f98ea5ebb873a8d00b4a138ed4271ebb869f509ca2ee18654272a284e47509c926504bcca0982844d65089b0d72cecf44dc3a23c06b96648a6b1076dcc225a173a048ce109fd0a04ea08c424121bcdb5ad6312c235cb370703a23b6e8a2cc7c0edb9e8931cd147dea24c72afc0dd3d13767814b1878ee2fc2795e30a30540b0767ea0ecfcb1d9f9f11c86cbf87e44713c4b803297008d2e01143f0e2),
      (9, 0x29c68d8f8d19251a0a46baf3b86a666c9a8ee1a9d8e8b4c092cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22257 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 2, 0, 0, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22258 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 2, 0, 0, 0, 0, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0xc732fa544b3bb892663a99cee39f5e24713b8925509ca0a1391a544ad19412e5089aaa113854226d2844dd5089c697007252016ca402e94805097002a4e57fbb89275099d2a1103d422048b4103)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22259 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 0, 0, 0, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22260 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22261 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 0, 0, 0, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x2641844c8307990615320bd2641814c82ef9780c12f014a6416f14c11a9780952f00fa5a1d54c82f39905dd320b74a609a4b43a62780244f006a601574c02a498057b3007b660122cc01e597841b2f07ba600e894c1199782fd2f053a5a1f093c011)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22262 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 4, 2, 0, 0, 0, 0, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (38, 0x2800521dcb05a11d5b3d1436740741dcb043b9da08a1554ee580ce40b19b8a7e603a90762b3ce80e73b9606773b3d142aa1dcb003f96db3714b8a27209fcfd2298278511370762b45000a53b95153e3b367a287ce80e93b9512733ab5142ab1dca879c81793715026a7420ec566)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22263 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 2, 0, 0, 0, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22264 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 0, 0, 5, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22265 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 5, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22266 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22267 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22268 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22269 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22270 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22271 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 1, 0, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22272 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22273 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 1, 0, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22274 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 1, 0, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22275 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 1, 0, 0, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22276 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22277 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 0, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22278 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 1, 0, 0, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22279 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 5, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0556
