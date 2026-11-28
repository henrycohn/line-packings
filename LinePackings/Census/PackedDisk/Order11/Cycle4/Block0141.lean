module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0141

private def images : List Nat := [
  0x201c2540d2436a40304a71a4885542a0092440cd7a84c4488079a1440a403514e232224028a34a2f2b6354bcec91542000866384a4ce34010545198f8a6602098a33a334d480619ca14112ad22f48d932acc0011424519033a6812a12201a67520243aa402ccc9004a44080699d2008c46411253ea810292229af3c6420560442da77980483942921b500904538d4646738bd23654ab302357a46c995660004801a4a7119110090430d572e66009d0512ac4cc403290e251919808c11a8a921f1008124114d79e20102502216d3bd80a08ca2490f8800c11944921f101142431d2342b28a5e7650aa100d090055730895900c548c27a214122403514e232203388c40a2a956347a46c995660300e228c28a25540a0a9180c23ab0139123014465406900507308958050520c0611d30090a8180c23a600308a309e884c4805244535e78c66f48d952acc020150708c99368e8540491942435420518644e25780c2711109d56d2014e608c98564250288231f13ce344bcec915420466979d942a840011c233154446640394c30a289540a90088140cd7822979d922a840010546215389de02098e42ab33c4117a46c9956600000120805998f7d60d3aa4540812ab9a7540a8101f59b4ea81502000041198a921f1008c443994546707d5a7548a8102b2734ea81502028806490271a153080c7209154ab37d5a7540a81008050914640ce9d60f69d522a040510126184f442a02014c309e884c0f934ea8150200082351d34adb0010c2a4a2d5a5e2410128556f3b440339845263591840249107b57511804a322f4ae62200d45492f6c0045504c341d348912a814473227839933004545140232825221279e8a2024c8bce349002430ce8ceab011541490e834e27181484d2b2b6802284c341d3482ac24dc938d70800482198fa4d6640814849ed2acc810250abda558986051d38a4ab130c09522f49572122808198e5963479db352040246af3b66a408040204692a857c582200cc551317ca3348d75734c0238d09a0022aa8c4cd636d20f300899ac6dac1e60118a202548bce34b1d4898022a24a92880851ed38d205101093da71a5802284e34a15488803310a9c5f511006522517b6a600904732919ac50449c031575600c24388c5ce348cd235d1cd30080119c8229b2ac4002284c341d3482691ae2e69804000482198f8cd623008c83a695d4460118e9c52ba88c0232917a573,
  0x15749a7540a810004119c854592a8000228c26a1d1510109184d43a8c20152309e88500462854941e74a0403408c5ba741410ea900b33242301cc22170aca4fa34ea81502041f469d522a0407c68d3aa45408157c9a7540a8101d5934ea81502008c0648885ba900100a8184d43a4292910201a6752a98bcec9154201840a388c5cd31532802205233e2230248229b47c446041c442e4da018433942822551180ea110b836428215230184754440494643e0dad13179d922a840122402560e32db24c5e7650aa101cc342a0115125518674c022a20a34a00155cc2256292006a29c46450e34a001155460a1201a886114f438d0a80455498e40ab0018ab9b00e3118814552ab9029d4062ae2c030ce980454414201a4a8228f2b4403490e851a55c53379d942a840100c854254795b0409d5018ab9b00813a003157360004509cc944e9100928291569de6101d0231754cc46022045364fa45f448d932acc0755868100812a622010a341f26d413619c40204a88046611d49452b11010419cdaae6f945a7550a8102b37b4ea815020520f69d522a040955ed3aa0540810abda7548a8100107b4ea9150203eb169d522a0409d5ed3aa05408007c5a7548a8100137b4ea815020428f69d522a0407d22d3aa454081593da7540a8100127b4ea81502000826190a9d22fabe2d3aa454080020948331f48cc007b4ea8150202052012b07196d740d2a80454354404848a31c65c6b17a46c995660009411a4a821af750d0980454354071a13008a86aa0e156403156964106954022a9ec00a003490c229e0209cc41a705d61213a80315696100c30a8e94169201823515243e200280440a066bc0013a003156963a0c3488040955ab9868100812a74730d02010254c0e61a040204a98082531149c4ef0081241a0f6956002848201a67454260094448cf8c64979d942a8400188253a12436a402992409c6855338ac6ea95a60180e12184a2a331010672893646ac5500440a467c402240ca4564d7ce2979d942a840]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5640 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (64, 0x1aa2180c9571060ab783055ba17a6b28b100505880760f3807079c0283ce0181e70100f3803079c0083ce00856704e2b3829159c1403ce0241e70082b382610918988cb99c465cee232e7814c11f88cb9744f0ca6232e6b12c32a88cb9b04246100f37a206953207c9db43e4ed81f276e0f93b483cde843e4ed00903860481c38240e143a04ea1d02780e813c87409ec3467681843960c0e93858446c2c247c152b6909135a03ce02c2056dc0f380a068d440280b2c1207260702c6028a5d00c49500624b0010b89)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5641 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5642 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] 5 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x35408022aebf11575fc8456c24163b31f958a8f0b5207456343a2b1b1d14478dc2afc72213a39109f1c88520dc2ae86e1578370abd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5643 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5644 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (30, 0xa4583c1f27900f93c887c9e483e4f281f27950f93cb07c9e283e4f161f278c29161b11c43649a3a344d438e25a57a94073283e4f761f27bc0f93de87c9f243e4f944f253123891a11c44309a3a464b3db82499d791c49488e246647110b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5645 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] 7 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x745042370ac42d0d64160a400ae1716540b98)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5646 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] 7 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x1842e30bc14f45c0ce8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5647 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 0, 0, 2, 1, 1, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5648 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 2, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5649 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5650 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5651 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5652 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5653 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5654 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5655 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5656 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5657 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5658 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5659 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5660 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5661 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5662 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5663 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5664 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1, 0, 0, 2, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5665 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 1, 0, 0, 2, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5666 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5667 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 0, 2, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5668 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5669 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x6a14e4340fd09983a0cc80128620190)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5670 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0xfc3f447e1fa33f0fd21f07c88f43f2c741f9d3c80759dc2f80e83f3e741fa0390f909c44cc4e2262471132d360fca1b82cc4d83f2a681f9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5671 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x80910b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5672 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5673 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x78319c3a497adde59a0ed4dbb75ad20ba49981cc6386d325de6cb8c6b4c977dc8b074c91c875092fd388259dc00ad483024f64a660b317d75928542c9320d4840de378bb6da64bcedd67f36d89b0b657cf9ae5080d526f06992f33401aada00dfe8807e6418128b38be4198e3409c800e65a5c6a42064d92c3cac706634583732201fa98a01b083025f618a19b0403997c9fb6b80e6b5992f0af20569664bc6af49485dc04aad946e5188674af49494840dea3d40b97053fc9081675992f72cc97b56cd900b459035992f62bda3955ed38eaf6908580a7babda4e55a2e6aab07c25483452201fc14e0cf0a4008e518f64a8499e50604a09c7eaa4fbc46a72003534f96a9762534cb8bc25d89652af3da92816b4840ca23de22d18c4b48b06e74403f5a185631083dda83025e),
      (44, 0x7db6e3bedb6ae26f8db10816d8840d5439c459424ddaa12678721c3bb90e23e1a5c7ca125f951a34dbd9b415ecdb3f0b82bd7940b53ca069e12b5a5095976831426a849bbd424cf48632d982be0e40cbf0d468de4958a208040e43f9c171f8b576fc5ad650937eb2452e9f6db08f86f897c37c63e1be15d24bc4ed4db27b36f5bd1de09e5034af281a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5674 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (43, 0x5046460d427f26a148b9f9065cf026e0d463913b25dd9c86dd324532df6dc053226447db6f7a849bba6e40c92742b593990d4d406c66302fb32264598c0be3401ac65c023aa126f14181294b5975e544deb28629893b0fac964649aa4dfd22913c8c19da3b515ce42af491b05488fab7cc755b9e360abb18165441812ebbc48d22c02f714915f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5675 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0xb21071d908390d03fa56420e5340fe99a07f52b041ad5820d7b10fdcd60834ac03fbb0d12fdaf0fe0d787f02b83f9f5c1fd0ad00cbd608356b041a7561fb7ab0fdc55006e6a40325501fdc5c073ad407f7a9c41b54e20dba7106cd307f0e983f894c1fc5a60fe15280652902b9e6a14c5340fe8b2453128c41a942912fa1489650a44ba8a24d942912d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5676 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5677 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xde0fdff143c438a1657bc1fbae10fe37007f59cc28bbc01fd8e00fea9dc46637c41b1bc1fbdde0fde61c0634c40326771b31dd0f9dee4296b6c0063808164da2bfddc49792e860b7946eb5c040d95cd7a5b6502ab7125efd8144debdf0775ab2bd74305cc040e2e0206c7562339735fc2d4ad1ee9c2c8ee24cc78081c4d2b45fe896a83010387a08156cd902e66c816b3640bb9f18facd8fc863e053f184b219c8157b892f2e2095333641439b209bcd904ee6c827f364145991f65cbbf6a620955328de27938154c80c9b63096771f028f8c259bc52cd7dc497c3104aab8701a9be1355611c4d2f84d51821d86c040bcdf9da7ef84d597c2613bd012d5e41d42ee2773712664b893315c49996e881936f55f3b7aaf95ccfe06e24cc36f5707b6201c5ac146ad2351b661239),
      (14, 0x39c146dcc1a41cc9010e647da796b31d7c2578e4178af007f5f803fb5c01fd9e00fedf18260b783f77bc1fbe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5678 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] 5 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0xea0f9e4344bcba41ea7d0911a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5679 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0141
