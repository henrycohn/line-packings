module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0669

private def images : List Nat := [
  0x810024198f5527101194509c6449f451011999891d64a201f1331239514403e266246093080544ce48e546100a899c91824a201f13312313880332ab4ce30200ce1292ca484c200caab9338beac2023332d233080453a0d44ab49b0807c4cb48c460118874573a826c201f132d23130c023a898cd625100644192abcc40090e649548ce9148dcc3a8803204023a0a955b201194509c64404e300888329358806752086115230804531d2442a040804339509b446011487459498986011d454a291214403e4665226810026290fa4c0481853aa1ed599c40098a44a91120803414ca49e241006531d494404408d0732935901592a2f434e32028c54e2879c72a008c1192b741c62004c522548c4749a58e2acc0a024a245e869c606008e1192b84814119c442db0900125122f434e370ea95c24569813051448bd0d38ccc1008e42a50a890034144ab9936188014d48a3e2251804439948ce67a45ec51502009c40190a64a157188013148a466241804731548cd80a28938a1e71cc754add02b4c08cd5462044019f2320406d08a8bc062004c5224f8a050301b523a6b8190203644551f1038c29d50d5940e11a0442db2a000e30a3343565601c614ea882cb1030c29d50e595cb8564c3204024d6eac1864080484dd462cc400910138c05d48c9a6717518b310024000c30a3343965a4c04608c95ba0251804839934d40471853aa20d589460120e6267555404608c97424ca808e1192b8480471851aa1b35cd6ea418640804120c02398a95220230c28d10e9ad94011c232570909040194c752710110234a0eaada0208ce522706d4026114674669ad240230464add09ae14734c40090241804839949ac4a200cc742934aa8c2023333923a4848680c55c1d4020469360b2bc545226021d8e8028a230483be50a822e24d2c38d6091848740abab2009b8954b0e35a980238464c254340024389453262810064299493c141198442dd090086121d093575128c024a0e4d5a07288c120f1a4a4baa47071d840284401a8c74d3155004608c97424d5d523940ee200ce1009042a92680861218e855730088a4399489e6011006531d34c68a01182325d09081033aab9a4ad0508a789076ca00608ce221709500a01182325d09454c2027533923629c404ea68246292291010ea6380271a0462ea99d57348e0e3b080818402490aa3db4530808ccce48c40411527d2276814c2023333923,
  0x55ea202333312301154988c963a14928807c4cc48e746100f899691994400a34449af051c6146686aca271804acd914ac44019ca656698b004754464ae12a008c988c95ba062004862a547c4440198854e2fa88803310a8c9f5008cea910b83654011531192c7404c200d49ad31799020121253ead5008ca88c97424022a8f120ed9404401988545f2a8046654885ba12008cea910b6c2423008a732299d4126100f89969189860127453e298ba935b0c810082200cc429f28562ea498b310024098601234549e904e8a245e869c7512251010ea639ea8d644020466022e30a75435650458614ea872ca2200cc546b34be424522021d4c7500453c483b6507aa55810081199584d23730ea2015161013a99c91d1ea20233331237d184046665a4607b0808cccb48e546100f899691880664c8a4c5f4118045326f8a6a07a8808cccc48c460114c8d1e99894401a936262f7b2558900b30902019912292fa49eca466402cc24018f8cc8059848118045322f4cea2618049d54f8a44c30091aaa4f49aaa101b32262f3490203684545e0ac9448bd0d38cca2004ca224f882ae30a3343565051c61326882ca0a30c28cd0e5944e200cc9aea9889840195375531551c4032668246ba4d23838ec2022023aaa134c89190201212551ed]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26760 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] 7 126 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x1539df0a9cefc54e77a2a73af1637998a9ceb854e75a161369142f058892f7410d8f8285df913b08409d83ec10d8f4086c0f04363d821af402a22a6247c26100d7f8892f782a36381c05f910086807dbbb83808480e525c0823b68411df8208f080e52570da0c2821471008851a0442ab0c8e988411e201ca48210475e07291d03948fc208ebe10475a0729220411d641ca4700e5229072911839489c1ca45c16137707292503948d8208eb610475007292303948c010a3d004424a0428f3021479c0884801511420428f8821469c08848213044a0729288411dbc208f000642d70729260394940208ee610476c0823be8411e0c1ca4aa10476b0823be039492c1a37540442970428da0110a580885620a4c780428d98110a300c85ec0442ff022188000118c0428be00046c),
      (83, 0x9d84004e82e85b48ed2c313b9610dc0ae232e22364d241b62120db20906d924836c111205d9210b009085be4842f82a9cd588902f4a66464202b2e24216e888c14c4ec1dc48620b24311309d05b44e82cc5125ba1116be888c15090c3fc4e7f3f24310a1357a7490c4124a714f24311012188b854e7861b419504360c821b22c10d7b227413f23282e8a9cecc72a824086c5422a55090dceac58de682a73b81539db889235080b0b23f68cb1e12838584dd876dbaa2a73bb1539e289d05d872a81a374bda04364d821af804ec20c2760f904364c821b0a410d934086bdf1a095e054451c6615e8301e290436190bd4e4c10d8c2086ca20435f489d04f826089e285d90)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26761 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26762 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26763 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x67446b3793221952410ca920667639b36b11799d11b4d4240c695bf733a2361952414c419a26120b830905d98482e8be1ec25c0b8e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26764 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x13a0a509d04e48ca0aeb117ec53bd920e5504122d89ca51006528802abc358d2ea78627412e498a2b91941608ca0b216137f4189682b412754a2012ab0c9c54803d10dceb458de6ca77b2353bd912943ff14a1ff4a50ffb5287fc8584d9d3e6082a228975038d2a7cc0e4b0b45a2760f51cbc14275633934fd108c4eda4c063d05445386615e22760db498a27a45bb9872f04297467b4a886e9b589112628b6916ee747c52ca313b3c4e82a08b042b34adf7225c46d0c969427414b13a09d1194158b691d47e0e023f06fc9f845a8f81790840ce4418968a000188fc1be47e0ded3f06f89f837dcf817947b21153090351e481fcf240fc61206e3090369e48210c240d87920833c90410544554ec47c4751b263911891d46c94e4462c7223173a8d8d97c3b84e4461c70003f),
      (24, 0x13a0979194169667cf6b525b92da47416d238c4ec1b8897010599f3f1b5888512e2a0864b4013a0a89194118fc22fe7e118b3f08cb2ccf9fcea3634864b413a8d8b9a56f6134fdc28c4ee4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26765 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26766 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] 8 190 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x18a8288c23d846094d7304e77982535a581ac1609cee9a8b2657c1706be0aef30903218481997834b0bb0b395d85c7ae436916e2954980a32)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26767 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] 5 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xc61349)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26768 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 2, 1, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26769 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (35, 0x3b92415d8b7eeea446c241b5e120daadb06a9ae826ee741376b98832db06b34d8359b67102eb909791c84bcae3254c670fc8380093dac4c3a48368a241b4937c811d92185edc0c876d95e0b60d441ac5e62d62b286aacc83556631a6b3e4d01a8a67145ab3008d1961652c90f3f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26770 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (81, 0x10369c4762dfc3fcb1adfac9e10a48d47ead0dbf568a61080b44838bc8328b312108c490842a4838be242130c1145a89084a248425e24213d921616e06d1964858598019db3fcc4d5fab444fd5a1c2430d73f568adfab4584861c47ead13bf568a09031a84818bf6c0c133e84d78903884f60dcc740bc23a05e09d02f06d8185b720b723905b95c82dcce416e8720b73b80042490312e481884240c4892062adf426ecfa13777d09babe84ecdf42772f6096e7b04b6be02599e00036d817e16c0bf13d83599ec1acef60d687b06b4bd83595ec1b78f60dbb7c06d312071b5ec1bca481c59240e33bd8372dec1bc8f21791790bcc3d00459e42f2ef00070)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26771 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26772 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x230adc9150d428b1283bf568aa2a1a71133e6188065543028fe1c1a610c0b04)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26773 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 0, 3, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0xa01850d00c2668675794030a2a19d3250ce99a7c3ff3440bd9a19d32d00c2628061353e1ffb9f0fcc4f06f45f426db3813837b06ac3e84ec1ec1b6afa13b79c09e3ce87a4270278cf60dd99205e64d85dfa6802273216dc960068cb0036648179530128497894f4b0036a5617751b0a7d9407ea49c976a48179b2326e6908132c7c2f363a1f151b0a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26774 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 3, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26775 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x280614f4f100ba0184bd34e91a9441d5460bcea305e7c302c8a9019cb460bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26776 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26777 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26778 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xbb8ba15e47c0090846577264f2421165e47bfefa7ed1671da1ba95f15e8e7eef23dfd794908bb8ba05dc5cfeee4c9977264bb38ecddb43feeda1ff5752f4c8016161206359b0302efa136e7d09b63d83565f42762fa13af7b06db3e84ee090388af60dda9b0bbd4d85dee6c2ef33617789b0bc0d904e6e6c2efb36177cb90ab0d842d72be19753216dbad00843e84d49f426aaf0001eaf865cbc001a49031284818ac7d09b4be84dadf426d0fa13677d09d63e84eb9f42756fa13aab209c83c00072e01e69610b61b786ba92071a5ec1bacf60dd77800415b43fe2d42e89280ff8b41a91d9c7669b06a853626e29b1371cd89b866c4dc13626ecb209cd4d89b966c4dc9620f8bb085aed7c32eeba1beb5a024eac84ded643e42ae3ff4df1f85a8847955029f2a445cf510a83),
      (8, 0xb687fbddc5d0eee4ca1771741bb9326db43ff2ce3b2f6d0ff6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26779 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26780 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x5dc993a2a1a9177173ebb93255b43fe70251dd0c0b14bf0654c30290a1815f90c0a40)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26781 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26782 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0x30e1fa7870fd5c409a73e034030e1f9588139c7c06c1e204e89f01b3f870fdfc387ea6085b830812f3840d06c206c461025870812d73813a4c2068d610365b081b598225e0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26783 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 2, 1, 0, 1, 0, 4, 2, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26784 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 1, 0, 1, 0, 4, 2, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26785 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 0, 4, 2, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26786 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 4, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26787 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26788 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 0, 0, 1, 1, 0, 4, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26789 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 1, 1, 0, 4, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26790 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26791 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26792 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 0, 1, 1, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26793 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 1, 1, 0, 4, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26794 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 1, 0, 0, 1, 1, 0, 4, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26795 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 0, 1, 1, 0, 4, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26796 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 1, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26797 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 1, 0, 4, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26798 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 1, 1, 0, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26799 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 1, 1, 0, 4, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0669
