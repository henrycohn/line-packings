module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0758

private def images : List Nat := [
  0x81815711969a46ba0816611d35a4f192050300966397512146011919d6ee9356685ea34b88093e878d94023123bb566856634b8800404e3009453133035e244a878a8809c55661008119d585cc810093629f4342401228dbbd446be979204401a0b7326022ac78d1029c55561008119d77ca878d94023123bc2477d14023123042477d1402312301056619d55cd310088e332714d577202ea955e33b60881a401228d7d9449b98022ac78d10285c4e3009453133a2ac0232234cdc6100d4941692b5f68bdb6a20523008a65a2022a877c90213906011579522c359c01220dac94401982011517d248141c4019899da8a93db6a20503008a8496675ea34b080bc166756634b08001188119d35d6f0008ca232754c5f685da244a877a8801009442a333bdb704166756634b080041a244a877a8801401241156a3cedbbdb4920503008ab381030914934ab0381030914934ab03db4920503008a0308612217acd6e158104115493ced00e498d1803396554844019d5b452c74d8022ac78d102bc5945100e30912b404e3009453133359820114fa4a08638c4009179522a159c4019898d24a141c0332c99d14414dc0332c98d14414e20332c97d144342401228d7d94435e001224d7d144940c810096629f41c6899d9803396554844019d7ac52ca0816511934c4ef141060114fa5a6c15146011914ceee940c810095629f6bc04e3009453133552c0232234cdc69c5965100e30914b45945100e3091264e2022ac77d1028484e30096531358cd965100e30914045945100e309120458022a877c9029c576ab8c81008ca5d925100e30910658c400915849ea9c574b38c81008c10106742e55d66cb322022a877c9020088e332c99d57085db49204e3008a71a001224dbd1449ae37ab8c40090d1201451193b44ef9b22022ac77d1028d9945100e309128dd945100e3091201142442cd9d1c6bd1925100e309103398201151b5248bc572a38c81008c0118233a8b9da089ae35b38c40090d008c463a899de2a13a60332c98d14433a001224dbd1440090454aa77de2c019c01220dac944045749b8c81008c030c400915849ea63a6022ac78d1020090c22a878de6eacd71b38c81008c01188119cb9dab0008ca232898ddf2addb28204e3008abd5b28204e3008a011461220dada6e0322022a877c902055b28204e3008a70a60332c98d144009c0332898c944201461220dada6e9d62bbb8c40090d000861220dacd6e0105252216ab4ef008104115493ced001a2442477a8802018e30912542b603982342a55de48009cc3009042a54989cc3009042a9670a0c3009242a96b09cc3009042a54,
  0x3cecf8d140121a51a66bad9c0341a550816611d59a4f1a4844019cbbc52c9a5d661010309541ca898d980339653c68fbc940121a51c68b9d9c0321a5935e2452c78a880920ca100957323690814511968a4efba05030094639733410012a4fbd1841220033acbacd84341c2011899da8a9a5957100a11a171410033acb9d18414946011898daaeb25d46101030952142e033aab4cd8414a0033aeb4d5841ceab4ddc0341a53490012a8f8d984]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30320 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30321 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30322 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 2, 0, 2, 0, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30323 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 2, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30324 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 2, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30325 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30326 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30327 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30328 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 2, 0, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30329 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 5, 4, 3, 1, 0] 8 223 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30330 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 4, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30331 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30332 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30333 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30334 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30335 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30336 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 2, 0, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30337 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 2, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30338 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30339 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30340 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30341 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30342 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30343 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30344 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30345 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30346 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30347 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30348 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (61, 0x5073c05074305073b028af4028aef028af1028af0028aed018c3602878f018c31018c3302878a02878c018c3202878b018c30028aee028ac2028abe028ac0028abf028ac1028ad5028ad4028acf028ad3028ad1028ad2028ad0018c4400872e018c42018c43008729048bfd018c28018c27028766028765018c22018c21018c26018c25028761028764028762018c24018c2302876303805d028b1a028b15028b17028b16028b14018c4d008758018c4b018c4c008753)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30349 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30350 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30351 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30352 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 1, 0, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30353 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30354 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30355 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30356 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (91, 0x2f9edb2f9eda329efe2f9ed9329efd319ef12212a61f1ef13093c82a92a02f9ee02f9edd2f9ee12f9edf121eda2f9ede121ed92e12a62d15c8159f642c92a02b1f64159f65121ee0159f66121ee1121edb2087472a94fb291f50291f51291f52291f531f1f2f1f1f2c1f1f2d1f1f2e280f6b2717d826a05126a05826a05c26a05a26a03426a05226a05926a05d26a05b25a00e25a01c25a02525a02d241303239ef2100d9b221612219ebc20930d1f1ed11e1ac91c92a31d06111c958a111ed81b96881a80ce1981771880eb171d3a169aff159f4414930813168d121ee2111edc1013210f01150f010e0e01780e017b0e01790e017a0d06dd0c00540b07540a1f7e0a1f7f09005408874d070053068016)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30357 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x38a5f538a5fd38a5ef38a5cc38a5d938a5c238a5eb38a5f638a5fe38a5f04d24354d242e38a5b038a5b34ca5a84ba01c4a122a38a5ff499bed37180a3717c538a5fb38a5d838a5fc38a5b24807501d06e3470bdf470be34606be45059a449cf943964e35b5fe35b5ff35b60235b60336abea35b61135b60635b60735b61235b6213ba5e735b62e410bde410bdf410bdd422e0a410bdc401f513717de3717e636abe735b60d35b60e35b5ec3f261e36abe935b60f35b6103c32f23ba05938a5cb38a5d738a5c138a5e938a5f438a5fa38a5ee38a5af38a5b13e8a1635b5eb3da61936abe835b60b35b60c3c32f13ba0583aa0f83aa0f93aa0ef3720673aa0f33aa0f439a6bb39a6bd38a5f33720fc36abe635b60a0f019634821b34821d330187),
      (96, 0x552299499bdc6385e81c994d62921d1c95911d060b55228355229a47082d552292499c00499bf15522846101345201cd1880e9171d2e171d29171d3f600b1e171d05171d00171d1d5f24035f24045522b05522b25522b15522ad3e8a195522a055229f0f010f5201cf5201d35201ce5781c65201d15522ae55229d55227c5522935522945e26b05e26a75e26a65201d25201cc5201d05d20475c94025b177e5aa09759110b5801925781905608055608045608065608074ca2c05522765522775422765201ca5301c95201cb5201c95106a55006964f00541c99271c99281c950138a5e538a5e738a5ec38a5f738a60038a5f138a5e84ca5834ca58d4ca59a3093af499bfa4ca5a94e1f2c37180037180237180d3717b83717ba3717d538a5ea),
      (96, 0x6d14035d20326c977c5522785522796b07476a9cf639abc439abea39abf839abf139ac1468a5ec39ac3739ac452717e139abc239abe839abf639abef39ab9b39abc339abe939abf739abf039ac1368a5e939ac3639ac1268a5eb39ac3569242b39ac4439ab9a39abc139abe739abf539abee39ac1168a5ea39ac3439ac4367a0e639abc039abe639abf439abed4ca2b34ca2d64ca2f01c99451c958355229b55227a55227d55229555229c55227b499bf555227e6415a36415b664152d64157c55227f5522965522af55229e55228055229766915d5522985522811d06f6470bf7449d2235b4ac35b4ad35b4b035b4b135b4b36534b56534b4410bf3410bf2422e0964158b5aa54635b4a735b4b23c32f04ca2ef4ca2f12216111ca0b4552282),
      (39, 0x6a9a645f23fb5522a25f24005522a75522885522a855228955228a22160a55228e3093be2d15cb5f23fe5522a45f23fc5f23fd5522a35f24025522ab55228f5f24015522a955228b5522aa5522ac55228c55229055228d5522915f23f95f23fa5522a15f23ff5522a55522855522a6552286552287)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30358 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30359 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x762dec762dd24ba5a9762df13093b1499bfe762df64e1f2e3718063718073718103717be3717bf3717d97132c57132f136ac437132ed7132d87132e47132df7132e87132ce7132ca7132c67132f236ac447132ee7132d97132e57132e07132c84ba5a87132e24d24384d24317528577132db7132e74ba02d1d06de470bdc470be0749b56739be0739be3739bf8739bfa739bf9739beb739bed739bec739bfe3717ca7137ae7137b07137b97137af7137b1722c1e3ba5b17137c37137b53ba5b37137c47137b43ba5b27137c24d24263c32db70242970242a70242d70242b70242770242870242c70242570242670243370243470243270243070242e70242f7024316f1f726f1f746f1f756f1f716f1f736f1f706f1f786e01896e01876e0188),
      (96, 0x87681636ac358768aa8768188768194d24364d242f75285d3c37c43c32e24ba0254a122986459f499bec37180b3717c64d3b9085c5c484e73c3c37c24807511d06e1470bdd470be14606bf45059b449cfa43964f834bcd36b60636b60736abf1824f538151b180e5823ba5e8410be2410be3410be1422dec410be0401f533717df3717e736abee4d3b8a4d3b867fee027e673e36abf07dea517deb9f3c32e03ba05b7b42577b427e7cb41f36ac367b42447b42457b424675285c3c37c33e8a157b435b3da61b36abef7b43557b43563c32df3ba05a3aa0fa3aa0fb3aa0f03720683aa0f53aa0f636a6bd7a41d77941c73720fd36abed4d41f10f019478821d77834a3301881c99241c99251c94fe762dc6762e0a36ac45762e07762de8762df3),
      (96, 0x3c32e5931f7f3ba05d703b89703b8736b60e36abf6703b88703b86703b853ba5ef703b843c32e43ba05c3aa0e77041f236b60a36abf47041f37041f18c456b36b611814f53723caa36b60b8ec3558c456c36b60f92ea51703b8b36b60d703b8a9106c09106be9106bf8c458990e3303ba60090e3318c45943ba5ff8f459f422de83717d0723ca6723cad8c458a722c213ba5fa8ec2457fe3f33ba5fe8d68188c45953ba5fc8be73c4d24283c32d9703b8f703b92703b8e703b8d3ba5fd703b8c703b913ba5fb703b903c32d83aa0d37041f57041f41c992a1c992c1c950336b62e36ac378ae2c18ae3318949304ba59a3093b0499bf9422df14e1f2d37180137180337180e3717b93717bb3717d636ac344d3b934d3b8c4d3b848864d68864d8),
      (30, 0x449cf77fe47f36b61236abf896e58196e58295492f3ba5f1954930422df3401f523717e2723cb136b60c36abf54d3b888ec3569467917fe48036b61036abf792ec6492eb9f722c243ba5ee8ec2467fe47e3ba5f08d68194d242c)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0758
