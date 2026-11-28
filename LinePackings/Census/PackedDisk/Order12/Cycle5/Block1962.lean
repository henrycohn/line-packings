module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1962

private def images : List Nat := [
  0x9228251811b308e85aa6708099b08a942e670809ab08a74d2cb00878d142b452ca00877c94233ac0220538b1544094605e14611d3452e2518119b08e742a2418179288c6a05593ee022a2775a6660811a288861014546c2449e784aa2418177a88c61014546e2449e783aa660813b28887008615e0aa224d1ddc964ea601151700861424ab228d80906059d4511936a052a3ee022a279900c546c2451e712ac0220d3ab1d04094604a16611d512200328959b99661016726668556301a424114f8d2cc82055936e0229e7100c82424cb2a8f0008613a0aa224d02050936a0229e71008e34ecaa3229100ca2490eb3291838d6a2e6023123100883560cb3a6b7101662662552279515661e22011c90094643e4cb5225100ca2468eb326982056936a0229e78090605dd45119342852a3ee02322782052a36e0229e7030954da6e58cf160086155ca922171181074ae46552b11812836e47552b1181075ea464d2b100ca2526eb31313004c25a88929f171a0013097921549b280218577a91002054959a682caf1100a65a66755319090032890ab9966890604a14511d61cd95726e401a0b9808613a0aa21b7b80823410ca3973a3220218579290e921a680815b388a9416670815b3088342e89004d7d144549e241017ac0cc449a680817ab88a65a667004bac10412a80240d34b1d633aa0220578b15294534b11835b8c04094605612611d67a057936a034165732a0218578a91295da6808154b88a451e2518179b090a49a6808174b88a700861424aa21b763aa68004bbc90480906059d2511947008615a0a921b515a6ea00cb4c5841de1572e66011891ddd56266601151a19c013096821527326021857a291003ab0b9a4b2b502a8906041d2511969b22021857a290e7a1a690815b408a9b2a67004bbc1048da666004bab904ab260218577a91091a0202156711947d1a6908174c08a71a001309692154100ca222ce9b23490906041d451196008ca411948da6e12a80220d79b1d04094604a14611d612200328969b99422a40130d6821d401a02411577ca8c100903224cbb974300881424ca29f701182519167d250019c0130948215203260218557a91001a020215471192100c82424ca29f700906041d25119401142430d2ac1d6008c44494eb41b5000823410ca3973500823490cb3a15999c01309682154b80823410aa31d3900823410ab31d53004c241c8a2ad341a020495671194819c2049166115484ac2418157a88c3004c23ac892a916008613a0aa2257118107224465aab1180882a4475aad1100854246652ef60086159ca9221580906055d251196000823410aa31d3,
  0x44977aa833b648b41c2418159288c044967aa833b648b8a40220d4531d088a8032892439961c176936a0321e5aa202518179308e7824251910232d490a80220d6531d0a0a4032890439969aa2405988119d5044979b2834adc6044949b2c34adc604056a99c55a66c048577a28569e2aac1c2418179288c048547a2c569e2a122a0240d2531d601282430d2541d634240220567315400a40220d4531d012a8033092441d6012823291663a1200a446215033ad412240328968399400a0451992452ce00a40328904399402a2405188119d3041c2418159288c02202518159308e02a64031c811a1578904049568199413aa0320978b15233ac013095821525101793ea2441a712246041d4511960118234114b39730114234114b31d333aa2041166115201146131d49221633a60130968215465660218577a91040814b49e4544ed40812a5de4544ed0114234112a31d60114814a16619d50114815e14619d31224402996819d40114814a14619d60114815612619d61220404956719947a282518179b09003093b262aa3ce33004c24ec8a29f130810456e4549ed9c2c2418157a88caa242518178b08e0184e82ea895da51180e64ec4552293004c246c892a8f118088364475aab3080e44ec4542ad118087560465a6ba9a0202156711920185095da8a3cab838d5b2e60231236cae680809ab88a9b2c02184fa29106cae6808154b88aab2c0218517a912a090032890b3993349a8a004f8d9448556670813b3088741669004dbd10490906041d651195a8906059d251191b8906041d451193ab9668004dbc9049d5667004dbc1046c0d5b2e60239239b8d7a2e20231239b8d6a2e2023123ab8d3b2e2023123100c824a8cb2a2f00906041d45119312200238d692994008c445150b49af00906055d2511911d993726a401a0b6890604a16511d5999c0130978215484ae24180fa288c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xa67c20927d43cf5c43be68f3af6140a676523acf13936f43858a737f1db3660491eede31eeb26322200353491348d0733a21933a21821b4a232224932224e32224b3113102e92e62d197b30e6e82e92e42d19792faaa12e92e52d19782cd0f12ba22e2ba22d2ba22c239ab22a12af296109288b8927864d23ac88239ab1261a70262a16256dc124617b224f3101a4dc0a688823acf322340c224f5a21b59820e24c1eeec21fc6d41ee85c0927db1d46351c75941bd40f1aaaa719686718507d1780d21601391504c51407fa1381be1206d51186751081700f8dcf021fc40e96e4062b710d85fa0c86640b9c8002145f0a691c09279b01a09007944c02145104e87205aace089aab07945a061c7a05a64c04e918030b0502148601a09100804b),
      (58, 0xe96b44d1964556cf6062b4c062b79541fe1021fc8239abc4d195453ba7252c49851b2975020bb4fa0844eacb723aca20e93444d19564cbe2d4b29fd4a1fe90e967d49c2370e967e2d195c4834054723bb469e7e23acf8239ad92d19802d2792405b33256f57239ad245123e44535a43102f3f8de242d0a542d03a0927d94175e60a676623acf7239ad82d197f2d2790405519405f48405a22256f563f88dc348cf93eca800a674c0927d33d6393)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 6, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x79e69d67680a0a6760092d8378e5ba69ed5a76221b6c23346c234d7622186c23296c233c7793247622176c23246c233a7509d2710d3a74a4fd6c3b0309278174a4fe6c3b0709278572a4eb6c3aed72a4f36c3afc092d84739aac72a4ea72a4f46c3ae66c3af76c3b0b702ef56e3a11710d37702f1c702f1e6e3a106fb6856daf476daf416e3a286daf4558afbe58afbf58afbd6daf486c2f426c2f386ba90b6ba90d6ba90c6ac73869e8f509279768465167680466e1285913c95617485617475913cb5913ca5617496513d86513d76513d6640a39640a6d6302bb6200f1618ae8618b08604e4658a9365c67530927995fc73b58a9355fc73c09279a5ec64d5a45ff5de4d458a9345c67cb5b61265919065a45fd59190558a9335764ba5619f3),
      (24, 0x7a65140a67c009278d6766f30a6762092d8d809b0b78e51669ee0e7fe6207e4e647d51e43ecc287c541209278a7b461b7b46193eca830a67480927807a641b0a67be09278467688a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 6, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x83106e6c2f8082c2d882c2d781a0e50ea0e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x9b5dfc9ac8895026605026654eacb623aca1995df09827c54eacad4eacbb9636b969ea438e8fb78d8df323aca972a4ce6c3b1f82c2de82c2dd81a0d10ea0cb69eafa69eac99756da5619ec9636b79636b64d26d465190a4eacb34eacb023ac9d5619f48330cd9520c094dfcd94df6f0927da8ce7668ce76723acf62d279140554c405f81405a72930f5192912b3eca818cd2ab0927d58cd2b98cd2ba0927d68cd2ad8cd2af8cd2bf8cd2c023acf03936f58cd2cd8cd2e08cd2d18cd2e18cd2dd6da32b91b4f292912d6da32c6da32991b4f158a3d758a3d858a3d6909f128fa37a8fa3778fa3798e90658d8e2823ac87262a178cd2068bc5368ac5380927dc8bc5358bc5348ac53739400e89c54e89c54d880cbf8781ea8686e7858bce848184),
      (4, 0x82c2f082c2ef81a0cf0ea0ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0xe96b54d1965a8f23a062b5c062b8f541ff0021fd60e93474d1957a7ca9a52dddd51cf1c062f1521af51a6a89da514304eacb523ac9e0e96eaa498d7a3e4a8062b52062b860f8db0541fe8021fd0a20f09a188d7a0926e5414b99fd3b29e120102142f9dc5d80e93454d19589c67b121af525414c7021491)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 3, 0, 0, 7, 6, 3, 0, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0xb39300b21a7489c59cb8a292b79e82ba92e159120eb99211651215b8a2ad65121db79e7f59121ab68615b68616b52076b39349b41560b392ffb21a73b11de0b01bf1b01bf0af8633ae884fad86baae8a5bae8a59a9076aa9076bad8787ad8786a908b3ac2d11ac0edfab87e4aa8686ab8b0baa8741aa86c7a90746)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 0, 7, 6, 3, 0, 4, 1] 8 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xbb064e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 7, 6, 3, 0, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 6, 3, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 7, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 7, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 7, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 7, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 7, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 7, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 6, 3, 0, 4, 1] 4 8 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xbc0bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 7, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 7, 6, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 7, 6, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 7, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 7, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 7, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 7, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 7, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 7, 6, 3, 0, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 7, 6, 3, 0, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 7, 6, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 6, 3, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0xdb1b1edb1b23db1b1dda996bd91b3cd91b3bd8c72ad74604d66e80cc9973d5e4b2d46292d3c73ad245e6d14e11d09691d09693d09692cf96a0cf969fcf969ece1d78ce1d76ce1d74cd9d62cd9d5ccd9d61cc9972cb9e57cb9e58cac949c9130bc86954c78370c66917c59358c41dadc3494cc29d6cc10363c003a7bf813bbe849cbd0452)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 3, 0, 7, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1962
