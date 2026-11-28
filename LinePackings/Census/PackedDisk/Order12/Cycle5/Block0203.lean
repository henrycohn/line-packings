module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0203

private def images : List Nat := [
  0x356e01224d7c54434ae01228d7c54404aa6122176956e99011bd146121afb89558180c2393313aa601209badb29a85571008341b7152e6011919a56e152c6011919a56e052e61224f69570a9011bc9823396934ea01220dbbd44342a01224dbbd448198810096551f28198810093559f4a094f9180c24137152e401a4f6ad30339881009554e36332c810094545f234a84009176be2a600d5b285243cb1339881009654e347285581008349b77190c2005255236a204dbca0033965b28516100833ab37b56695ea34c0806285371008342f533aca1009362634a10099d9c2341ab80055b48ca43cad03a765119548cf1332c810093545f461a0a20052451f664e2022ac77d10203aaa2327748cf11214e30094646761224c3009453e36011503091493db7935e2452e78a880341ca1009562676129903009674d3512a8e300966453302a903091693cad6be22452e79a880142e033aab4cd84132a023af34ae06b894e30094645331220c200d672e740094e300946453313aa0332c99c544141157180a232d3ab56685a634b88033a0a20052436f43410c2005253ef41220c200d572e7601190408d674d75ab5e244ae78a880008d651190755333224c2005453e3614a0c200d772d351224e200d78357591011bd1823396914a0c200d672d35a284fbc900341a510097a214e64cf19204dada00339650091661152a3cf13424a20054435f6142cc200d572d3361a4a2005443e36a9a0a20052435f601a0a20052435f403566856634b880028516100833ab3919d44080c22a37b1a0a20052435f4b090e200d2835758a8566100833ab3035e244aa78a88015ea033a6b4c58435660232c98bd4204d2465a233be8a15e60232b14adc615a60232b14adc6356e012a4f8a58434ae012a8f8a58449013bd1c2341ab789579180c2413524ea0342eb6bd02b80944094e64cf1980d7a2850434af15ea03426d5a5c4a00964094e64cf189013bd182339697a04dbd240341650522455a6f38d2c00915b309253cf171009ada02349ab010099d1c2341ab0094f9180c241350356693ea34c080100d7a2910934af9204dbd200339650115371854441b701011ac98233969000d3a2850434af0204daca00339650284fac900341a5000944094e64cf115660332c98bd441566033acb8a584890179d146121afa00d792850434afa89568180c239332466033acbab5029a85671008341b500917a309253cf1bce2022a877b502011979204e34175008d7a288e64d31b4e2022a877b502ace2022ac77b5020115671852441b504e2022a877b502030937184a442f51390c3009054af4050916184a43ad3,
  0x61ac810094545f279e4a8de8d40804339881009454af071aca1009362634010d3a2850435f7010d56285243e3748eec8ceab7180448eac8cecb7180461ac810093545f4331ca2005044af43398810091552f250a8e3009664533010d362850451f7018944094e64e371290e200d2836b6550516100833ad3230099d9c2342ab1214f9180c242b7ab56685e634b8804484dada00339654504dbca00339655504fbc900341a51011771a14934abbb5e244aa78a880018958204c549f72019240956a44ef4484dbd2003396522811bd18233a69010d1a284e449b700895b38ca6453379e8a9c6cd4080489e8c4cecf50804819ca1009562676819ca10096626748be6255aa74b0807b622452e79a880201d791a0caa46b010d5b3a02449ab9d62022ac77b50212a86011978a66ebb566856634b8803398810093546f4332881009253ef034244009176be8a3398810094546f212a4e300946263612990300947267612ac6011919a6ae332c201151a3e48a28566100833a7161a040091595dea142a4019d75a66c332881009153ef2342e40090d93e8a342440090da3eca042ae309176957304a0e3091769575ba04daca003396505aa8119d3595b003ae811a15595b28094e3009664d3503aa2342f3595a8142a033acb9a5846090e200d285d758a8536100833af535aa2011899c5ea99009ad9c2341ab4466253ee7ab080]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x1873c01873b01874300062f0006320005a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 4, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 4, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 5 21 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x20af3020b19020aec020af2020b13020b1802078e02078902078d020af7020b1f020792)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 5, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x3146c23081a73081a93081a62f4be82f4be92f4beb2f4bec2f4bea211abe2f2a442f2a462f2a472f2a452864b124d3d427e0f22e68b12559a22d507f2d50012d507e2d50002d4ffe2119602caa102baa132baa152baa142ae2f424d3d927e0f329e2f8225b5b28637f24d3d827e0f426f6d02559a1211ac024d3d720b752236759225b5c211abf1fd0ce20b7511fd0cf1fd0d01e9afa0716e319d9901d6fa517182c1c049a1584071b846e1a0551120451189af90716e219d98f189afa17182b16013115840614813b13849c12045211095e11095d11096311096211096110454710454610454c10454b10454a0fca8c0ed34a0dd29c0cf5890b54b90a9aef092ac9089ad00716dd062af305301d04168a03026803026703026d03026c03026b),
      (83, 0x4aa64f48208047945b4b67d3451c794aa64c3d9aab47945a49e918451c7a46a16a48208147945c46a16c451c7b3bb01d3a26c344e8984336a2426ecc3e5c8d3ccd203cce833cb12d3d9aef4118d63d996840369e3fe5213e5c8a3d99673cce843cb12e3bb0323a26ce05303105302b05302d05302f05303005302c05302e39c3822f4bee2f4bed2f2a492f2a4a2f2a4838aa0d2e68b4314fd038aa0c2d4fff314fcf38aa0b2baa222baa2139c38329e2ff314fce38aa0f3268c0314fd120b70923675831505d38aa0e1fd0c431505e3782233604c83503d814813a13849b3503dc11096f11096e11096d343acf10454510454433a67f3268c2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x5a88f9590f4c5bccba592d625a88f8590f4d5bccb9592d635a88fd590f4f58a1c258a1c555caf556dade55a7ad543d63576b223d996656dadd4118db543d623fe43a53c20c53c20e55a7af543d6553c20a3150035238c050ca0b50ca0a51c39631500450ca0d31508150ca0c4abbe4480dc1020e1b4e83ab4abbe24f0dbb020e224e83aa4d0c6e3146e63146e746a11b480dc84c8da13081a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5e995268e4b06650255ea6515c34335c34345c3eac66503d6d18566cb6754118d86cb0244118dd6be121679973679995679a773fe4b23fe4b33fe4c36a3463696292645fb0645fd54118dc5c1e556799725c1e575c1e585e994f68e4ae6650966799945c34075c34085c3e9d6650a81d7239657389604857604856646f356362fa5770fe6264a961735f576ddd3d99693fe4e34118da6048553fe43b3d996a3fe4e44118d93fe4ab3fe43c5f1bc45d2c495d2c425d2c415d2af75d2af65d2afc5d2c2e5d2c3c5d2afb5d2c2d5d2c3b5d2c485d2afa5d2c2c5d2c3a5c1e2d5c1e2e5c1e3d5c1e3e5c1e425e9a5f5d2c1a5d2c185ea9f45d2c005d2bfe5c3e5353c22605303a05303705303905303605303853c21753c21953c21153c21253c215),
      (96, 0x762f58101ed4101ed3101ed27f98537f98547e98987e98997e98975d1a925d1a915d1a9f5d1a9e5d1a9d826f4924d3cf27e0f680f4c2225cf781661e24d3ce27e0f580f441225cfb5d2aff5d2afe5d2b045d2b035d2b02211abd7fa18b7ea1da7ea1db7ea1d9761b2a761b29761d96761d95761d947d13317d13307d16a07d169f7d169e74919f74919e7391d97391d87391d65d1a8f5d1a8e5d1a9a5d1a995d1a987cd0dc0ed34b7bd29e7af3d379555878aca377acb97631a37631a27631a17512de749e81739eb2739eb1739eaf7215cf7117ff7117fe7215ce72166b7118235f189b6e3eca5f21e06e421e6264aa6be12270e28970e2176573876f74f365738a65738b6e347469628f645f42645f7b5c1e5e5c1e5f5c1e615c1e625c1e63),
      (96, 0x58a1d358a1d558a1ce9315eb93166593162792464c9198fd88b24988b24a88b2488a995b902cd4902cd35d1d395d1d385d1d3758ae3f58ae4258ae3d8f1eb48b1f1b7518d58b1f1a8e95ec8d98288c1ec98b1f138996c78996c8889da1889da2889da089935b89935c8a996b889b3c889b3b5d1a955d1a945d1aa45d1aa35d1aa2899470899475889c96889c9a889c9587ce2c58b54f87ce2a87ce2958ab1b87ce2b87ce2586c78e3146ee58b54e8347396646fd85223b7e9ba77e9ba87e9ba65d1d175d1d155d1d145ea6be8468ee83504b5ea6bc8468ef8350b65ea6af58ae4358ae3e5ea6bf7eae4a7eae49761c36761c35761c347d13d87d13d77d13d673937e73937d73937b5d1d0f5d1d0d5d1d0c5ea9fc8468f88347365eaa00762f59),
      (60, 0x5e995394d14a66502666503e7118d05e99509cc9889cc9676650a97218b78f11da9a3ad19b67b49b67bd9a21dd645f5d5e995168e4af66502466503c9911a098a680679a753fe4c297218e645fc05e994e68e4ad6650956650a74b67b24b67bb4b67c196c54095d2c495e76a3d99593fe4dc3fe42c3d995a95d2c33fe42d5e9a6e94cdb5664715664729711a688f138d8daa0958ae2d58ae3158ae3558ae2c5e9a5758ae3058ae2b58ab2146a18746a18a46a184)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x46a1f458a2f4b9159c46a16e46a17446a16d46a17346a17246a11d46a12346a11c46a12246a12146a17746a17b46a17a46a12546a12946a12858a15f58a1e3b8c9cbb7d3dbb2e11ab167ceb654b74abbe3b553a1b44ff6b45006b09904b7d3daaf99f2aee4b9b654b8af99f1b553a2b45079b4508346a10b46a11146a10a46a11046a10f46a11546a11946a11858a15cab464db364d4a7c5ffb2e126b167cbad2934b09906b09905a7c5fdaf99f3aee4baad2933aca16846a16146a16546a16046a16446a163a69275ab45e3aa49c9a7c601a69256a99915a8190ea7c600a69274092ada092ad9092ad8a53451a5344ca46b14a46dd2a46b13a46dd1a0b48ca0b456a0b443a36b20a26b19a0b43da1ef449e6953a0b4539feccf9e69549d38ea),
      (63, 0xbb189aa5344da5344ea5344fa53450ba9236c2215dc2215ec2215fc31855a53449af99f0a5344aa5344bba9235c2215ac2215bc2215cb911e4c111bbb364cfbfd3d6b2e0fab167d0b6599bc062f9bee120b2e119b167cfb65f164aa650bdb38ebcaeea4abbe5b553b6b44ff7b45007bca8a7b09907bfd3d5af99f7aee4bbb6599cb09908bee11faf99f8aee4bcb65f17af99f5bdb344bcae6eaf99f6b553b7b4507a5bd006bca860bb1bba46a1f146a1eb46a1f046a1efba929946a1f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 8 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 7 110 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0203
