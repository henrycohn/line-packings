module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2020

private def images : List Nat := [
  0x30212b090e5d5a510152a190c8dde595a02051066114f010c243150bca8f01046831c895aab028447518685a691510032890bb99314a003208eab156800d6911c86d563231c032850bc914019c4609554ced195e881360a200ce00944619d48da6950054911887de270388615a0aa224d008867220c9daab10112a1a0a7dda5000d0911c86d563049020514671191008949198a7de29942e2418147a88c2380c54ec245227038861424ab228d0088e61a0a9daa910148a1a4c8dde5922e6808155b88c04242418147a88c02246808155b88c92286808175b88c0088ca19ca8de692280e832a695d232280c75a66855235004ca11c88de6744a82518168b08e008c472990ada690004a911887d62782053b36a0339655101793ea2332295205493ee0341a598086155cc522177a055936e03416592055836e033965ba053836a03396551014646e233a6954ae0220558b0ce5205593ee0341a59101453ee2332296a04605612511d69284403e9041996b308604dd4509107a844046924199604af569a0879563742e6910156a04a60094546e2449e77d00a246c233269a480a23ee233229a480a23ec233229434c205e507115443c4605e4a61215758860560c5091283ae6910156a04aa3d40220569b0d0a0d2e9d9855c0c0b0d2e9d1855c0c08a85443ee0349a50285243ea0341a5a285243ee0341a5838d792ea0121a505882540ce65112902b768910595e79029769a08795637540c2266612ad10584454dc6451919500a23ec233229bc80a23e823322958d2eade079b080b38c404d9040954ab980240d3b2848819d3b2ea02312360095946e2429e77009464ee242a2795140220578b0ce92aa2410176c0cea2a42410176c0ce54682410176c8ce102d241a0a7d1a5012a6828569b50f012c6728549c10d1028891a0a7dda5012aeb88d34ae0d53282410167c8d0658c40468e40952a5cc40458e40952758c404d9040954a4940220568b0ce15de89008d3c554121b2a00cf2ae179b8d782ea0121a50118eb08d34d60b9285583ee0321a5ba85383ea0321a592a80220578b0ce8aa82410176c8cea2980220569b8d0012ae608d34de0ba3052546e0321e51228a918178b08e02a42410156c0ce53282410177c8d003284518577c9106444404eca419d575580240d3b284864c44055ca41a177d140220569b0d0bc940220548b0ce04940220548b0ce95d40220548b0ce3426eb08154b08a121b2b80cf2ae15740c40559240956201d3b29868552348e6cb55c78a88054aa2410176c0ce48e6caddc78a880201ccb2a668552355242410176c0ce54a80220578b0ce95140220568b0ce,
  0x100a6522674d2300886641caa5a69001c68004b2b51250980220ceac2575d4734d9c78b080018825410cb524f40a90900cd2add62014cb08d14cdd50104e332c8942ab4d4738d9877a880301c2411506ca9710106711905d6d3228166522674d2320182519147ca1781ae89004d2bd5481a48a004d2bd560104aa398895e2740a50b80cd2add5010ce832a895d630104a9328885de701142430d2bc1d5100d0b110e5d64daac734ddc78b080aa4738dd877a88091a08a004d2bd561290033092bc1d540952b80cf2b61514240238c8b299590910b80cd2add500940220cc9ba1501a089004d2bd5400910900cd2add500910a80cd2add304a02051066114f30050911c86deab011823290eac2579c4f54d9835b880008c46214e9da911224032890ab99600904519927d2d11008891a0a7dead0090032890ab993000c2411506ca8f00046811c86d66b0100c72a6685523100ca411927d2d19a4768d5877a8800101462a2674d2302c734d5c78b080000825190c8d24f100ca911887de916101672a6685523100c8911506de8f024738d5877a88012140248ccb3a1501142438d4bca0d201ccb09504d6672280e8598695523011c682856ac90d858c013888a299320194b094e4ce2795902051467119114900240cab31d503882440cab524d15140220cc9ba171018aa190e9de2522810931c6a5d2334a002204eab156740045558245a67]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80800 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 4, 1, 0, 0, 4, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80801 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 0, 4, 1, 0, 0, 4, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2499e24c5d528c65524c5d322d3af27254526b2471164df104da30f7259256cc424c5da104e3223c5c122d3b422d3ae1a92f42196531a939d022801208c3d208c3c0a3b040a3b050a3aff1f43fd1f43fe1cc53b1e63111dab2208df701cc5621cc53c024bdd024ad51cc53a024b2802499c019318052709022a380227831bc533024bc90192f10526c90527271a93e702287a0096511936bb18bcf4024b470228fc0a3b0317b30f16e748024bdc024b27022a3702287916e74c15d2ab12090614022e135aa71208b61164ed104db60f725a0e9d2b0e9d300e9d260e9d320098090d95a10098080d95a50c81140b95950a3b010a3b0209422308df720722f50642200549430443f6024ad602499d032b250193170227820227840192f0009652),
      (19, 0x104e351a92e32d27242d272301948d0194282c28762b36ef16e74f135ab82a33500249f71164cb29d1f815d1f916e6be1359960a3b2616e6b8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80802 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 4, 1, 0, 0, 4, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80803 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 4, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80804 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 4, 1, 0, 0, 4, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x33c6f60192f30227d42e9599324dbe2f8e5d0a3b0031bb1931bb1831bb1631bb1a31bb170193160227850192ef30870f0227d62f8e9e2e9597)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80805 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 1, 0, 0, 4, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80806 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 0, 4, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x47164048151f47163f47163e3515164676ec38cd8e104d7c45f809104d6238cd7c43eb5c38cd8121963a24f5bf38ce10104e054476f2104df838ce0543eb2938ce08219640429b76418c452b36f0408c3a00963b022800009638208c3a0a3b150a3b111f43fc3dcad41dab263dc99b024ad33dcbdb3dcad33dc99a02277f022a363dcbc802287800963e3fb6ba18bcf03fb6f00228fb3da7813da77e3da7803daa363da77f3daa350228773da7d33da7d51209053e822d3da8001208b53c6b5a3b54d03af6d738cd8d104d7a3976dd38cd7a37d4d00e9d0235152b0e9cfd3617c00097c00d952b35152f0d952f0c810b00963c0b95160096390a3b130a3b140942213473b70722f6064221024ad40443fc02499b032b2602278002277e00963f),
      (24, 0x3c6b5b104d813c6b5c3c6b5d3c6b28104e083c6b293c6b2b3c6b2a2c28753da8fb3da8753da8783da877491b7648151247163a48151047163947163848151347163c47163b481521)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80807 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 3, 0, 4, 1, 0, 0, 4, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80808 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 4, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80809 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 3, 0, 4, 1, 0, 0, 4, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x4d75d0324d8e50f6ec4beb5b2e95124f7587324e104e75bf4beb280227d32e95214d75d3324d8d4c76d74beb5a2e95132e95104a88b531bb1231bb1431bb1331bb1531bb110227810227d54a89052e951f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80810 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 4, 1, 0, 0, 4, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80811 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 4, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80812 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 4, 1, 0, 0, 4, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x5b87325b86b25a067e5a070d59b0590527251a94145827f2510996578c085688515688535688525688555688505688545586bb540e9f510909528e3d5392dc52a7261a947d51147d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80813 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 0, 4, 4, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80814 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 4, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80815 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80816 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80817 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80818 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80819 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80820 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 0, 4, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80821 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 4, 4, 1, 0, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80822 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 4, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80823 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 4, 1, 0, 0, 4, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80824 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 4, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80825 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 4, 4, 1, 0, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80826 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 4, 4, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80827 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 4, 4, 1, 0, 0, 4, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80828 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 4, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80829 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 4, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80830 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 4, 1, 0, 0, 4, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80831 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80832 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80833 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80834 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80835 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80836 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80837 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (88, 0x8ed9e48edb008d3daa8acc348c77518b55ff816cca8acc3074f67c89f1db8876148763937d1d4b7d1d4e8690d486cee086b245855cd57ff10f84d4fe8171f68173c983736d7ff11082619472d311816f3180dd1a7ff10d72d33d7e52e07e52bf7e52b97d1d4c7d1d4d7d1d4f70f6d45d63ae7ce3b5604de45d68c67b4adf72e7c87929327a64d0794b6c79504a780d2b6759de77710776f729754ddf73bdad675afb6759a472d2f274f66f73bd58675ac072d330714d2a70c9fd6f1098628eb9628ee36e05205c84c06d04916c87326bb6b0636cf76acd3c5fe0fc695d66689138675f26666b296582c4640507636cf6628c39615cf9604e08604e355fe0f05eef1d5d53ae5c83f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80838 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xb815ebb81665b81627b7464cb6e98fb5e9cab4d4dcb32e19b32e17b32e14b268e8b263cab1c6a8b268ecb263d1b1c6bb90d123b016c1a2649a911b8690cc93b0144890cad7ad39b7af87d0ae6716962dddad39b8acecac96353cab5ad09e0f80aa6c5596353b9f4caea82b14a82b10a82b13aa6e72a8354796353fa98d7ca0ed0aa83545a7840da684d78f026ea684d6a684cc8f02f4a5022aa40202a40203a30167a26e24911ba5a26bd59e2d9ca19b0ba0ef469f1b0892e82c911b9c90ad8990a787962de09e51259d96c09d94459c273b8f024b9b03da9404af9a83d98f02a39a83a1990488980150962de26bb076911bad6bb075636cae911bca97dacf962de1962ddf9500e565825f8f024c9404b293040a92d372911bc1908f6f8f02a4),
      (23, 0xb815c0c1e127bb2804c06725bf53c4bb2dd6601d30bb2803be282fbd95cabd95cfbd9578bd95b4bd95a1bd952bb81664b81626bc64ccbb2807bac5f9b9129fb9157bb91940)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80839 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xc40116c38c50c2801fc2801e)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2020
