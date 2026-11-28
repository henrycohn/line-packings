module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1875

private def images : List Nat := [
  0x300509290475a8d100ca4424465a8f100c893a04552ed71015808cc5de480100e808cc5d648859d2310156a04a0185022152ab9963004e8224465aab11812411507d2cc100c883ac454aad01054538c895991010ce620509d9540008a151cc920d00104e65106859530080c548c475111612ca04dd4408d00118274eca41a151008a359cc92215300502594893995011c264ec642a91100c8259d092994100883598a941d50118a04dd4408d0000861518e82152711900595591848018448510a63a5710208238d2a2996612ce051538184801a0415e4e629141014833094941d60118e051538184812808b3886951910004a240c8a31d3010cc15a0ea29122018274eca41a152018e1515681912010466514883ad30088a359cc92215008865518e822575080864086a59d3b4e35609474b8800185025948939951280c448c475a91201c264ec642a910104c3490ab3a15011cc140d6a2912300448510a63a57100c44560e62a57200466514883ad30104c5490675a911014625988941d5101443510c74257008883598a941d5008864514c742570004625148839932004c5490675a910104a640c8a59d32004a640c8a59d322a2064ec8119d5b55cc98d2022a279aa35600834ddc66522a11017920ce6114074ec811a1574d36600878d142011cca09478da48a2ac243e4401a0d10086922977416da59f1500834cd8655df1a00834cd8601190908cb75a88710169a6aa644e365a6a1100fa20d01a5d0baea0349a55de0ea8d202326799d8aa46e0121e50184a64093addc955a33600834d5c6b454243e8401a4db0dd092ea0321a505c4a240d2a31c904c8c140d6a290f0508e32853b410d24d8e05955818480488e32854b410db82ad79a4359628bc1cca8d2022a6748dd0aaee0349a548dd0baea0349a563933b00878d142231d68080bac8c864c8055e903090f120046555283ae70184a64093ad9c975ab03100d9204a231d00595591848a29f1b00834cd8662a33b00834d5c6b2a33600834d5c60088c748d54de0b01048b45526d1e72598e0515381848aae0eb0d2023267bae0ea8d202326793d42456c401a0da3d4245e4401a0d93502856c4019cb732b0310179204a201d6609478d2480104664ecb83aa964c80756c811a0b83af23100da204a01046732cb942a975533600878d94264eca1100fa20d06468a11017920ce01194909478dde88d94ca9e6023923409f5900cdbae0474135600879d942008d28308ba25d7b454ca9e602392354675600834ddc610110911477de8cb326e310158204a20194909477de089b936600878d142ab933600878d942b3ab03100d9204a,
  0x12994410167c8d012256518148b08e10092a2906836cf011903284ebc914100ccb214474e91011d65184c8d112011ca15a0ca20d2925cba12036d8c001a4e22050ab156011c23560c52257008119914879eac0185372890aa5963004e9de04626ab81a5770809ab08ab2291609479b880a2acf900876c102a32d1500877c902b5251609474b880bca8b71a034b080942f43100d7a04a71a15600899d94265a6e310158204a81916708159b08a8399231017a204a719958004bbc904819d54004dbc9441008891a146aeee011c6159909215450914618179b89081a55708174b08a5522293ee0321a585566936e0121e5941d4310176a04a83ab2310176a04a75a6682ea0121a57566682ee0121a52004a619d69a6b07d2f1509079b080200d6a094c8be4840957800cdacdc4819d24004dbd14410094938c86ae1720053a99cc4aef0710099b2cb19e34b3a70310156a04a10092830c8a2dd700950920c475e8d0118693a02452eb20053a998a8a6ee2004ca99ca9a6f02014e808ccade48b4166936a0121e50124c32854b39108191270817ab08a01a0e22056a315200a8622152839960126a159cca20d0b5409991cb19e2c2326e059558184800ae62514883993012661598e8215401a4e22050b315400aea240c8a31d3adc09991cb19e2cb3853a00cb4c58474055b00cb4cd84b4055700cb4cd84bc0d5708099b08a8d91360947ab880bc1d23100da204a8d94fa00876c9029a991b00877d1029d991500877d1027da91509079b0808da93609474b880611ca05616408d2b2855618134b8909d955709874c0802004e820cc5de5401202655c642ad381015709893ceca71013b09893c68abca143100d7a04a200d49094c7de08ab8d3600898d942100d0911487de8cb328e310138204aab8d78004b6c904820d79004d7d144ac0d74004d7c944bc0d24004d7d14492057800cd5d5c401202659c642a939180fa090d2c6ca5080fb19112b69220051a198a4ceceb3990310159204a2004ca19ca4ced09180fa284d2c5162004c748ca4d617b40d3708154b08a0118674ec2442ab01186855c244aeb10092830c85ddd571013609553c6c861011b09533be88b41d2310156a04a70086832c244aab03096328549b91030812811c85d6cc118158110e6de4a0308e32856ac112118109110e6de8a2598a04dd4408d0848d5708174b08ab2054518128b08e239900595591848232ce0515381848038d4220568b152100cc5490475a9151016a184c7c910040ce220569b1545100cb184e8d11280086b31c244aab0094625988941d5ba5cb912036d0c00120c148ceb2914100909290675a8d,
  0x1896a094c9c5e800895b9a0e4adb26566a110167a0d00104ebb2a682d3300895b99cc9a57033ab3600898d942b322a11014920ce342f24004d7d14464e2a11016a20ce0090db9a4f2aeb0a5ded909055c0c03004f6ca888957701191b09533be88042eda1a4b2bd0201194518568bd12008d7a91d05a66c0121643046a3d530326a110147a0d0100917d10a99db7018949094c8dde800893b99cc4d57063a6a11016a20d060269a91c71aef0802eda1a4b2bd020104eaa98685d3320190908ce5de88201cc518568d1120091032892ab99620056a998a8cd2e0118e32856ac11253274110177a0d094174310177a04cb326a110147a0d0100c8b11527d22c6126a055d6408d0128087de26a34b3922efa004d3c5440104e6594685533201903284ebc9142018e32856ac112030898d2eb19df27326a11016a20d0bb22a11014920ce5c2a6936e0121e5308087c9b6a44ab01850991d75d52c9da2a110146a0ce3004eac2e464d2b008d4b11487c66c01195808ce5de487100b4dab068cf310092a590682daf55232110176a0ce85572310177a04c44e3560947bb88065aaa110117a0d265a2a11014920ce70086856e2449ab01850a91d25dd2c008d2a11487de2cbd1ab81a434b8805323411017920ceb223360947ab88055a2fa00876c90265a71500877d102b5233609474b880aae66836e0121e5b466253e80321a5a466253ee0321a5011d0328576c914b51ab81a434b8800118e32855bc112b4e2672ea0121a5710154c17699c6d0118683ac244aab33a15600899d9425005283086a25d762055900cfbae0414917800cd5d5c40204db9a4f2aeb02080f8d94869e75208119b14879eb703091b09533be8870813a914889eec04d89a91c71aef005e0da1a4b2bd0203897808d55b6481180f8a914696763004eaca04626eb01857a91d05a66c100caa2244646ef008d653888a4593]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75000 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 0, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75001 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75002 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (16, 0x53bfc8256a7c10f088075a9c03604281b01340beb1204c5d90262eb80d152c018dea00c6f40125078052f1801a76600d3b1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75003 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x6b17283d2e441ce15c0b5aa606b25b8319a9c16b5460b5aa5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75004 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x16e86806b668433b6b819db5b0b4d5f8638dfc2d35802ce2f4091ba88af83d0246ea42be0f3155c040a55e4c52af2229579414abc90a159502b8e4615d03513a62309d312012b8a2095c5004ae268875e504deffe25eaf3123c2608fdf74458dee014e2e08ea9f8477dc435b3121ad98a10ebdf06b6b9833b63419dbe70ced8c0676f9433b7c821d7870d6ce00676dcc33b6e219db7008ea9f0676820412e022097000fde8d87ef4683d7c3a19c3b90f5f088670ed83b71f61cb4d40de41106b6ab833b77e19dbbe0b5653063a2182d595017e9520bf461057181024364615c7260b565385740e42ba07610343f0918cd8514ab024634a1452bc01a2a28471ce8243af0014e38090ec204c8758029c6e12318c098c478474fa4243b1811d5400918ca0477dcc23bee8103446),
      (17, 0x35f0ec04ae250d3dfc033b73a33be4d0bf1d3025712065e3e4076ce516e8670c54f6062a7ae3153d916e8678c3db405eceb22ee2f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75005 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (15, 0x358b8c1e9b5e0e70ac1b6d260358b901e9b580e70ad1b76648dd55d41e9b6a0e72481b6d0483592d818cd4836ecab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75006 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75007 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 1, 0, 0, 3, 0, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75008 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 3, 0, 3, 0, 4, 1] 8 247 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x4127722093b8228e01912a080877c5c3c98221e4c1090992f8824682404cc11fb3bd8fba3bc7b721c3c98231e4bff8ee59ec772cf433bcf819de798ebd10473e02e38724c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75009 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 3, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75010 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75011 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (62, 0x9c3912704e93254c8913872ac8f648c704e9c38277091ec948dec9d86e691b36b4c09b39384d74e886a276c3481e91a40f50d1091a64cd7e33eeb199f7584c99b7e64cd8f336aa099669e4c99b8a64cd9431ad6d988f068c307964e0d0b306fca12bd8ecbf067c5e4b1329e53f97593c4a7c7d65ce4f12db1f59699014b3c80a58e2902bfbdb1594facaac52054e4e629e8201499398a3a7d6503bf127a820138767c9ae4124cf20923cecf92c65c49532e24905702406ac92076948f1ab2469da5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75012 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0xe473487597a53a26e29cc1270e42296710551)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75013 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75014 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75015 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75016 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75017 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75018 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (58, 0xefba401bcd07491e1da51b750efb6f277ddfa49e2d9248f105231b7e90cfca47c7f19df6fbd0e548e874bec46ab08a393b511aac1e8d56133f2268235582d1aac1a87293b465f4b21ca4f117bb048acd7d44a33fa21cf150e966a8654e1417c11a156e24fcb7547ceb1e42387ea0be09506e3f682f8243caef1a05c96d011a9c7ff3cd3f21f21f39580fcb80c7d10873e758e1ee1408f5a7b27ad3d73c5e181eb5164f5a8b67944a13c60fe1e2f0d0ef8782760e04)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75019 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75020 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75021 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75022 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75023 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75024 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75025 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x5df050aef8264cfba60bbe0685df03caef81e177c0debad4c85d6f8cae43491721a44b8116c5b48b42dc45516d231eb711505b48c3ada45d96bbddcb5deed33eea42d77bf96bbdf2b5df055aef7c2d77c11396a54b46b1159f90219f75d165eae66cee8d587a7f9b3d53165eaeab1ef8933ee992bdd5b161e9fcaf756e573aa22b784d15bc4e2ac454b4fe37a2ad2f193fa762aaf58954e2ebaa22aa5511550a7c6a253e350a9b2ac948c7cea5cbf45231f329191accfba5e99712a51f9b72606a6532e25a996dfb5179e9a85cf694123b09fc6d54fe7f227a847d34d0069a634033eea3a77887534d00c99739f4d31a2a65c5bd396a409b52844da94119f75cd32e2d09a68014cb9cf2698ce532e2d6996e2f33ee98a5d81912ec0e2981aa34bb03a25944e52ba8ba95deb7),
      (7, 0x2f16efd78b77c67dd725df048aef822177c144bbe087)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75026 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75027 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75028 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x5f8b4faf876557e2d34bf169d5f8b4caf8764d7c3b22bd1d81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75029 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75030 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x63b290b19bb318bcceec463b061f20c30934bd837b66c06fd3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75031 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x337ad318ba3b0cc6e8165e2d9b295799928d00c84158)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75032 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x78ee803c028e5e01470ef0f4277878abbb4e05dda6feeed3867769c231799eddae42eed721976b90c3b384f9d9c51015c73a75a71c0574fa5d58c08c5e66e703749b87a009c0dd28e9525574a92bb87a005c0dd1ae8d556746fc739e296dcf14a2e6caaf6be5f18571ce02ba09ce52af970f19e393ba41c3c676e0754a70f19f393ba51c3c67ae0754f70f19d3896119c7e30ae2584570f19cb878ce1c0ea98e075456ff09937b51b9bfc4dededecb6ea3343753e8dba8cd2dd4fa46e2337b713eadb88ce0dc4fac6dda9236ed4a5b5223eb5df106b205ba65b815a3e8f8d074ac6ca3c227f4f45b0c55cd7ce5c6a376281317f1ac7226996e306b205ca65b8d9a3e8ead1f46f683a5eb41d2e9abc5d0d475524af086b4f4d9da43b9e996f0168fa3cb41d3359f3506ceb645),
      (5, 0xf25d91792ec83c77781e3bb8c11d557)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75033 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (35, 0x4416a7e1ef0890e77f986b2fac31de1a18b1090bf63e857bbd425979e11ef6f07f24a836d4e41797ca09ea6903c2a6811f55405071a017caeff71e87f7b95bf6e901f9de1cfb731c7d331dbe5c3bdf1f07ac5e6717278d93dd6e6decf010f585773d6a351eb7b19e883a2f3c1d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75034 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75035 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75036 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 1, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (36, 0x8ef0d7c7dd44a3cc836e1e34a8fba90c7dd481b88cf4dc4fb58ef0db47786b63eea211f75118f328fc799451c3c5c6e1e2ce8ef10e45b7bee3817311b10c08d708bc6b84622aea6516df018cb41cc5b7bae2fc92518e4948bf249c5b7bda2aea3f14cfa889a2d5c4d16b225eafd116e40)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75037 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 6 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (30, 0x260dd1733632a9939254c5930660dc992f452a9720e715f8a2246c5d32d6494913753489bbea5987272bc24d95760c95f89e4afc50929757b945c89bf3b8c0afc4e857e27193b19dc9bd52a4bc54524752091b263489ba9642852f20c1b5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75038 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (52, 0xadb50e54d948ab5db9559722bac1c6bd5ee35aac97233270aeaab172d533b5ea6ca475256e5a8bbb8d41dee69ecb993270a999385453b6a9a9ad7294c43cfa5fc1f52814ce92ec7d4670f2a43353c8d92de8f478746724ba2f8545136a96866c8342f446a0b64f501d81e7fec693ecf9b9eb8764f5c38279eacf3b70c09db85fceb0d9272cd0b3966809b1a8d4e3d4a26fec5d35f39f9a74034d8d4826be2df34e345)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75039 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1875
