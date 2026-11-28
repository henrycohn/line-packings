module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0201

private def images : List Nat := [
  0x300558388a65a693080d8490aa5de51180d44a0eb55651180d9220eb556501853b31d0aaca930053b388a652291180bac1ccb4d253080dac10a95de550092408ce856ed33a081008c54ef434a04009146beca34a040090da3eca100d7a288e62671018577425469569342e4009126be8a342e40090d93e8a5a4706deb371006142e4019d55a66c142e4019cbaa66c03ac811a15595b25a46ebd67161006a0092408ce85d6d351a0122cf8cd4405a8c22a2f38d3304a86122176956e349a01228fbc544052c61224f6957005a2233ab3595a833ac81008c54e3434ae4009146be2a30055b408c74d2b84ae201a8b695e8ac1cbbc8c0121a534ae40090da3e2a1d6775a5cc200d0059ca2327548cf15090c200d075eb31da354cd8a200ceb5660239235b60603a165119548cf381009ab98ab4ce381a4c2004853ef5011558399699c69100d64288e656710289230916a45ed8ccea7dea961002008cc22914b3e330114e30912836f5300579408c7552b8da6d2bd0a100d4041c811a55bacad51013b31d0aa4675090e200d2836f550094408d095dafade6b1a5cc200d0b41cbac8c0121a5100d7a288e64d3151011a598e9a4670285371194b44e9bca8b6c0c2011c9009578191493cadba46e5d67161006b090c200d072eb30246e5d67161006b9011a298e9a46705ea2341ab2be4804ea4645233beca15a20232b34adc605e445522f38d2c05ea2341656be48a1011b298e9a467b8092408ce8556d01011a298e9a467008d45111095daf100d79208c5522f3c5ea9de8d408041180d942ceaa5656008e3091285eab0288fa4af069c693005361154b3e2902891652f279c691180d442cea4d653005161152a5de9600903091493eeb0185363ad0aaca901851a32ce9aca9100d241156a45ed10090419d4b4d6d100d251196a452fa4aef6a04601151a32d1510061224faa46e5ced161006b80903091493dabb90115328e9a467b00903091493dab010115328e9a46702a916100233a691416033ae9acd848b2d4510061224f03291510061224f1009371994b452b1c532bd18e3008a8aad36100233aa91cd31bd18e3008a100d4511969a62f332a2011538bec83326201151b3e885de13ab8c201189619c40091095e8aa1011532ce9a4675a46eaced1610065da13ab8c20118990088119d1b556d80088119d4b4d6d6c2b7920460114f5101363ad0aa467819c81008c552f210095819d69a56db3289710023426b3005371194b452b51011a32ce9a467a594f92040341a5b2a916100233a696caefa2046011518090e3008a65a7571a040090d95e8a63ad351006122919b2d1510061228f,
  0x1468c3008854aef01150408cc74eb78a46ca5e4f510068a46cacecf510068a46c9de8f510065100f952cc8a46761011552ce9a467652d1510061224f200d44094cb4e2f9a46e5d6d16100601191a284644aef61011a2ace9a4671009571a0895dab200537198aa5e293ddea9c68d408043080fa214cb4e253da747c54c200483c6747d94c200483da327d14c2004830055b388a646691180da4a0eba5650289165a9279c693080f9214ca5e25]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 3, 0, 1, 5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5297d0aa7040731e807310e0aa7030731e70529390d13950d13960d1398041bcb041bcc041bcd041bce041bd0041bd3072cfe00ae5a0b25a0042b2d112d8800ae550aa7050731e900a1cf1517da149fde1394fd112ee103aee1112ee2112ef403aef303aeeb112eec112ef3122f81112eeb112e790529090d139a041bd5041bd700ae60109fc60e9eec0f9f6f0f9f6e0e9eed0d13c3041bda074cbf08e36c074ca103a8ab09675503aeed0c5c8206be9705294005293f03a8f80529810529080529800b213c0b213a0b219f0b219d0acaa8074e94096753074e4608e36d074e6a06be9506be9605291305291205293c05293b042b3500ae3700ae3803a8bf00ae5800ae5f00ae5902a2c502a2c301c20b01c21600a1c800a1c900a1d100a1d2),
      (70, 0x114cb403a8b5114e8a0b22c21a872a114cb203a8a8114e880b2152188c1e19386903a8f61938910b21bc188c1d1749b703a8aa114e5205293e03a8f705297e0b213b0b219e172799174ae517279805293a00ae3603a8be00ae5602a2c600a1c600a1d01394ec072d351131b402a2c70b259b072d381131680b258e072d5d1131d80b22c1072d5c1131d3072d391131640b21510b247b161df51131671394f4072d5b1131d2072d371131630b21bb0b24ab072cff11313d0b24700529410529820b2493112d46112d771130ef112d4505293d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 5 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x290a68290a66290a6928c67f2745b2074d0706be9405293805293726302525a18625a185242d2a242d29232fc1222cde192abf1231be212f7f1231bd212f802002951f025c1e115c1da4ae1da4971c81ac1b87871b87851b8784)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (48, 0x309a0a3213f7343ebb309a083213f505297f0b21390b219c3185d43185d330a936309a162c1c6a2f89bf33daab096756052911309a142c1c682f89be05297005297c309a073213f900ae5702a2c43185e600a1c7309a132c1c6b2f89c200a1e600a1de2d92642c1c5e2ed3552d92622c1c5c05297b2d92612c1c5f25a18f2b09b62b09b42b09b52a05f72a05f62a05f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x368df8368df9350df6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (93, 0x545d9d535da652ed0051dd8f4855cb4855ca4855cd4855cc545d9e535da752ed0651dd8e500a20500a23500a264ff25b464d7d4adde34ef8244dd6134c5d824b5dfa4b5d204ac4a14855d4464d774855d34855d74855d04855d24855d54855d14ac4a344ed3b464d7f4adde444ed3c4dd5e54c5d834b5dfb4b5d214ac4a2368a73368a75368a74464e334753a0464e0645d4c14977af4354c1464e2f47539e464e0345d4bf4855d64354c0464e34475399464e0745d4be44ed394354be422efe422efd412eab422ea6412eac3933fc412f093933fa412f0a4002b04002af3a90463933fb412f0b4002b13f4d273ebd3438cd2f3d47073cb6a3394f4b38cd2c394f493bc8053703cb3703ca3a9045394f4a38cd2b3703cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6b2fd96b2fc46b2fc3649f0969becc6ace1f394e20394e2368b2be689db6394e2269c21f689db3394e1e651db667170a66bad2394e21394e1f6532be649f11633ebc4adced57e68d4c6d474c5ced5c1d935b4e9e5b4d3e5b31f85b2f8d62b6785f55e35f55e65f55e55f55e45c1d695b4e9f5b4d3f5b31f95b2f8e61f1bf464f274add8260f8245856134c5de3464ed84ade6157ed484c5e6156ed0055dda64b5e494b5d684b44cf5f5608464f235f560c5f56095f56125f560e464ed45f560d5f56135f560f5f560a5f56105f560b5f56114b44d05eb5744adcee57e6685d6d3e4c5cee5c1c335b4ea85b4d495b32055a2ef759ed3a464f284add8359ed3c5855e54c5de4464ed94ade6257ed474c5e6256ed0655dda74b5e4a4b5d694b44d1),
      (92, 0x5b32b15b32af5b32b0763eba6b4d3e6b4e9e6b4ee45b325575b67b6b4d3d6b4e9d6b4ee35b325673581c6f5d206f5dfa6f5cd66f5d686f5e49725d8f6f5dbe4b44765f56145f561a5f56165f56155f561b5f56175f56185f56194b447874b6086b4d496b4ea86b4eed5b326173581b6f5d216f5dfb6f5cd76f5d696f5e4a725d8e6f5dc14b447a6b32af6b32ae6b2dab6b31f86b325571a6846b31f76b32544632a64c44a146323d6f44cf6f44764632a14c44a04632376f44ce6f44756b32b170a5ed6b32056b32614632a74c44a246323e6f44d16f447a1518116b2f8d6e2cb46d2ef76c9d936c9b276c9c336b2fcd5b2fc46b2fce6b2fd45b2fc3689cc96b2fd26b2fd3689cbd6b2fd1651cc96714dc1529dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (69, 0x883ebc343eba5b2dab883eb0343eaf5b2dac83c02f77cd7d87725b77ced882dd9d4b5cd6818a2077b23d83c02677cd855f560577cedd5f56065f5607818a1f77b24286b57485b60884a5ed83c02d77cd7f59ed3b77ced982dd9e4b5cd7818a2677b23e7e402f77cf278071bf7dd81c77b2a67fc02777cf2a4855cf4855ce77b2aa7e402d77cf2844ed3a7dd81b77b2a7783beb77ce067cd3a07abbe677ce097cd39d783bee77ce077cd3997b0a737b0a727b0a747b0df8783bec7b0df77abbe7798df6783bf077ce3377ce3677ce34)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (92, 0x930b2e930b2f930b309207ab9207ac930b29930b2a930b2b9207a59207a69207a79406718d0fe28d0fe38d0fe48d107e8d107f8d1080910a9d9109da900ed9900ec28d0fdd8d0fde8d0fdf8d10798d107a8d107b910a989109d5900ed7900ec0900ee891092a930b42930b43930b449207c89207c98d0fef8d0ff08d0ff18d108b8d108c8d108d910a9e9109db900ed8900ec18d31388d31398d313a902d09902cfc8d31338d31348d3135902d07902cfb902d178d314f8d31508d3151902d088f98438e4e3a8cc6fe8e4e398d2e758d2e768a2a748d2e718d2e728a27f38d2e948d2e958a2a738cd0408b4d948b4dc58a1a798cc72b8cc7278b4dc48a199d8cd0aa8b4d958b4dc68a1a78899975899998899974)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 8 254 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x9207aa9207a4910a36900ecc910a1e900ec79207c7910a3a900eca958a36958a6a958a3a94072a9407009406ff94067294067091078d910789910b189108e8910af2910b139108e2910aec94069d91078e910b199108e9910af3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x96859d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 7 110 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0201
