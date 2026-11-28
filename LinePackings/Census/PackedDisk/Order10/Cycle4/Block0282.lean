module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0282

private def images : List Nat := [
  0x30804449517b446011d04cd6d100ce22a6c4c6124094f01187730809244a89c46011d064d2b730809a44a89cc201110549ed8aa4c1208033c46012124adaf6ce0672c0448c06121b079573611c98017230a08934407a88601209730679a80684c447a14c0414263c0449df2509910112711006521928bd246480e508d0038899c06b699d020269335638b0809a4ce58e445400c408ce0115003102338440198a7267199191501e81198e2026934163118047412b9b4c20111053e4d008ce441656c9f240951011879004821a2a63846011d06266b728809304889de892850200cd6115203902340c20110e54a0d11804639319ac440194864a0f3004823a4a64446011c864a0b0080441950734460118e54a2911804645527a4403408a4b99223a698016d30a2464c0a7184804249710676298474c0a818484b0809444a79e2e20269335638a4809bc4a69c40338888b15261133039423422c20249129e73004a23a2964e6c20229129e701131031423380c20229129e79288083c4869d8a20251121e78a88093c4869c104094f011870288083c4869e40128868a58e320409408a7b620230469290e328408c8897b44e302702312b891536012e30a245480c408ce138c08cc8c4ac4e2026c32d31130809c4cb4bc4c3026e22e08608044195283a246480a71848320408388a9344c3022e2266b130c07cc898ac440198a72632118047412b6ca44545804b8c2030898c8677aa00338829b1484004a21a4c7412464c0e508d011804821cb6c8c20111053db39220d708ab30046011d0625738004821a4a638061220e2ae6c62a51408af3008a945804b8c29913103142339644cc0e608d0041d3699654094464dc04c0c27008c11a4a44002341049bd4c100ce2224c54040230c89add04424d708ab3000a1226489d8e5224f808ad3000a1218499dd07426d418aa1000254906795b03004a23a296495093d022b4c00004a21a2963808835c22acc00008c11a0a43a645440c408ce030899b86b818460118e4cd709220a13880334440198a74a289a20a138803360a93048200cf009103126e6284401948649f08224a1388033402339049c14c0220a13880334c40099142a4f,
  0x508047c9276c102011f051db34424a138803348c9a5c05c0c201193119ea44002440869298e22a320310233a292024f129a723233029c6121420123249ded0091221a2a63802548868a58e20048531e78ce6e20229335634919370170308136122953ce3310025310f944ca1026d2262f138c092c8c8a44e3026b23229130c09388a8a44c30251229e9038c29ad10696244cc0c508ce330809444a7a4440198a74d31]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11280 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 7, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11281 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 7, 6, 2, 0, 2, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x49d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11282 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 6, 2, 0, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11283 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 7, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11284 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 7, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11285 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 7, 6, 2, 0, 2, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11286 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 7, 6, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11287 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 7, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11288 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 7, 6, 2, 0, 2, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11289 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 4, 7, 6, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11290 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 4, 7, 6, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11291 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 4, 7, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11292 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 4, 7, 6, 2, 0, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11293 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 4, 7, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11294 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 7, 6, 2, 0, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11295 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 6, 7, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x29d3aa50aa0c6d4ea951cd123947850aa346d5bd11cbcc29d32c5c6f40b8de9951d7f2511265c4000a8e68142a721b56f05475f8549b916e6c82c97ce5699e0a74df942a681b53a854733ca15378dab7917119e53a63c554b59427a61b53a64fadf4987fc9288af249e94472cac7cbb305d9541526e04465487355b8da9241526ea2a4db48568510ad092097c23e5d846d4880f2e291dc08e36a4387700d0e6ab61b524a352d44145288b88cd190990311fcc5c4680b88c816c8422aa5b048fe30a65fc13dc8224803446c0488294f0fe5661cc67035a0d060ca60c1948175e742a32c85465a098f7c131efc263de841b7c098f78131eec207d983c7b506d270071f54145458201c30403ae071f500a28380f17c),
      (1, 0x11cbcd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11296 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 6, 7, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11297 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 7, 6, 2, 0, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (35, 0x54760c8e5701f57222a35d8733254f46a11ccc8d39990a78a3b8ecbc19d4f153999086f38a8e05b31c0b62379d466c49f0d44079a88102395ce66301ccadbe1887bd310f7e6959b08e5711887af310f62663010cadc71887eb310fd8611850be2f517c5ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11298 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (88, 0x1f2e549b9c007cb9585d97847af463e5ca524c27a6e6f64dcdf48f60d524c2711194147af4a8f60dd48af32497cb4930969ba3ed3747d2497c94c528ca16b8942d70a6e7014dd20aa16b8d3737fa3d7e651c416a16b953b07a285ae44ec1e69b9be13737ea7a60e4dd1fc8f61fd3747ea760f24ec1e29b9bd53747c23d7e84c527e8f6205314a3a3d8a74c52969759cd24b5d23d71c4a1ca69413952347424976c1890148f5e352347523d81246d1e28acac91595822741c42a4468548910a914a0c66e42a4548319bd0a913215227191c663213290e305a15237418cae8548bd0a919a0c65242a4608548d106329a15238418cac80c924ff8a41ff149)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11299 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x662214a174e942e9ca6e6d32a3990a174ed37366b10ddd50bab0a1753d3b0ff26e6a14dcd6cc4366ca8eb12761f74dcd1aca757d37341310ddb50ba9ca174f542ea32761e94ec3e2c8ab998f35b310d97621aa2af34f942e9e2761ef622142bd3dd17a7bb30c73260277e853c390a787b013be429e12853c295e69e301582429ece853dd50a7b4214f76429ef8bd3dad0a7b611cb692396ce472da142e63285cc55f994ebd6c9142e62285cc350b990bb4ef88e52ea14b2650b98e852c90e052e1c0a574dcda0702974e052c05d7cc5a107070296ce052b2e52b74dcd1e9b9ab968406acc61b598c3ab420d4e05062cc63b5b27ecb318f568405acc604580230af2b995a7522505525562faa90759520eca9c0ce),
      (10, 0x198e78285d4d6621eccc43f08e5f4285d576639facc740942eb1331105)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11300 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x41944e8328d1b14c00da6d36937fed270c9065dea0cbbe1f2e9c9b9c287cba7b5dfea492ff23e5d3524c45b525b26a4b66a483a124c453525c7492ff09262213105b2620ce4dce1a9ba445373870da7014dce0a9b9c19a92dba620ba6a4b3ed49681310512620a36a4b68d496d53105ba620b86a4b7e98833da92e02620976a4b909882692eb462496ca60245ac048b10a92420c6fa42a492831bed0a9212152431919cc3210110e348215257418db88549350a92920c6d642a49c85494d0636ba15258418db67fc588ff8b19c09044dcee8702415373a5ad8ee9381206b64e0d91099b221346442ceb64e09910df2d8ee85b2702d270cda4e6aa5d7305b0ea4d023a5807888148200287a88725499d8d29ff1b6),
      (34, 0x1373bf26e77f4dce9c9b9d3d910a0b22110644222c884d59109b32216a644314c88701910c4b221bf42a736854e710a9caa1539642a83c8550150aa0aa1540642a82c85507d0aa0621540d6938ced27001a4e1a349cd6693682d26db90651aa0ca26)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11301 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11302 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (78, 0x8e5d43ae813663d2ccc7a6ca8ea73311c766239a547318a15398dab7b2a3a9a509eb5db63915a67b2b4cf8dc9e3db93c8b727932a398adc9e41b93c92bcd0875d07aeba0f8a13d3bae83a75d076af4ba5d0acdba159d23964e3e5d9c2ecc72498902232943cb8a86d49339ed5c715a68e5c109c569ab85b841f2ec4dc9c09b93893727156e4e28dc9c59b9388b72713191c64321324623f923d78b6e4e482d9039b9391091fc714cbd4dc9c8c4900723d80d6e4e4a1fcac91595e37b3d40c194e1832942ebef910761220ec60f1ee1b936c3682d66d05c6071f580a28300f17d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11303 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11304 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (68, 0x2a3ab047296dd73fd3ae7f63816ce702d8e007f5151d574dcd0e9b9a213733da6e67c645026d8a655b13b2322ae86455d2fe3bfd9141eb627626456dad8a639915b63f91225dab04853dc10a7b8a14f62429ec6702fa1729b4a6e6843817ce9b99e0e05d41c0ba65b2720c8ab9dfb35c3c0d217aa248f54495f43a73e0e497c1c8ef79e3db13c7b629bd2a3a74bb4efc8e52e214b2728542c852c94e0593ad93bf7aba74702c95e750b3c0a5c3816d2702da10a5b4214b693816ca702d91df58d214b65)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11305 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11306 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 6, 7, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11307 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 6, 7, 6, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (44, 0x2a3adc472b7cfab90951aea3d123117a844ecba441176b3b2e14765c2cfab8dc1176d8abbfc702da88e5729e8ab93d1574657128cc4289f575b32b3ab133fe0cacea44181a30b19e472b84fab919858fb3110d4656758ecb7b43c40587898b0d133a16077c2401584802d060f360c27e4185053eae39045db20747411cae6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11308 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 7, 6, 2, 0, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11309 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 7, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11310 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 7, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x462939)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11311 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 7, 7, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11312 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 6, 7, 7, 6, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (48, 0x96d4a92aaea640c2c4818599492671d5c76366c546cd8e92aceb255a0e4ab4149568092ad13255a210e34a21c6a0438d3c871a764ab8849572592ae488724990e491a1c922931619262c2e4ab89a1c95b92acd32559c24ab37c8dd4991ba8898a4ea4ab36c9567292ace323679240be6c817ce8f962f1d5d5a366e5c6cdcf438c1c8718690e30ba1c616)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11313 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 6, 7, 7, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11314 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 7, 7, 6, 2, 0, 2, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (10, 0x825edcaaba82097ab325cda524bdca49348eae3c2e224a604794bc7c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11315 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 7, 7, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11316 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 7, 6, 2, 0, 2, 0, 1] 7 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11317 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 6, 2, 0, 2, 0, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11318 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 2, 0, 2, 0, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11319 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0282
