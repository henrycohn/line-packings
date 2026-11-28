module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0182

private def images : List Nat := [
  0x52e61224f695708198810096551f28198810093559f4332c810093545f455e20232634d5c661a0a20052451f6bd5c34cd8022a27342440090da3eca50a0c200d775533a5e20232634adc60124e3091783575ad9c34cd8022a2700a1451116934efa01d2408d682cada0a0c200d672d3305220232634adc68aa60232a34ddc685dc34d58022a6771a440090da5e2a1a5d69d5903008a61a040091595dea8094e3009664d35802c8119d49acad902c8119d1aacada02365119348cef332220114fa5e4813a64019898de8a05a22332655d5c805a6233aa55b608702d36115489c6961a4400917a3e2a122860114fb466c002916115279c6903aa2342e55b6487029030916934abb024e30914834ab0024e30914834ab3398810093546f448e2cacecf51006201d3532d0aa46758e6eba6b161006142e4019cbaa66c8a8556101233ae93326201151b3e8812ac6011919a6ae54660232a34ddc603aaa2327748cf148e6e5d6d1610061214e3009664675558536101033aa9bc1c34d58022a6733a0a20052436f41220c200d772eb320191a2ace9a4673424a20054435f604ea233ae55b608b28536101033aa9ba8536101033aa90309571852442eb04660232a34adc6028536101033aa9b4660232a34adc62015671852441b52015781854449ed8da60232a34adc69809771854441ab7009781854449abb009571852441abb809571852441ab0009571852441abbc660232a34adc6122e4019cbace2c48e16aadd23008c122a401993b45ea012c811a0bab5f2122c6011919d56e102f044aa76956eb440da204e349652023662a6f38d35201f65522d38d33a5c0d9204e34165ab057710123416950ae4019d59a62c1228601191b4d6e1416033aa99d9840500d9204e34165012e61220daae6e002a8119d3595b01026e332b1495770445561012339699d855610103396981aa201153b3da801a6201151a3da8102e822a9179db255a20232634d5c6202765323548cef8d80da204e349658d8556101233969341a01224fbd14433a6201151a5da8202b663a6b48cf1a580d9204e341650326233aa55de08012e61224fab570b50536101033969bd00d9204e34165bd0536101033969012c8119d3aadb002a20232634d5c60026a2323548cef012a2342eb6be482022aa5de33b648bc4556101233969b44556101233969bcc556101033969b4c5561010339692022ca5e634adc6102a675a655a62c0026233aa55b608011e244aedaae069dc556101033969a5c5361010339690126233acbab6081026885aa569dea00aa454ae77a62c050536101033969054536101033969000536101033969,
  0x1224c3009453e36011503091793db512a8e3009664533b094e3009464533341d24080c22a97141157180a232d3055c34cd8022a271220c200d572e7601190408d674d75100d59221672cad142cc200d572d33919d44080c22a3715da0342ab9a5c4b1a0a20052435f4a090e200d68357301a0a20052435f405e6233aa55b608155a0342cb9a5c4b00958205253ceda89568180c2393310095b411253ced9de20232a34adc6011979204e34175008d7928946452f0115671852441b505620232634adc67190c2005455a33332881009153ef2342e40090d93e8a042ae309176957304a0e309176957515aa4019cb9a62c05aa8119d3595b003ae811a15595b21ae154ddd23008c6090e200d78557335a6201151a3da8349a01228fbc544152e6011c99adb0b89558180c23933152e6011919a56e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7280 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7281 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7282 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7283 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7284 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7285 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7286 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7287 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7288 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7289 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7290 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7291 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7292 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7293 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7294 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7295 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x11b0e40e369f0e36a010198b0e36a10f36990f369a0f369b0f369c0e36a20e36a40f369e0f369d0e36a3058b040c2a140c2a150d2a100c2a130b99600626c00626c10a12540626c209807f081ad3072a110626c30596e70498d603923d02022c01022b000024)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7296 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7297 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7298 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x16bced19894f16bce92d27b016bce616bcef16bcee2c8dcb1dbbb52b0de12a83342908d616bcea2881012430271e36b11e36b3278bbd24302b1e36b40e36af0f36a719895526030a138260252a21252a22242a0b1726df1526cb1526cc1726e01726e11526cd1526cf1526d01526d11526ce1526d21526d32302240202310202322209ad0202331fc1861fc1871b10781e36e31fc1881e36e821aa951fc184200bb41e36e21fc1851e36e11fc18a1e36e91dbbbd16bd7e1c26681726f816bd7f1526e91b3d0d1abeac16bd7a16bd7b1726fd1726f916bd8516bd861726fe1726fa16bd871526ea19894c19894316bd821526ec16bd811526ed16bd7d1526ee16bd8a1526ef16bd891526f0180e961726ff16bd841526eb1495da13825a120123),
      (51, 0x32c1413831ee37b72621aabf3608fa2fbce335ad58358f3d1489921c20bb1c26600e36b634a89d0e36b71c265c309c810e36b534aeac2ca0841c266533190a2914300626d432c1890e36ea319135308cf52fbd800626f22fbd7c0626f32fbd880626f42fbd830626f11fc1441fc1451fc14621aa941fc1421fc1431fc1472e43961dbbb416bce716bce81abe9d16bce416bce516bceb16bcec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7299 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7300 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7301 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7302 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7303 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7304 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7305 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7306 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7307 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7308 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x410b044030e43fb69f3d0cfb3d0cfc3e0ba33e0ba23c090b3c090c3c090d3c090e3d0cfe3c09113c09033c09043b09023a007f39b699)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7309 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7310 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (73, 0x5538e05a2e5b52b897590c7a52b89652b877472a8442b6ea4a0cf54dc189581135564d36573a99562f8a562f895551b75538c952b8c95538c75426b45426ab474bf1472a4e474bf3472a5053af15472a5252b86552b86852b86352b86752b86252b854472a855133c1472a5142b6e94dc18a5037264dc1414fb1ee4e2abf4dc1474ca65c4ca6604ca0bb4b2eac42b6b542b6b74b289d4a1c8142b6b649b02b42b6b4488ba3488ba2474bd8472a32464bd5462a2f39b6a742b6af45095544830a43026039b69e39b69b39b69d39b69c39b69a42b6a242b6a442b6a3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7311 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x541a524729856b938e1abe5047294c47298647294e47298747297847297947295147298a47297a21a98847294f4729886aaf8a6aaf8947290b47290c47290d47290f699ec7689f1921a8e547290e47298955385055386155386421aa99553860553866671f8255385462b3c155386855386355386521aa8521aa515538675538626612954728ec619bbc1abe534728de4728ed4728e04728ee4728e865077619894d6485c96389115e8cfe541a5a4728a0629e3b4728ac4728c04728ef629e2b4628a9619bc64628b61abe521abe514728e24728a14728c14728f04728e44728a34728c24728f14728e94728ea4628b7608a0f4728e74728a44728c34728f24728eb21a98956290e4728e543025b5f812343025a5e8cfc5d1c985c14725b0101),
      (6, 0x5538775538976dae5b21aa845538966c8c7a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7312 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7313 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7314 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7315 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7316 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x45094d45094345094c45094f6fb8663fb6e16ec1856ec143)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7317 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x541a6a789a6921cb9221cb7f774db2774d3b21a97a21a98a21a95176a6f174bd8321cb5421a90f772f1521aa525429fd72af5172af5272af5321a8eb21a8c321a8f221a8e721a8a476a6eb74bd8475099274bcea7389ad63890e72b19b712ca6708233)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7318 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x21a9867a9a5221a94e21a94c79be5076a6f276a6f476a6f374bd8074bd8874bd7c21cb5121cb5321cb5221a90b21a90d21a90c8c965e7898248b1ec78a1f1989495721cb45889472879c986acd3686ba99474b51474b52474b53474b547aa6b421cbf321cbf17aa6ab21aa5021aa4e7aaa075429f85429e17aa9e121cb3b474b397aa9f8856891474b3b7aa9fd7f2f527f2f517bcbd521cbd87baa2f21aa3284267c83bace7bcb2121cb2482e88681d2ac80aca67f319b7e165e7d18247c1bc621a8ea7ba8b67ba8b77ba8a921a8ac21a8c021a8ef21a8c221a8f121a8e921a8c121a8f0511e2b511e3b7a9a5a21a8e421a8e221a8a021a8a321a8a179be5179be5276a6ec76a6ef76a6ed76a6f076a6ee74bd8274bd8a74bd8174bd8974bd7d),
      (31, 0x7a9a6f541a67541a4a474b8f6b98f08d18f0789a6c21cb8f21cb91789d3521cb907a9a4a21cb7d474b7b474b907a9a678ee500474b7d474b917d1d357d1a6c7a9a6a53cdb2474b7f474b927d1a698d138e21a97921a98521a98721a978)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7319 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0xa888faa70f3d74bce3a72d5874bce974bcefa6a7b074bcee74bce65e8cfb474b45a5c957a43bb5a10dcba38de1a283344ca665a12084a0943076a6d49f990a76a6ce9e26d076a6d176a6cf76a6d376a6d263890b63890d63890c9d3ace9c52ac474b249ba67c9a6886464b219982247082327082319889026389049752a895d2a99675c395d2a89418d693aa11929ad391123d76a6c39016e78f822b70822c)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0182
