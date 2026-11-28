module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2507

private def images : List Nat := [
  0x52e61224a8bda5819881008e9d954819881008eacd56332c81008eacd5155e202326f38d3561a0a2004ebc914bd5c34cd903008a34244009175b68f50a0c200c895dd5a5e202326f38d2b0124e3090aa5e0dad9c34cd903008a00a145110675a4da01d2408c465a0ba0a0c200c8959cb052202326f38d2b8aa60232af38d3785dc34d5923008a71a44009105b6971a5d69d5855c0c061a040090e5d6578094e30088a5993802c8119c46526b902c8119c4646aba02365118674d2333222011534be9713a64019955a63705a223326f4957505a6233ab14956d702d3611424522761a44009105de8f12286011526bed10029161142449e703aa2342f34956d702903090455a4db024e309045520d0024e309045520d3398810096acd5140a0da4ae033965201d3532c2342a950a4fb2280341a5142e4019d26aea98a85561016448ce33262011554c6cf12ac6011947c66954660232af38d3703aaa2326685d2340a4f552e0341a51214e30092a59915585361014440cebc1c34d5923008a33a0a20056ac90d1220c200d495dcb20191a2ac233a693424a2004ebd10d04ea233af14956db285361014440ceba85361014440ce03095718565491004660232af38d2b0285361014440ceb4660232af38d2b201567184ca4910201578184e651128da60232af38d2b980977184c55110700978184c55112b00957184c54910b80957184c54910000957184c54910bc660232af38d2b122e4019d06aeb348e16aadc56c8c0122a40198e5ced1012c811a0e9aead122c60118a7c675102f044aaa79da5b440da204a238d22023662a68a3ce3201f655228934e3a5c0d9204a238d0ab0577100a448d050ae4019d06d669122860118a7c6d31416033aad2a6760500d9204a238d0012e6122127b6ab002a8119cc8cd651026e332aab4525044556100a448ce9d8556100a440ce81aa20114c4cecf01a620114c4c68f102e822a8c9c5e755a202326f38d352027653226755238d80da204a238d28d8556100a448ce341a01224b2bef433a620114c4c697202b663a6682d23a580d9204a238d00326233ab149577012e61224a8beadb50536100a440cebd00d9204a238d0bd0536100a440ce012c8119cc8ceab02a202326f38d350026a2322675523012a2342f34adaf2022aa5df348cedbc4556100a448ceb44556100a448cebcc556100a440ceb4c556100a440ce2022ca5e6f38d2b102a675a70695690026233ab14956d011e244af13b6ab9dc556100a440cea5c536100a440ce0126233ad14aead1026885aae595a700aa454af069de9050536100a440ce054536100a440ce000536100a440ce,
  0x1224c30090bd14f011503090ca5e4f12a8e3008895991b094e3008895191341d240815b308a14115718179288c055c34cd903008a1220c200d2bd5cb01190408caa59d3100d592204659cb142cc200c8955cb919d440810b308a15da0342af2ae69b1a0a2004eac90da090e200ca95a0d01a0a2004eac90d05e6233ab14956d155a0342cf2ae69b0095820466494fa8956818089308e10095b41066494f9de20232af38d2b011979204aa38d0008d79288875191011567184ca4910056202326f38d2b7190c200509515633288100969c54f342e4009155b64f042ae3090a95da504a0e3090aa5da515aa4019d06ae6905aa8119cc8cd6503ae811a0c9d5651ae154ddc56c8c06090e200ca95e1535a620114c4c68f349a01228b2bef1152e6011cc8a66bb8955818089308e152e60118a7c669]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100280 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100281 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100282 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100283 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100284 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100285 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100286 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100287 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100288 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100289 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100290 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100291 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100292 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100293 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100294 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x11b0e40e369f0e36a010198b0e36a10f36990f369a0f369b0f369c0e36a20e36a40f369e0f369d0e36a3058b040c2a140c2a150d2a100c2a130b99600626c00626c10a12540626c209807f081ad3072a110626c30596e70498d603923d02022c01022b000024)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100295 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100296 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100297 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x16bced19894f16bce92d27b016bce616bcef16bcee2c8dcb1dbbb52b0de12a83342908d616bcea2881012430271e36b11e36b3278bbd24302b1e36b40e36af0f36a719895526030a138260252a21252a22242a0b1726df1526cb1526cc1726e01726e11526cd1526cf1526d01526d11526ce1526d21526d32302240202310202322209ad0202331fc1861fc1871b10781e36e31fc1881e36e821aa951fc184200bb41e36e21fc1851e36e11fc18a1e36e91dbbbd16bd7e1c26681726f816bd7f1526e91b3d0d1abeac16bd7a16bd7b1726fd1726f916bd8516bd861726fe1726fa16bd871526ea19894c19894316bd821526ec16bd811526ed16bd7d1526ee16bd8a1526ef16bd891526f0180e961726ff16bd841526eb1495da13825a120123),
      (51, 0x32c1413831ee37b72621aabf3608fa2fbce335ad58358f3d1489921c20bb1c26600e36b634a89d0e36b71c265c309c810e36b534aeac2ca0841c266533190a2914300626d432c1890e36ea319135308cf52fbd800626f22fbd7c0626f32fbd880626f42fbd830626f11fc1441fc1451fc14621aa941fc1421fc1431fc1472e43961dbbb416bce716bce81abe9d16bce416bce516bceb16bcec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100298 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100299 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100300 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100301 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100302 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100303 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100304 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100305 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100306 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100307 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x410b044030e43fb69f3d0cfb3d0cfc3e0ba33e0ba23c090b3c090c3c090d3c090e3d0cfe3c09113c09033c09043b09023a007f39b699)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100308 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100309 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (73, 0x5538e05a2e5b52b897598c7a52b89652b877472a8442b6ea4a0cf54dc189581135564d3657ba99562f8a562f895551b75538c952b8c95538c75426b45426ab474bf1472a4e474bf3472a5053af15472a5252b86552b86852b86352b86752b86252b854472a855133c1472a5142b6e94dc18a50b7264dc1414fb1ee4e2abf4dc1474ca65c4ca6604ca0bb4b2eac42b6b542b6b74b289d4a1c8142b6b649b02b42b6b4488ba3488ba2474bd8472a32464bd5462a2f39b6a742b6af45095544830a43026039b69e39b69b39b69d39b69c39b69a42b6a242b6a442b6a3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100310 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x541a524729856b938e1abe5047294c47298647294e47298747297847297947295147298a47297a21a98847294f4729886aaf8a6aaf8947290b47290c47290d47290f699ec7689f1921a8e547290e47298955385055386155386421aa99553860553866671f8255385462b3c155386855386355386521aa8521aa515538675538626612954728ec619bbc1abe534728de4728ed4728e04728ee4728e865077619894d6485c96389115e8cfe541a5a4728a0629e3b4728ac4728c04728ef629e2b4628a9619bc64628b61abe521abe514728e24728a14728c14728f04728e44728a34728c24728f14728e94728ea4628b7608a0f4728e74728a44728c34728f24728eb21a98956290e4728e543025b5f812343025a5e8cfc5d1c985c14725b0101),
      (6, 0x5538775538976dae5b21aa845538966c8c7a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100311 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100312 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100313 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100314 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100315 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x45094d45094345094c45094f6fb8663fb6e16ec1856ec143)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100316 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x541a6a789a6921cb9221cb7f774db2774d3b21a97a21a98a21a95176a6f174bd8321cb5421a90f772f1521aa525429fd72af5172af5272af5321a8eb21a8c321a8f221a8e721a8a476a6eb74bd8475099274bcea7389ad63890e72b19b712ca6708233)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100317 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x21a9867a9a5221a94e21a94c79be5076a6f276a6f476a6f374bd8074bd8874bd7c21cb5121cb5321cb5221a90b21a90d21a90c8c965e7898248b1ec78a1f1989495721cb45889472879c986acd3686ba99474b51474b52474b53474b547aa6b421cbf321cbf17aa6ab21aa5021aa4e7aaa075429f85429e17aa9e121cb3b474b397aa9f8856891474b3b7aa9fd7f2f527f2f517bcbd521cbd87baa2f21aa3284267c83bace7bcb2121cb2482e88681d2ac80aca67f319b7e165e7d18247c1bc621a8ea7ba8b67ba8b77ba8a921a8ac21a8c021a8ef21a8c221a8f121a8e921a8c121a8f0511e2b511e3b7a9a5a21a8e421a8e221a8a021a8a321a8a179be5179be5276a6ec76a6ef76a6ed76a6f076a6ee74bd8274bd8a74bd8174bd8974bd7d),
      (31, 0x7a9a6f541a67541a4a474b8f6b98f08d18f0789a6c21cb8f21cb91789d3521cb907a9a4a21cb7d474b7b474b907a9a678ee500474b7d474b917d1d357d1a6c7a9a6a53cdb2474b7f474b927d1a698d138e21a97921a98521a98721a978)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100318 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0xa888faa70f3d74bce3a72d5874bce974bcefa6a7b074bcee74bce65e8cfb474b45a5c957a43bb5a10dcba38de1a283344ca665a12084a0943076a6d49f990a76a6ce9e26d076a6d176a6cf76a6d376a6d263890b63890d63890c9d3ace9c52ac474b249ba67c9a6886464b219982247082327082319889026389049752a895d2a99675c395d2a89418d693aa11929ad391123d76a6c39016e78f822b70822c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100319 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2507
