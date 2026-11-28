module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0780

private def images : List Nat := [
  0x52e6122517b4ab8198810093b2a8f81988100959aacf332c8100959aa2f55e20232671a6ae61a0a200579228fbd5c34cd8601151342440090b6d1f650a0c200d2bbaa9a5e20232671a56e0124e30914bc1abad9c34cd860115100a145110eb49a7a01d2408ccb4165a0a0c200d2b396905220232671a56e8aa60232a71a6ee85dc34d5860115371a440090b6d2f11a5d69d58b8180461a040090bacaef8094e30094b3269802c8119cca4d65902c8119cc8d565a02365118e9a46733222011497d2f213a640198b4c6f405a22332692aeae05a6233aa92adb0702d361148a44e361a440090bbd1f1122860114d7da33002916114893ce303aa2342e92adb2702903090ab49a5b024e3090aa41a50024e3090aa41a533988100959aa3748e2cacec77a880201d3532c68552358e6eba6a78b080142e4019cd5d5338a85561008919d733262011498d9f412ac60118f8cd3554660232a71a6ee03aaa23270ba46748e6e5d6c78b0801214e30094b32335585361008819d5bc1c34d5860115333a0a20055921b71220c200d2bb97520191a2ac674d233424a20057a21af04ea233ae92adb0b285361008819d5ba85361008819d5030957184a9221704660232a71a56e0285361008819d5b4660232a71a56e20156718549220d201578184ca224f8da60232a71a56e980977184aa220d700978184aa224db00957184a9220db80957184a9220d000957184a9220dbc660232a71a56e122e4019cd5d67148e16aadcd91804122a40198b9da2f012c811a135d5af122c60118f8ceab102f044aaf3b4abb440da204471a4b2023662a7479c69201f65523269c69a5c0d9204471a0bab0577100891a0b50ae4019cdacd31122860118f8da6b1416033aa54cecc0500d9204471a0b012e61220f6d573002a8119d19acad1026e332b68a4ab0445561008919cb9d85561008819cb81aa2011499d9ed01a62011498d1ed102e822a938bced55a20232671a6ae202765322eaa4678d80da204471a4b8d85561008919cb341a0122457de8a33a62011498d2ed202b663a705a467a580d9204471a0b0326233aa92aef0012e6122517d5abb505361008819cbbd00d9204471a0bbd05361008819cb012c8119d19d56d02a20232671a6ae0026a2322eaa467012a2342e95b5f22022aa5de919db2bc45561008919cbb445561008919cbbcc5561008819cbb4c5561008819cb2022ca5e671a56e102a675a6d2ad310026233aa92adb0011e244ae76d5709dc5561008819cba5c5361008819cb0126233ac95d5b01026885aab2b4ef00aa454aed3bd310505361008819cb0545361008819cb0005361008819cb,
  0x1390c3009092a97058936184a821d5a024c22ac883ce361ac8100959aa2f331ca2005582257b2a20232671a6aeab26023ae71a570b55c34cd8601151addc34cd860115101053bd188819cb00893b38caa32299da20232a71a56ebd220232671a56e121ca200d7ab271b5220232671a56e011d2408d4b416d33a040090b6caf433988100938aa9720153732c8a44e32029162ac893ce381a4a20057a21af10215619c895d650104fbd1468224d1224c30097a29f10115030914bc9ed12a8e30092b3229b094e30092a3229341d24081661154141157181251196055c34cd86011511220c200d7ab97301190408d4b3a6b100d59220cb3965142cc200d2ab969919d4408166115115da0342a55cd2eb1a0a20055921afa090e200d2b41ab01a0a20055921af05e6233aa92adb0155a0342c55cd2eb00958204c929e7a895681812611c910095b410c929e79de20232a71a56e011979205471a0b008d79288ea322901156718549220d05620232671a56e7190c20052a2ad133288100938a9f7342e40090b6c9f4042ae30912bb4ab04a0e30914bb4ab15aa4019cd5cd3105aa8119d19acad03ae811a13aacad1ae154ddcd918046090e200d2bc2ab35a62011498d1ed349a0122857de2a152e6011d14cd6db895581812611c9152e60118f8cd2b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x11b0e40e369f0e36a010198b0e36a10f36990f369a0f369b0f369c0e36a20e36a40f369e0f369d0e36a3058b040c2a140c2a150d2a100c2a130b99600626c00626c10a12540626c209807f081ad3072a110626c30596e70498d603923d02022c01022b000024)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x16bced19894f16bce92d27b016bce616bcef16bcee2c8dcb1dbbb52b0de12a83342908d616bcea2881012430271e36b11e36b3278bbd24302b1e36b40e36af0f36a719895526030a138260252a21252a22242a0b1726df1526cb1526cc1726e01726e11526cd1526cf1526d01526d11526ce1526d21526d32302240202310202322209ad0202331fc1861fc1871b10781e36e31fc1881e36e821aa951fc184200bb41e36e21fc1851e36e11fc18a1e36e91dbbbd16bd7e1c26681726f816bd7f1526e91b3d0d1abeac16bd7a16bd7b1726fd1726f916bd8516bd861726fe1726fa16bd871526ea19894c19894316bd821526ec16bd811526ed16bd7d1526ee16bd8a1526ef16bd891526f0180e961726ff16bd841526eb1495da13825a120123),
      (51, 0x32c1413831ee37b72621aabf3608fa2fbce335ad58358f3d1489921c20bb1c26600e36b634a89d0e36b71c265c309c810e36b534aeac2ca0841c266533190a2914300626d432c1890e36ea319135308cf52fbd800626f22fbd7c0626f32fbd880626f42fbd830626f11fc1441fc1451fc14621aa941fc1421fc1431fc1472e43961dbbb416bce716bce81abe9d16bce416bce516bceb16bcec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x410b044030e43fb69f3d0cfb3d0cfc3e0ba33e0ba23c090b3c090c3c090d3c090e3d0cfe3c09113c09033c09043b09023a007f39b699)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (73, 0x5538e05a2e5b52b897590c7a52b89652b877472a8442b6ea4a0cf54dc189581135564d36573a99562f8a562f895551b75538c952b8c95538c75426b45426ab474bf1472a4e474bf3472a5053af15472a5252b86552b86852b86352b86752b86252b854472a855133c1472a5142b6e94dc18a5037264dc1414fb1ee4e2abf4dc1474ca65c4ca6604ca0bb4b2eac42b6b542b6b74b289d4a1c8142b6b649b02b42b6b4488ba3488ba2474bd8472a32464bd5462a2f39b6a742b6af45095544830a43026039b69e39b69b39b69d39b69c39b69a42b6a242b6a442b6a3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x541a524729856b938e1abe5047294c47298647294e47298747297847297947295147298a47297a21a98847294f4729886aaf8a6aaf8947290b47290c47290d47290f699ec7689f1921a8e547290e47298955385055386155386421aa99553860553866671f8255385462b3c155386855386355386521aa8521aa515538675538626612954728ec619bbc1abe534728de4728ed4728e04728ee4728e865077619894d6485c96389115e8cfe541a5a4728a0629e3b4728ac4728c04728ef629e2b4628a9619bc64628b61abe521abe514728e24728a14728c14728f04728e44728a34728c24728f14728e94728ea4628b7608a0f4728e74728a44728c34728f24728eb21a98956290e4728e543025b5f812343025a5e8cfc5d1c985c14725b0101),
      (6, 0x5538775538976dae5b21aa845538966c8c7a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x45094d45094345094c45094f6fb8663fb6e16ec1856ec143)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x541a6a789a6921cb9221cb7f774db2774d3b21a97a21a98a21a95176a6f174bd8321cb5421a90f772f1521aa525429fd72af5172af5272af5321a8eb21a8c321a8f221a8e721a8a476a6eb74bd8475099274bcea7389ad63890e72b19b712ca6708233)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x21a9867a9a5221a94e21a94c79be5076a6f276a6f476a6f374bd8074bd8874bd7c21cb5121cb5321cb5221a90b21a90d21a90c8c965e7898248b1ec78a1f1989495721cb45889472879c986acd3686ba99474b51474b52474b53474b547aa6b421cbf321cbf17aa6ab21aa5021aa4e7aaa075429f85429e17aa9e121cb3b474b397aa9f8856891474b3b7aa9fd7f2f527f2f517bcbd521cbd87baa2f21aa3284267c83bace7bcb2121cb2482e88681d2ac80aca67f319b7e165e7d18247c1bc621a8ea7ba8b67ba8b77ba8a921a8ac21a8c021a8ef21a8c221a8f121a8e921a8c121a8f0511e2b511e3b7a9a5a21a8e421a8e221a8a021a8a321a8a179be5179be5276a6ec76a6ef76a6ed76a6f076a6ee74bd8274bd8a74bd8174bd8974bd7d),
      (31, 0x7a9a6f541a67541a4a474b8f6b98f08d18f0789a6c21cb8f21cb91789d3521cb907a9a4a21cb7d474b7b474b907a9a678ee500474b7d474b917d1d357d1a6c7a9a6a53cdb2474b7f474b927d1a698d138e21a97921a98521a98721a978)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0xa888faa70f3d74bce3a72d5874bce974bcefa6a7b074bcee74bce65e8cfb474b45a5c957a43bb5a10dcba38de1a283344ca665a12084a0943076a6d49f990a76a6ce9e26d076a6d176a6cf76a6d376a6d263890b63890d63890c9d3ace9c52ac474b249ba67c9a6886464b219982247082327082319889026389049752a895d2a99675c395d2a89418d693aa11929ad391123d76a6c39016e78f822b70822c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (90, 0xbc1bbcbaa8e8baa8ecbaa8eebaa8edbb9295baa8e0baa8deb7be53ae15a9b3a6e9b3a6eab1a6f8b1a6fab1a6f9b8bd7fb8bd87b8bd7eb8bd86b8bd7b4ca668b1a6feb1a6fda43bbdb8bd85b8bd7ab7beacadbd0db9c396b8bce8b8bcedb8bce7b8bcecb8bce5a43bb4b8bcebb8bce4b7be9dabaa0bb4aa22b3a6ccb4aa21b3a6cbb3a6cdb1a6dfb1a6e1b1a6e0b6196093aa10b59254b4aa13b4aa15b3a6c1b4aa14b3a6c0b3a6c2b20a0fb1a6ffb08e96a088d6af95a9ae20b67515da6fb8646fb8616fb8606fb8504e2a993fb6e83fb6e33fb6e26ec1886ec1876ec184ad9078ac8bb46ec1864e2a956ec1466ec1456ec1426ec1444e2a94abb0273fb6b33fb6b1aa0bbda9998b3fb6a03fb6a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xbf8776be05c9bd9f82)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0780
