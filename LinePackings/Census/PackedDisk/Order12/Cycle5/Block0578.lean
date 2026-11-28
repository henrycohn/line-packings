module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0578

private def images : List Nat := [
  0x30212b090bab4af10152a1911bbcad95a020510c229e7010c243157951f101046831d2b55690284475190b4d2715100328977327114a003209562acf800d6911cdaac69231c03285792291019c4609499da3495e8813604019cb00944619d1b4d35500549118fbc4e90388615a14449ab0088672213b556d10112a1a0fbb4ab000d0911cdaac69049020514e23227008949198fbc52b942e24180f511952380c54ec8a44e30388614256451ab0088e61a13b552b10148a1a51bbcad922e68080b71194042424180f51195022468080b71194922868080b711960088ca19d1bcd2b2280e832b2ba4672280c75a70aa4675004ca11d1bcce944a8251811611d7008c472995b4d310004a9118fac4e98a472bb2877a8805101793ea6645235a4759bac78b08098086155ca442ed724749b2c78a8809a4748b2c77a880b24728b2877a88051014646e674d2354ae022051619d45a4749bac78b0809101453ee6645236a0460560a23ad39284403e88332d1b308604dca122157a84404688332d304af569a0f2ac69742e69100d4095460094546e893ce37d00a246c664d23a480a23ee664523a480a23ec664523434c205e4e22a9143c4605e4c242ab758860560a1224d83ae69100d40954a3d402205361a17a0d2e9d98b81804b0d2e9d18b8180482c754bac79b08002c734ba878b080aac734bac78b0808bcf69aa834b08005882540cca224f902b76890b2bcf19029769a0f2ac697540c2266255a270584454dc8a32279500a23ec664523bc80a23e866452358d2eade1361006b38c404d8812a91ab980240d65091289df2baa856a04060095946e853ce37009464ee8544e39514022051619d692aa24100d819d6a2a424100d819d6546824100d919d6102d241a0fa34ab012a6828536a1f7012c672853821b51028891a0fbb4ab012aeb88c95c1b2532824100f91a17658c40468812a4fa5cc40458812a4f758c404d8812a91a494022051619d715de8900878aa8c121b2a00c55c2ee93cf68aa834b0800118eb08c9ac1729ac748bac74b080b2c728ba874b08092a8022051619d68aa824100d919d6a29802205371a17012ae608c9bc172ab4735c2c74b8801228a91811611d602a424100d819d4532824100f91a16032845184f922166444404ec833aab75580240d65091264c44055c8342eb7d1402205361a17bc94022051619d50494022051619d595d4022051619d53426eb080961154121b2b80c55c2ae740c40558812ad3201d3b2990aa46748e6cb55d15100654aa24100d819d648e6caddd151006201ccb2a70aa467552424100d819d654a8022051619d69514022051619d7,
  0x100a6522e9a46700886641d4b4d2b001c6800456a24a50980220d584aef5d4734d9d1610060188254116a49ed40a90900c55bacc2014cb08c99bab00104e332d2855694d4738d98f51006301c24114d952f1101067118bada71228166522e9a467201825190f942f581ae8900457aa8c81a48a00457aacc0104aa3992bc4e940a50b80c55baac010ce832b2bac690104a93290bbce901142430d783ab3100d0b110bac9afaac734ddd161006aa4738dd8f5100691a08a00457aacc129003309783ab340952b80c56c2ae14240238d6532a990910b80c55baac00940220d3742ad01a08900457aa8c00910900c55baac00910a80c55ba6c04a020510c229e730050911cdbd569011823291584aef9c4f54d98b71002008c462153b522f1224032895732d1009045198fa5a331008891a0fbd5ab009003289573271000c24114d951f100046811cdacd690100c72a70aa467100ca4118fa5a339a4768d58f510060101462a2e9a46702c734d5d1610060008251911a49ed100ca9118fbd2296101672a70aa467100c89114dbd1f1024738d58f5100612140248d6742ad01142438d7941b5201ccb0949accf12280e85992aa467011c682855921b7858c0138945326920194b09499c4ef959020514e2322714900240d663aab03882440d6a49ab15140220d3742ed1018aa1913bc4af22810931d4ba46734a002205562acf7400455588b4ce3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 4, 1, 0, 3, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 0, 4, 1, 0, 3, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2499e24c5d528c65524c5d322d3af27254526b2471164df104da30f7259256cc424c5da104e3223c5c122d3b422d3ae1a92f42196531a939d022801208c3d208c3c0a3b040a3b050a3aff1f43fd1f43fe1c453b1ee3111dab2208df701c45621c453c024bdd024ad51c453a024b2802499c019318052709022a380227831b4533024bc90192f10526c90527271a93e702287a0096511936bb18bcf4024b470228fc0a3b0317b30f166748024bdc024b27022a3702287916674c15d2ab12090614022e135aa71208b61164ed104db60f725a0e9d2b0e9d300e9d260e9d320098090d95a10098080d95a50c81140b95950a3b010a3b0209422308df720722f50642200549430443f6024ad602499d032b250193170227820227840192f0009652),
      (19, 0x104e351a92e32d27242d272301948d0194282c28762b36ef16674f135ab82a33500249f71164cb29d1f815d1f91666be1359960a3b261666b8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 4, 1, 0, 3, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 4, 1, 0, 3, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 4, 1, 0, 3, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x33c6f60192f30227d42e9599324dbe2f8e5d0a3b00313b19313b18313b16313b1a313b170193160227850192ef30870f0227d62f8e9e2e9597)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 1, 0, 3, 3, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x47164048151f47163f47163e3515164676ec38cd8e104d7c45f809104d6238cd7c43eb5c38cd8121963a24f5bf38ce10104e054476f2104df838ce0543eb2938ce08219640429b76418c452b36f0408c3a00963b022800009638208c3a0a3b150a3b111f43fc3d4ad41dab263d499b024ad33d4bdb3d4ad33d499a02277f022a363d4bc802287800963e3f36ba18bcf03f36f00228fb3d27813d277e3d27803d2a363d277f3d2a350228773d27d33d27d51209053e022d3d28001208b53ceb5a3b54d03af6d738cd8d104d7a3976dd38cd7a37d4d00e9d0235152b0e9cfd3617c00097c00d952b35152f0d952f0c810b00963c0b95160096390a3b130a3b140942213473b70722f6064221024ad40443fc02499b032b2602278002277e00963f),
      (24, 0x3ceb5b104d813ceb5c3ceb5d3ceb28104e083ceb293ceb2b3ceb2a2c28753d28fb3d28753d28783d2877491b7648151247163a48151047163947163848151347163c47163b481521)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 3, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 4, 1, 0, 3, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 3, 0, 4, 1, 0, 3, 3, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x4d75d0324d8e50f6ec4beb5b2e95124f7587324e104e75bf4beb280227d32e95214d75d3324d8d4c76d74beb5a2e95132e95104a88b5313b12313b14313b13313b15313b110227810227d54a89052e951f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 4, 1, 0, 3, 3, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 4, 1, 0, 3, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 4, 1, 0, 3, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x5b07325b06b25a067e5a070d5930590527251a94145827f2510996570c085608515608535608525608555608505608545506bb540e9f510909520e3d5392dc5227261a947d51147d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 3, 3, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 3, 3, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 4, 4, 1, 0, 3, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 4, 4, 1, 0, 3, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 4, 1, 0, 3, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 4, 1, 0, 3, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 1, 0, 3, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 3, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 4, 4, 1, 0, 3, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 4, 1, 0, 3, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 4, 1, 0, 3, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 4, 1, 0, 3, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 4, 4, 1, 0, 3, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 4, 4, 1, 0, 3, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 4, 4, 1, 0, 3, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 4, 1, 0, 3, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 4, 1, 0, 3, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 4, 1, 0, 3, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 3, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (88, 0x8ed9e48edb008d3daa8acc348c77518b55ff816cca8acc3074f67c89f1db8876148763937d1d4b7d1d4e8690d486cee086b245855cd57ff10f84d4fe8171f68173c983736d7ff11082619472d311816f3180dd1a7ff10d72d33d7e52e07e52bf7e52b97d1d4c7d1d4d7d1d4f70f6d45d63ae7ce3b5604de45d68c67b4adf72e7c87929327a64d0794b6c79504a780d2b6759de77710776f729754ddf73bdad675afb6759a472d2f274f66f73bd58675ac072d330714d2a70c9fd6f1098628eb9628ee36e05205c84c06d04916c87326bb6b0636cf76acd3c5fe0fc695d66689138675f26666b296582c4640507636cf6628c39615cf9604e08604e355fe0f05eef1d5d53ae5c83f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xb815ebb81665b81627b7464cb6e98fb5e9cab4d4dcb32e19b32e17b32e14b268e8b263cab1c6a8b268ecb263d1b1c6bb90d123b016c1a2649a911b8690cc93b0144890cad7ad39b7af87d0ae6716962dddad39b8acecac96353cab5ad09e0f80aa6c5596353b9f4caea82b14a82b10a82b13aa6e72a8354796353fa98d7ca0ed0aa83545a7840da684d78f026ea684d6a684cc8f02f4a5022aa40202a40203a30167a26e24911ba5a26bd59e2d9ca19b0ba0ef469f1b0892e82c911b9c90ad8990a787962de09e51259d96c09d94459c273b8f024b9b03da9404af9a83d98f02a39a83a1990488980150962de26bb076911bad6bb075636cae911bca97dacf962de1962ddf9500e565825f8f024c9404b293040a92d372911bc1908f6f8f02a4),
      (23, 0xb815c0c1e127bb2804c06725bf53c4bb2dd6601d30bb2803be282fbd95cabd95cfbd9578bd95b4bd95a1bd952bb81664b81626bc64ccbb2807bac5f9b9129fb9157bb91940)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xc40116c38c50c2801fc2801e)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0578
