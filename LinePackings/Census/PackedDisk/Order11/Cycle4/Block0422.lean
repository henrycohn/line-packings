module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0422

private def images : List Nat := [
  0x1a02229c8a3270334081548a93e02401c6911955b802251864ae124494f8544569800821ae988ab3004031208729b59ca8a7a2022b4c00118a309d2442801200e3408c9ac4021a0e42db2a08043220a6be54100c442a0c7cab0ab9a8918aa10000111cc325709024a7a2022b4c01224a01214619c2549802228e3424853e15115a604a0e6a2862a84099009ac5833bd40341c460a745200e9b004345424020e6a2462a840121e05124665222455402424c339d00269320cec54dc04d22419d8a0124c1195472200140c4621d45480853e13115a60000e2094664910610128d52a79c6e9d4c403102545c021ab09890d5b00433a151224b60086a3a6244171550440310674c4603a745b2292aa91600829b8c804ea9744833b14c23814548c24454c9b8041560644dd53100c4095161140a3a623412d940d443c025168e998806204a8d60e3490d0094563a662028812a324285583c06694047304a3524880804352487416d742a62018812a7574d8021a2a1218021942a41127c48a05193119c983aac010d350906101159355179446042b36b92b2d402238d3532291180e9d1a98aca2500d4921d06967150880620cea92299b2805b8c2028467409493133ab8c403102544023399424e29519707081261114711338540b6984253088049c68559350880720d0ac9e81560d01965a2a2c010537190205112699e55c0049c046535e8a00925184e6a2140122e119556a24034e8460a2f522750122e4a98718055991468a58e04c8a30a1443da0911c232a904341330984a214f88260245c9530e372480ac262335620226c510f57418a8d00414dc64315370082ac0c820229a4d835b8ce98091a254c38e150126e4a98718814442462adcc0126e1194d82280156667113162802abd1221e2a63224055d311969a4542921e0334b26c0d443c025140411aae64a0b4a22a1564f019a50120650992451d2aa85043c066961571a486804a2980e80904ac94c732062028812a6202206712746291250ab0780cd2c2a814dcd0196520192128d5821c40398251a924420e918806204aa99d560810511120122c11954722401410451a54639d0012744a987180946204a71a1200a065110e652402494613208750d07304092888a30899ba805c0c264dc62028812a2c74e8021a2a121d0ab00434d4243124051d311a0b350049416c72460208d4731709a402231d4326705bab03100c40953,
  0x121a081a447556012086641537558454dd4026061008a138cc44293341a040a44551e01208e61955848ce98102a9150680ce209506511240814934cf2ae002284c3490ea4448901c681195599d50205022a4d2004a730d54c242011068324b750801299534d2e845849baa04acc212200512a6649e24400a248cca3e2a78880a20cc9b4d00205222a8faa1a23020a23a60611349b86b8180612e9371531600c25c2ae2a66c5224f8544569802201948a9277c952a3d10115a6008807326a49e34028928544f6a0d5338081408a934c01128c7293380184a2a428bd0601850a4dcb4b088849aea88ab300460424d42cafa00c293a04aa58a819c040a44551a600894639498ccc0111cc82933a80c283a64aa58a742ad448c550808ac1ae988ab3000814a9123cea608807298899e341100aa3d113b6422018a8a2677d0d0aa002749446008c708caa4112819c040aa4549ae008946194984806701028115268804341c862e54100864414e6ca800088e6194984aa66810281152798022518e4ae7003893854cb6a04ea4d8021a2a121e240144919948918a9ba804c0c28090071aa464d62018945218f940c0111cc825759004642a848cd8e849cd450c55080454a2ca012e30a0668102911547b0804d23219dea24951650097184c0104e3510b9c5e668102911548aa8c8a2422bcc08490d7544559814821ae988ab302b0435d31156600912800caab88c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16880 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 1, 0, 2, 0, 3, 1, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x62ca6831653014e3700a71b90211fc048776822b8520f5a4607ad23831691c18b48c0a728805394482170a40f214601669a021d2500ce92802e510017289)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16881 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 1, 0, 2, 0, 3, 1, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (85, 0x781f043bb69b9ddb4e0acda70518c572b369b9d643e8e518ae7119021fb6fc8fdb6dce232063f6df7388c820fdb7e0df07463f6db63624559ad498cd0acc26737cf0a2a2e1917e94c6d3e46369dd309620979498cbaacc25b5fa52c834c14e0ffcacd65e518c6728c6348059a0c243b4011646e07ad1294e0ef4acd5dc518c5b28c62e959abb4ab213a01668200b93a14e1018a318d801668427aa87935a73496f5364822e023a07991d827c885a1a4332e61cbd4610061bc7ef5023c8b231d2b108e5ea6472f514378a0d15b4990a45b546ad1a032820e148b6a0c569785ecb722c291315b4998a45b4c4cb1b224713311bd020806e0c3e52041d2d900dbd4c864bb9c2c689a14284a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16882 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 1, 0, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16883 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 2, 0, 3, 1, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x215fcbc7edb428284d41fb6c7a0553e4fcaf523f6d8e3ead6a80598d002cc667a232d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16884 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16885 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 8, 5, 1, 0, 2, 0, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (34, 0x116d598b4845b598c2fac60ea55cd3e4ae69dd56b567aae31ad52b5a8ad6acd55c62faa56b4d4c944ea48b284bb31928d66c93a9270a082564facda27524e534e26099471c4bb8f1a516b592063ec9031ef49b87b240c7612063a48e72754628b522d43a5125a1a87480d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16886 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 5, 1, 0, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16887 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 2, 0, 3, 1, 0, 1] 10 767 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x2c610697f067abd5ad65d325927d64192eb2fa975ae14bb2ad25dc56d70e31cb65932)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16888 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 3, 1, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16889 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16890 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 2, 0, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16891 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16892 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16893 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16894 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16895 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16896 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 2, 0, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16897 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16898 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16899 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 3, 1, 0, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16900 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 3, 2, 0, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16901 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 3, 2, 0, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16902 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 2, 0, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16903 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 3, 2, 0, 3, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16904 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 2, 0, 3, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16905 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16906 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 3, 2, 0, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16907 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16908 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16909 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 0, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16910 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 3, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16911 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16912 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 1, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16913 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x338d1359c660cce32fd669774b29ea2990d252c7284762166b074cc19840d0ac00668)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16914 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16915 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 1, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x8934d447c87ee54d1a329558593b866c49a69e48b205245901861194429ea12451d64f649568f90f9c3ca7d5ec92b0f649558794fa3d9255e4286472143218934d5449a5a63e43e51268e28934fdc49a7963870c51b560e8bc136c65d7062f04dd152a1a8a950ebd924962a542d152a188934b3bac9a2a20fc21107de387872dc3c396a18465f0a7a83843d57c185dddbe5f92f669cd6ec2034185d160c2e8f061746810b664105b16042d96da698d8025cfbfd8985f8d21cf669117d911abd9a3a5b30474f957647b349f3d9a441b30476f401047a0081b081a19e412ecf068dd732c1e3b976cdda03c4e00683758bb13a5a51dd292d4e5820c731c3d396082dc60a96e006826883fdb7cbf1dbb072ada49a16d24cfb692681b30526d67e1d6a3170308127da40b18d107ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16916 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 1, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16917 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x47331823998c69a68d76268daa3c106d4de67ec4d1af681bc2b50bfeda06f0e882db54416d9b33475430d1c2c4d1bf646464b1346f581e4c2bcb10b4e63448f94b157169591ccaa28e6553ad9de2d621bd24f0693564a35aa12cfd10954a884aa35425a1aa12cf5109542a84b4154262baa131554d45569cc09b1f2959a72d8ad4138d69ccb3f4d38f7a59de9d1e054290955f478151a212ee510976e86379f1f295da029214f84eee788ea53c1e8383136f37cbf21ed0576dd840583132ac18995e0c4cad0225cd8212e3c08973276e2b3394b987fb1c6cd979ee6cbcf2fb2c4f97af51366072e6a9b98e5818072c0bfb660731e80492f402486883f73c8340dcb02cce65f6e772edabb40a5a640b5131127797afe74bcff01cb036ee63f2072c0db4b41209a20fd0d107f2),
      (23, 0x5ca3b4ae0d8090c3468b8394ea3995491ccaa95b3a4b914769dbe3dcd1cb5bb6d5c27472d6e5b570aea82e5954172b87870ac3c3852ccd1c96668f7b13464c30d1b6c4d1b76268d8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16918 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16919 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (66, 0x32e98000a6555052d6f02965f2042d930216c8810b63e412c65b4d26388606c6d34c9369a647207bcf8427d0c8258dbc1a3871ce3958e72b5ca9754b66086db3045eda49356d249bb6924db26862f9343166cc14a640f78b2096298e71c7c73959635164db304d8d982846cc155c08972e044b950225c9c1947262963d310c0df86506cbda24e60cafe3084ff78328e7c02cace016572fe9edb7c2eff6cc0e0decd02ef230e0ce2e8c671738b38b95d9c5d08ce2e8a053317b38b9bd9c5d05762a6bba167a5d0ade2e8555f742ccd)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0422
