module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0501

private def images : List Nat := [
  0x644041514e32257b0ea9831cb91804b81848d66a79c6915d1250091a31c615248800cbbb984a8ee9831cb9180404d96218545220e8b0041514e32257122d451813611d0b300434dca12215552571100d41a0e8184092ee4451ed730043560a12257918404368455a2f43e91b09479b080700c2bcea8834ab700c2856e8934ab64ef1a00877a90271802656c822a33102069510ebacad708c0a4ee46452b808c0756c464d2b0128c708d3b416812254800cbbb9845525611010419cc71840856c4449ab8184045e44551ed75616310124094c408c084ac47556d009c6a1190b4d2a05994218525220e33ad58004d92144122d2800cbab9847188064ec25522965004359ca122137300435a0a1225544a8fb09478b080342d5700899b14285eab999c34b0801215460093b3a060128a9090fbb606009c6a9190ba66a8cc041514e321b79c404359ca121b59c404355ca121b72018a9bab689c6964d561101441a0e202ca8b27479c698380435a4a121b550ab6600934ba06009c4a9a0c4dd72b31541101241a0e64c0415150321f7639561101441a500304a3121444aee702a9991833c6ca901b779a8b2c502bc4041494e321b5756d3600878a902a44041494e321b7012f1a09477c9a8936eba9a034b880936efa09078a88012a88900cdbc1c4122d5800cb9b98475617310124094c81ad5700899b142201d362ac78d10220191b2a877c90271ad58004d921440104a33a0d44ab63020d909057d2ca1010d91a055d6cea32f1900877a9022315604dc811a15922efa09478b08040a57800cbab984aba17310124094cabad3600878a9027a2f1a09479b08020193b09478d1e81200654a8e232370104653290449f6bc2ab999c34b080740043564a121b740a9751813611d07580434e0a121b534002756ca23133a2a571100d41a0e01142a32c893cf16caeba9a034b880008ce9229782cad01196328557221284aeba99c34b080b42ab999c34b080019d62205162a92ac2eb999c34b080008d022153732d41008c41a4f552f0042ab999c34b0809b2f1a00877a9026caefa09078a880942eda09077a880b42ad909077a8802028a9090dbc1c612006552ce2323240a9250091b31c62014ca090fb4a06342d5708136114812257800cbab98412a97400cd941c401154608d3b3a0875a15310124094c100d042acf95184008d06115375a885525711010419cc1225750091a31c650912b0091a31c6011d6328558224c03297218525220e1225751814611d014257418145118eb38c08d6646246b83a57310144094c01848241d6532b2532971101241a0e02a5511010419cc0091250091a31c6,
  0xb0194218525220e70196218545225098196218545220e6580434dca1221564c04159503228f201568b27479c696588054682449e74d48064662559e78d88062666755639d48062622559e7bc48053e82449a748eeb93a0da18049b004159503228f8a14264ec023aa723a160315230914b38043560a1224d48d6da424fb18040120e908cbbd1a8856573100f4094c659541100f41a50231d6051503091275669b00878b1420120e32857921b481802756ca23269011cc808d5b4968a2142646c023a679d9541100d41a0e4b88064ea255a274b88064ec2552279b080726a685d6301193b09478d1e89b080b2622551e7ab8806266255a2774080626a255a67100ce9229782cadb3080a2622549e7b38806266255227a3080546e2449e753080a46e2449e7a288093ee2441a7b308054682449e7a490253ec023227202cc9c54eaa4678380435e4a1228d202ce64d50aa467b4d541100d41a0e9d40415950321af8d14264ec023927012f3a09478bda8acc0435e0a121ed655561100f41a50a4942646c0239279daa7729898100201206bbab26ac69122ed900cbac1c4b4c0415150321af01296518517a1b265aa9700835c246012f3708d55c1a8018906095375a88201899bac35d60681aed9004fa2144b3a69a00878b142b42a9700879b1420104a359cd442b391ad5808097118a201d3609478da880104a33a0d44af540a8d900cbbc1c4bc2a9700879b1420188c852577246b81ad570813611482028c708d3b416895e0672ea023123201cc808d5b496820193708d5b4168a2a5711010419cc95142646c023927100d2711978552a12006552ce23271010465399445a33201cc808cbbca8801046532d2451f171215031523091640ad451813611d012806652d0239331200495a8e3416d858043564a121ed655c4826e0349632020e908cbbd1a80188c852567246b201d5808cbbc9a801206732b2bac69008d042a97934afac2573100f4094c011c6ab270bac69b31541100f41a50b5267729898100223a1503152309161008e51911652f2532971100f41a50011d6131503225402a551100d41a0e0004a3120d44aae611d305950309149b2a9b80835ba06b3269a80835ba061280665e902393320194140d2521f78480435e8a121ed2020e32857921b4201d632855821b29400435e8a121ed01848259d4532330104a3599043ab3231d3059503091400948240d663a75b32a9700835c24648eb7831cb9180448ed5831cb91804]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (39, 0x17095d163e2315cdbd142fc2133c04133c05133c07133c06120df7120df811539c1153dd108aac0c46ab0c46e10fe3b10edf900d0d46080da2068e1c0c46fa0bd05c0ace140acf4609d38b07d38b08078207d38f068f5705f59104e98104e98003dd670254e90254d10254bc01036b0083d40082e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (66, 0x2e3d222c481e2e3da62c481c2c481d2da75d2c481b28d2342ad6242b54602557b82ad67d28d23c25577f25579b29534f2557b72557b625578025577e27523127523327523228d23827526125579925579a2557b42557b325577d25577c26c8b42557b524c0a321480621480723c5e12250cb2250cc2250ca2148052046ed1f48561f48551e3d381d37231c03851c03861b26f01b26ed1b26ee1b26ef1b26ec1abd891abd811abd7d1abd8a1abd8219935c1996c818932918932818932a19970a19970b189694)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (32, 0x269e73d69e80254e004f1f904f3ca0c46ac3c5a333b49d43a96ed3a96f0334a69334a6a0269e5396dd50254de38da11373c393618da3618d918996918996a35485534e4ab34e4e334e4e434e43b34e43c334c4332e8fb31401430f0c92f6d91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x2c49334eda8e4bf0c94bf0c1405c1b3ee9784bf0c64bf0c84dc29e25597b4c67354bf0c74a736848603d48603c47e1c447e1c102528149716902527d48606002528547e1bf3f476546e2bc45401544e2c44362a44255c741bd70406cfa3f22443ee96b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x516f6958ec54516fe25be6103136ce59493a5a6cb9516d8a59483958ead757226a516fed516fe356363455e49755e49542597e42596f516d8b55e49646e32546e324516f6a5445aa5345af4257a642577252dffd516fef516fe6516fe550d0bb4f610b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x419b1e419d76419d82419d8860a6c25d45db5c53b55eca115f2ad85eca105d45d85c53b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (66, 0x78e2eb78e2ec71eaea7eb9977eb9967dba327dba317cb1ed516ff0516fe75c53d27b2afe7aba79790b2478e4c978e4ca740fd473470f77d7be740fd373501f7645c8725be7725df675522f755230740fd5735013426b0b71eb10725be671eae571eadf7027126f37156d8fd66e2c9f6e2ca06d8fda6cab0141b19041b1a06b93286a9b1a6a9b186609ad60a6cd60a6d36609af5c539a5c4feb69a165654bf868302c6746886746896609aa5c4fe664e3a964e3a8654bf764e8c464e8c363e435622162610770)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x7fe40f81b4fa80b4a041b17a7fe4e27fe4ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 2, 0, 2, 0, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (66, 0xa84155a3dd72a841a0a7e0a2a6ed05a5b763a5d188a4d7672ad627a3d746a3d7b72ad681a271aaa1f7388a6286a061159f787d9ef3e99df8139ceaa327523927523b27523a2752642752638a62859b712899f1a999f1a79af16399f1a698631c97734424c0a584ce0f96f37423c5e095dd12945f9d946fad354f492046ec93735f92e4ab1e3d371d371f9103e990053c8fc8418fc8458a613d8ee9678de89a8c71838b674a8a628789f13188e301876121876122354f4486c7328545b684ce1e83be9f82f399)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 3, 1, 0] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (59, 0x269e804ef420254e104f1fabc73b00c46ad0fe3b2bbe2f6babd3dbabd3cb35a59b35a5a0269e6b46ddb0254df38da5e373c4a354857b964a9b87239b762fa354856b6735f96f389b470feb56f35b46dddb35c4032e901b27256b1f8432f6e58b03d84b03d83b03d87b03d8ab03d88aef130aa52b38a6273afa123aef131adc219aa52c8aca1d5ab469fab46a1ab46a0ab46d3ab46d28a627232e3e832e3e632e3e3aa52eaaa52c798631832e902a93534)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0xc3f4a2c3f49bc26e6a4c673402527f48608ac1569f3ee971c0f09dc0f09e436303bf6a4ebef39bbda3c5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x516fdfc5749aca6d70c57478516d88c57497516fe0516d8cc9f21ec5747950e546516d89c860e3516f66c77104c65385c6538ac5749852eff5516fe1c45323)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 6, 2, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 6, 2, 0, 2, 0, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (95, 0xf3f253f2b4d2f18f2df0cb92ef6459ef63cfeec729ed8adeece032ece02fece0057e913c7e913bde58ebebf24eea6204e9d626cc555277d7bde0dae8cc5f8ae853bce7f84de6f3e8755235755237755262cc5f88e5f198e5f197e5f196e4733de47345704ab16f5179e3c7b6cc5553e269e4e0dae76c9a9ccc5f8be1f12f133cea133ced133cefe0daafde59b069a111de5acbdfc20e0c469a0c469b0c46d1de59afde59e7de5b02de5acade59eade5b04dd6d71dcdaa0dbd873da7212da71e9d96e56d8c70cd7d551d8c70bd7d54ed7d54a755236d8c709d7d54dd6e13ad5b8fad4c646d3d434d4c645d3d42bd08992d28f3dd08991cf8f60cf8f4fd19037d08990cf8f5fce10d7ce10e4cc5554cb343ecd1896cc611ecc5f8ccb3444)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 2, 0, 2, 0, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 2, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 2, 0, 2, 0, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x73472af445e67353c973503f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 6, 2, 0, 2, 0, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x7347257353c7735038)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 6, 2, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 2, 0, 2, 0, 3, 1, 0] 8 190 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xcd21d8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 2, 0, 3, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 6, 2, 0, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 6, 2, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 6, 2, 0, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 6, 2, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 6, 2, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 6, 2, 0, 2, 0, 3, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 4, 6, 2, 0, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 6, 2, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 6, 2, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 2, 0, 2, 0, 3, 1, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0xf50b1ef70757f50b1bf50af5f50af6f50b1df50b1cf60c35f50790f60c34f50791)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 6, 2, 0, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 2, 0, 2, 0, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0501
