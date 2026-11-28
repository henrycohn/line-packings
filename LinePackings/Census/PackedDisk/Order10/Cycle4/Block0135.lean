module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0135

private def images : List Nat := [
  0x7808a4098684e0022902619d350910201a674e024388059992308049c1487b54c2023233923619d02010254e0243880699735008c409c684d02011c65325148e4f8b144019238be6c510062020a9bd8919dd3120c05119101046521d09b4ce0098442a51010468218e9ade7945aa490022020a7cd0d38c8062a3243ce32020a6490f38c80629d2444e3838483014464c4e0190462a138b0043094874e0a010464b24e1a6517b166010698cdec598041a5f193166010d072c041a66c8204a3018474e6e120c051191920ce10164645d23304049150338044098a8cd923388040951748cc101644c510128c0611d3600c2741125958030a6e441653b6507a9020106b8cd2e69804898026110a93da23011023a6b900c263910596603098e44165900c28b10e5962030a6c439651be504b1440186f8c92c51006818404288c93de79b5502a04079e4d540a81020e120062ae6c78e2964cab302277b5522a040881447c90d38e40511f0434e36ccce10124541b03384049152828041192c9ba6600984429f103993225633c5d3334022a20a740cd008a89285043c043aa4c0408a120ed9b852544043b12e70d2b84cad3020e330404915269df192924009a793e0a49002030462216e9c1278bd932a84014a0d018ab4b9278bd922a840718026110a8cd805123243ce388d2b74cad302461010a2322f440ce101646480783daa4900201df16a924009d33304049150038cc1012454000511f0434e3120047194c8cd239add12b4c00088a732513a44e0190462a3348e2b74cad30180511d2444e3018026110a7c4005119043ce3038cc101644c4077b5312a84079e6d4c4aa10102301b023a6b301027415269404128c88c9ed808c05b88c9a4060098442a0f0384830144644023010e2322b000c263910595c60098442a51000c28b10e595cc010c2522133b5f28a902011b133840491521a64f83166011638a5d33b08058e29748ec201d13304049152128048198e4cdd33304059131010c29b9106ac04309d0449ab128044198e8cc480194473271508808b0ce9a5238bd733b08058e296ccee201422018e34269740483014464c043098e4426b120047194c9440430a2c43a6b,
  0x11511192c9ba4e48d903a88083923648ea2020f48d923a880121d1201666480454102619d3041447cd0d38cf27c5aa49002310028a9126bcc8101b222a2f6008a309e884cc0121847aa33100ce5126c4c5c664440491529998f10124540c201208549ed300486124a7c5c664c40591311220f010ea9304893c043aa2c11006429928bc40331048a9f330804721509b5c2440c05119311804439928ac46011cc54a29118048b1527a4f07b5522a0409890e20166640c400a6c429f1310027310a9440e3099244165030c28c90e594c400a2c42a4f138c05c08c9a5d148d923a8807a8808c8cc48e2f48d923a88093d23640ea2000f48d903a880008ce512086ce0a201f233123028807c0cc48c0f48d713b0808bd235ccec200c2011d05224d0008a409867444401a0862a4f008cc511c884c4401a4a73229118048218e9ac460126e53229308049b9488344033a48611516c5e754c69201e24408059992331d1101245497148dd33b0805c523748ec2014244080699d2]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5400 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 4, 1, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (36, 0x132eae28346c4cbac09121911801e2067043ccdf81c8230f33801c183c36e2f039e47073c900e79100e3e606166a0540da0720900e3e70503780b055a140de426d000307cb0834440e78e8183da01c7ca060f940aa4e41114f01c7d00203320308b4000690000d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5401 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 4, 4, 1, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x398cda711890e63381f40f03d005e4b7e60ca0a61e5ad3344e2a674778f278401c82825bf2e650518ca0a51de5aa3bcb84689c20d138b1606253282907419c4e83391d06542c0be471189ce633a9cc674388c547118a0e633b1c462c388c567118a4de0051460893283a063831cd948b19d5153525124b8214ca0e718e0c634521a6747ac0e41292e0843283966382b8c13ea17a9042de2ae5dc52cb78ac16060c2b629455c3a836e301242dc2985245181ac7cb3c1242df27bc903e59e4980b312e0641f2cee490b6c8f92111f1e419e2f445c3d08594510329909b3f63d8e905aa41841a541f5d423d8cb40e3e58e9a221c3c742d52106e2910b502d038fa635c6f8678bd8c72fc17621203081c5aa3f8ab0ed),
      (96, 0x16a05e3714793c3ec8b4bb44e0fe80721240e4138dc4414e0fea9a9e0c7b0b68b547d1b8a4c2d52046e2918b502b038fa4711ab0e637d1cc6f8388d5c711ab4e637d9cc6f9388d5e731bf4e637e21c5f04c0d66981ac8e63851cc708388d6e711ad4e235b1c46b4398e16731c252c35ca586b8480e18941a05261dfa4c3bd49877c930f00e63ba9cc776398eee901b9d20371a3c09047811e8f02391a03823406d32829a7796f0ce8eca15071141a3865051cca0a59de5ab3bcb865e9bf91490e9941494424568848b11091aa1c5f125c0f265073cc70641a291033a3d08540d45068c92e078328394650730c7057a099402f4df65e9c090290c1941cd3fa4447f4890e23111cc66e398cd8711884e23119cc66f),
      (96, 0x132ebe265d845a80f8b4bab1411fc2834684cbb0099762572e00ae5c0592015b2c01b6480588a485cfe911b1c01e118012c4b89c7b0238b500e16974607212c0e41497a8f31ec0343d7f99874a18b4ba2608fb8bea3c1783101d06733a0cb0bc17bd754c80f63c116a90ab9baac7b1b98b502e1697660721200e41317a8f21ec49c3d856d353c12f060a3a0cce1b71747b1ef8b547c5d53843d8f085aa402e6e9f1ec7f8b9ba807b1ba8b502a038fa2b659a16b49bac01a359065eb20cb96013e2c83685906ceb0068964196ac832c5804fcb009f5641b4ac027b5804f0b009dd4404e2ac9921411feae5df5564c18a08fd569c30ab264c0e4252a59af5204a4a6059d48128a800da510136a003645aa430dc51f),
      (13, 0xb500416973c2824005068eab9745572e8c2d2e759c4382b96f54524348848b51091cb345ee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5402 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 4, 4, 1, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5403 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 4, 1, 0, 2, 2, 1, 0] 8 190 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (43, 0xe80f19d41d9ba03c7740780e601b8202a2b746446e8c90dd191dba322b74646388bea7117dce22fb1c45f82c0c0e1014dc202a7858af3709d6ce13addc2509b84a12728f6614535daa59fb54fbb25a536e31409c275c384a14021432df0319be06a3746406d80e6d90779aa17434c7cd6b8222d50ba5a63e7b4006e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5404 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 1, 0, 2, 2, 1, 0] 5 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x3b430e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5405 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 4, 1, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5406 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 4, 1, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5407 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 1, 0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5408 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 5, 4, 1, 0, 2, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (63, 0x100339dfe162c004058401df0803f216b98400e307e8255001315f000ac2d68d85ad18f01ec1de7da408ce58008030803d2006724003ff8401dd02339e046724004c37c003b061a220871cc10e36811c610238ba00260bd0fbf7a1f7cf43f09e87dc3d0fb77a1f72f43eede87da3d0fb27f8594ff0b25fa099bd1b8f79ae60fa38d9f471cbf412b7d099cfd04c9f4269be00167c0028f62f85dedbc3bdb777a3708f46dfde6b39bcd68c780f62f01ebdde7dcbbcfb7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5409 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 4, 1, 0, 2, 2, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (61, 0x4c00f496003b0210065c1654084c39202673003be600774c00fc81080b2e0b16041ffcb82c996002f2c00525800b4b001595000d041336480924104d382099d2404ca48095c084c59202550213065186fbd056592022d270599e82b247839e92022b2404364587a48311e85ace6ef3eee3c3d74787af8f0f631e1ec23861ebbdb847a36eef46de1e6b46bbcfc2779f7d1bc3d23012245c0958713991468b9e8dbdc4da2e8884891103561c4e7c3052a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5410 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 4, 1, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5411 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 4, 1, 0, 2, 2, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x5006887e8248fa1335f000bcf80069e987af01eb9de7dc3f41157e821af00e79de2b24ecbe1779f7efd0459de2b2ce01669a93993602566a4e7ccc52a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5412 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 1, 0, 2, 2, 1, 0] 6 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x4600d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5413 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 5, 4, 1, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xa48fd6f46e3ab830a5685edad0bd5582b8aae603d247bfa48f7b491ec6923d7d5166c7a36f93003e66007bcc00f89801ed3003d658010cb001f9600412c007a600804c00ff9801fd2c003258005cb82cf92023b2e0b125c1664b82ce8108052e0b1e5c161408404970583020ffa0426449012792026f2404ea042624084c992023f24048e042654901229801f55303f26007dcc01019600532c00aa580084a30e19801e73003c6600794c00f09801fb510412042034b82c39705972e0b360420040840797058d2e0b0204201cb82bf8107fb2c00624809349013692027302131a48092c9013581098502131e48090ca30e09161f322c3da45879c8b0f5a703334c0252944d05247c2a48f814768228a11150c08b),
      (30, 0x2c4501d88eb1a48fd55a17b2923de5247aeb1140502339a04671d5c8cdb114030238ca04719c08e2fb098ff491fb604674570633ae0c01572af2923f4c08e31ae0c275e3adaae55ed247bb7a1f74f43eceae6025247ec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5414 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 5, 4, 1, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5415 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 4, 1, 0, 2, 2, 1, 0] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x292340dac06eb48cd15a17aeb42f4d9c9dfa48f7d491ec2c8a4b4d809a9b012f36025a923e0cd8094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5416 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 4, 1, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5417 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 4, 1, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0xbb811b7403b254007c900309500132400ca4808dc9002f920063240472480895c80ebb80009700036dc006db8004b8000370001edc000c90111b68221240432480885b4111)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5418 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 1, 0, 2, 2, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5419 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 2, 2, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5420 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 2, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5421 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5422 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 1, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5423 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 1, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5424 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 1, 2, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5425 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 1, 2, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5426 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 2, 2, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5427 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 1, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5428 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 1, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5429 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 0, 0, 1, 2, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5430 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 1, 2, 2, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5431 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 0, 0, 1, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5432 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 0, 0, 1, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5433 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 0, 0, 1, 2, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5434 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 1, 2, 2, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5435 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 2, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5436 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5437 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 1, 2, 2, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5438 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 2, 2, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5439 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 2, 0, 0, 1, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0135
