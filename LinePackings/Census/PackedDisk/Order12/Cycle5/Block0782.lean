module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0782

private def images : List Nat := [
  0x8d25118eb5229100978214ca49e705e24551e919db2351e012ac58cd2c15da0342a55cd2eb00904094ca49e71aef19d5cd418043be51bd14d408041a6748d98b7180461a040090bacaef7190c20052a2ad1920578180a611d503ac811a13aacada0053b30c8839658094e30094b32693be938d94d408045da034d5c601193052ec22a3279c69b880d920c4742ab132c6011d14cd75b00557190a941a5052e6122517b4ab05a86122517b4ab1d1cb9da040190d1b6eb9d60f418041aee99d5cd818048198810093b2a8f719040094dacaf181988100959aacf0522675a691acadbd5c34cd8601151a5e20232671a56e60055b38c894165a9dea9c6c56a04099dea8de856a04033262011498bef499deab46856a04012ac60118f8a675b0091a314893ce3b0d6e9a6a56c0c01d9cb4d60401a4d1d5cb4de0401a4db0d2c8cea55b8c0332a2011499c5f63d5919d9440090f6c8d44081071156ab8ca20050921b71cdcbada040190d49e2cacec57a8409b0ca2004e822975de034d5c60119333222011497d2f233a040090b6caf413a640198b4c6f4151c40198b4c6f215e240198b4beb205e22332692aeae33262011498d9f4349a0122857de2a149a0342e55d52e919ca10095b313188d2c9d6e55b8c0bc0d24080e611549198810095b2a2f342440090b6d1f65326023aa71a6f033aa20118b4ce36a20d6508107119398d6eaa6e56c0c0419ca10097ab271ba0558180a611d39198810097aaa2f03a6685aa91acad122860114d7da3312ac60118f8cd3512986011d19d53702ac6122938bcad940d44080e61156a30ca2004e8225733988100938aa9779e32bd149610021390c3009092a9733988100959aa3760091b514893ce3142e4019cd5d53388d2cb4ea55b8c0638ca200509229701988100959aa2f02a20232671a6ae030ca2004e822551220c200d7ab973b5220232671a56e1410c30092a29f71214e30094b323300d2c8cea55b8c0040d24080e611541480fa208662ad11a6b68cd8b71804ad9c34cd86011511aef34d5cd81804901c811a0cb5565a01c811a0c9dd651c6d54cd8f5100679eb68cd4961002349a0122857c6caa01d6511909a46705246121b179577b015371188a44e3351a0122c57c66a8015571188b4ce3bc00d918445228f79e74bc54961002141c40198b4cef40326233aa92aef005a22332692aeae05a6233aa92adb0848577180851195121460118f8da75addc34cd860115155a20232671a6ae01e747c5496100205220232671a56e04055718085119305a24551e919db26c85781808511d503aa2342e92adb2bc0557180851193055c34cd8601151,
  0x121ca200d59b2375100f952c66452301190408d4b39730114e408d4b32331221251016719940115782054619d350090408ccb3a7530053b3088a29f10289165a8893ce33005373088a2ad101853b31c8855651180bac1c465a6930051b308892a8f600957184a9221733288100938a9f75a46ebd6678b080a89167181251191700978184aa224d619ca2005582257b89157181251191008d25110eb42ad809177181451193a5a20232671a56e90090408ccb3aaba090c200d0b3973819d24081661154a99d04081661152019d04081461152980977184aa220db00957184a9220db80957184a9220d000957184a9220d100d78208ca2a4f01855b31c894165909145101071996331c8100959aa37342e40090b6c9f412a4e30097a3131056c8119d19acad35aa2011499c5ed54e20232a71a6ee35a62011498d1ed15a860118f8cd2b332c8100959aa2fa00979204c71a0b055ca23270ba467a091661012819cb1220c30095929f76566023ae71a5705091661012819d512a8e30092b3229341ca20055921b71410c200d2bb9750115661852821d5342ca20055921af1424c200d4bb969789165101281995a09165101071993b8914510107199300914510107199304664559e919db488097a204c71a4b0566233ae92adb0b80959204c71a0bbce20232a71a56e008d7a288e8224d01156718549220d000959204c71a0bb4e20232a71a56e8d660232e71a56e500979204c71a15900978204a619d5780979204a61a15b80958204a619d3000958204a619d3008d79288c722151100fbc90662a910308e3090a942f50504f5110684aedad8537180851191a284c200c883ad31028e332ca9452579e748d949610029500d408c4742eb7028c22ac8944e3adc537180851191b284c200c883ab30024c22a8883ce3b2a20232671a6ae650ca2004e82257bd220232671a56eb55c34cd86011511010e3424aa5da5008937198aa5a2901053b30c883aab202d26522e5a46748e938d98f51006202d2551ec8a4672024c552e883ce399eb67c5496100289e747d9496100212011b2886732b32029162ac893ce320153732c8a44e385c5571808511932015165a8893ce312011a2886732d385855718085119385dc34d58601153848d44080e611568da60232a71a56e0104fa290684aed0115030914bc9ed100d2441ccb55653d9919d1440090fb894e30092a3229b094e30092a322901190408d4b3a6b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31280 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x18c40218c40118c40017bc981641eb1641ec153b3c14bd0e03c477040a470409df040aa313c0cf12c14a03c47f03c48212c14903c49c03c49403c49f03c4b612c46503c4c003c4b912c46303c4d61144c51144db1144dc11448812c46411448c11448a11448911448b08b21108b11411446411446310ab1c01b25e01b26010ab1b10ab1a01b20110ab1901b20201b2040f0c290e8a3b0d86000c899f028d2301b28801b28601b27d01b27e01b28b01b28d01b27b01b27c01b28f01b28e0bba9b0bba9901b21401b21001b21801b21b01b21501b21101b21901b21c01b21f01b22001b21d0a8fb601b11501b11401b11701b11801b11909afba08af8908af9b07827306828d0582cd03c479040a8703c48003c49d028d1701b28001b27f0082c8),
      (59, 0x3c49903c4ba03c4bc1144c81144de11448e11449011448f08b2101144651e897901b29901b29b01b29d0bba9d01b22d01b23001b22e01b23101b23501b23601b11e01b12101b1241daf341daf3301b12003c48303c4c103c4d71144911cb11401b29c01b23201b23301b1231ba22b1aa37d1aa37b1ba22a1aa37c08af031928a401b12210bc5718c0d518c0d410bc5618c0d310bc5518c0d118c0d218c0d010bc5418c0ce18c0cd08b28618c0cf18c403)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31281 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31282 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x1f0d371f0d361f0d381f0d39)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31283 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2a8f8c4291583224b13229cf3229d03be05f3be08943633f39e8394291574124af3193a5401bd639e83831939b3f9d372c88002b4b5208cdab08cd3608cda008cd9b2a8fa308cd6d08cd5608cd1108cd0a3edd273edd2529ae272a8fa13229c63229c83d64fb3c69ac3bdd143bdde73a663739e83729ae4d2a8f993229c73229c931936d319387381e1d37d25a319381368b870a90642fa56835ced034de2d35b23234c4c1335cc8335e3729ae5c2a8faa3229d13229d231938530154a3020a42fa56a2fa56b299b8e2e85dd2d2e3d2c87f62b290c09afbd08af8a09afbc09afbb2a8fb308afa408af9c29ae3a2801532782b72680e124acd324acc025272e24acbf09b2c023896409b24822a7be06829006828e0082db0082da2180b5200200),
      (96, 0x42915951bcd44e9737401baa5052464e973908cecc08ceb308ce7408ce6d3ede043ede0229ab1e2a8fa829bc5a29bc5f3bdd153bddea3a65ae4f72852a8f9f29bc724e971a4e9729381e124f725e4e972d4ddce44ddcde4ddc994ddc954dddd44dddce29ab282a8fb029bc6c29bc6e4e9727381e114ddd044e972c08b22e08b21508b11e08b1154dc48e4dc48829ab192a8fb629bc5429bc554c128e10b5512fa57b3229b83193a44b95ab10b54e10b54f2fa57110b54c10b54d2fa56f3229ae10b54a10b54b2fa56d3229af3193864a07720f0c2d49070c48059f0e8a340e8a320e8a2f0d860c0d86024785dd0c89a20c89a0028d21028d200c899d028d1e461a4c45bf934629e745bc5c44548b44548a445eec4458b3445eeb4458ac29ae69),
      (79, 0x5c19c910bf8b29ab2c29bc774e973610bf8610bf8729ab2329bc6510bf8410bf8529ab2b29bc744e97194e972810bf8110bf8229ab2a29bc704e972608b29908b28829ab1c29bc575e40d65e40d75d3c585e40fb5e40fc29bc585e40f45e40f55d3c715e40e95e40ea5d3c6b5c28305b3ca35b3cc55b3cc75b3cbb5b3cbd5aa526153b3d598da4598da7598da6598da558d9bd575aac565bbc565bbb558fb852433e040a55040a49040a480409e20409e1040aa6040aa50409e0040aa454381e13c0dc3be0603be08a53f2013a65b553f20553f2272a8f9242915a52433f29bc7550527d50527f50527e505280)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31284 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31285 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x71cd0d706d5429bc7671cd0a3edde729bc5c71cd0c706e0429bc7371cd0b4dddb329bc6d1cb2101cb2111cb28671cd174456553229ee71cd113edd143229e771cd1439e8a63229e871cd1639e8a03229f054382e54381713c0db08ce7608ce736b46286dd403706e036b46296dd4016fdc7d6b462a1caf036eaf331caf9b4629f64629df45bc5b08cd1308cd106b462b6dd4026ce88e6b462c6a2f3e6a2f3d6933c46515bb6851e94e973a6317f967e7394e972f6317f866a5314e972e65160564e6dc3193c463181c62c55e31939408af1b5f0fc508aef608af1f08af1a08aef508af1e08af1108af0f08af06192ea7192eae08aea71928a161b3be1928a361b3b729ae411928a03229f360aca05f0fd660ac9f1db1a05f0fda1db190322b01),
      (96, 0x4e971d631a437863034e972b4ddcc44ddcbf4dde354dde2f29ab2929bc6f631a4266c8d14e972a08b22d08b2143ec4ba3ec4b629ab1a29bc561e8b5b1e8b5c778897461a65461a4845bf923a652874e96929ae6a3229ef7698ef64e2bc3193ad3f9a6b08cdac3f9d3408cdaa08cd9f08cd9a08cd6f08cd6c08cd553edd433edd4129ae2a3229e975e4593d64f93c69f73a652374e97229ae503229ea631d0a74e97031937f631a5474e97131939035cdb035cd7334dd463a64fe74e96f29ae5d3229f2631a5174e96e31938f3fa9fe1daf572d2e3b1daf411daf371daf391daf561daf401daf3661b3bd61b3b629ae3c3229f160aca560aca460ac951db19f1db18f1db18a322b0008cd392b4d3808cd3573af481daf421daf387207ef7207f0),
      (11, 0x7698eb7862a44e973808cecb08ceb23ede273ede2329ab2029bc61631ceb79c584)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31286 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (63, 0x850f7b1db0af852d981db0ad1db0ab8499851db0be5f0fd01db0b2322afd71d12e565bba52433c040a8a040a89040a8871d12f83f18652433d82c95468521d51bcd3028d15028d14028d1271d130445e8c3224b081c94f39e8a74124980082ca0082c92001ff60ac6f80942d7f120560ac6e7e13256dd3ff575aad6b46257d09ae7d09a97d09a86dd4007cf12b6b463068521b68521c6b462e0c898f0c898e0c898d7b52b27b52b16b46316dd3fd7a75966b462f068286068285068284)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31287 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31288 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (82, 0x9daf199daf1d9daf1c91abaa91abfb91abfd91abfe91ac008829f430153e2f9ffb9c93779bac9c24acb224acb19ab19e9ab19d9ab18e24acc224acc124acbc9ab19c9ab18d9ab18909b43409b2bf09b43309b2bd8826518c97139ab0bd9ab0bc9ab0b19ab0bb9ab0b09ab0ac09b40809b40799199497170524ac759893549717102fa0022f9ffa8f979b950dfc960d81950e11950dce9406002fa0092fa0012f9ffe939f6d92b68492b68591a6ac91a6ab91a6ad91a6af90378787b95d9038cc89bab08e90de8f8ba28e90e689baaf8daa3289baad8c8b26882b048b371989ba7889ba778aaa2f89ba74882aff869b0487b946869b30)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31289 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] 8 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (69, 0xa806d8a78befa51fcfa2c1e9a51fc7a51fd4a2c1e7a51fd3a2c1eb7786dba6a0e2a51fd0a6a0caa6a0cba51fc8a51fd6a6a0c4a51fd5a486b4a3bca09f1fe5a3bc9da3bc9a9f1fdf9f1feca3bc969f1feaa3bc98a2c1e4a1c1e4a2c1e5a2c1e6040a46a1bb539f1fe69f1fd7a2c1eaa1bb36a1bb449f1fe09f1fed9f1fdaa2c1e8a1bb4b9f1feb9f1fd9a2c1eca1bb3ca0a0e89f1fe7a0a0d4a0a0d59f1fef0e8a27a0a0e5a0a0e49f1fe89f1fd8a0a0cfa0a0cea0a0d1a0a0d09f1fe19f1ff09f1fdba0a0c7a0a0c69f1fee9e8180)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31290 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31291 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31292 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31293 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31294 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (29, 0xb1b046b1b049b1b048b1b047b0ba30afb0e6ae8baaae8ba8ad8d04ad8d0aad8d0cad8d09ad8d06ac8929ac891fac8920ac8914ae8ba9ac8915ad8d02ad8d00ad8d03ad8d05ac8921ac8928ac8927ab8081aa85fca90c4f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31295 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xc99077cf946ac99076bd0c94bd0c97bd0c93bd0c92bd0c8fbc0a06bc0a00bc0a01bc0a08ce3670b8913ab8b999b8913fb8b99ab89140b8b998b8913ecdb40bb8913dcc267ab68ea7b6ace5b68ea4b6ace6b68ea5cbacc7b68ea1c43169ca2e5fc9b1c3c990c2c4101bc410a0c81e38c70f07bc0b82bc0a09b1b09dc42e80c43165c42eedc5c429c430d9c6875bc5c41bc5c41fc431d4c3a908c2a663c1289cb1b074b1b073c005d5b1b06bbfa656b1b06fb1b06dbe3072b1b071b1b06cb1b070b1b06ebd0c63bd0c65bd0c64bd0c66bc07bebc07bfbb07bbba0064b8b995b89139b90d31b90d30b8b996b8913bb8b997b8913cb78a7ab78a79b6ace8b68ea9b6ace7b68ea8b5b044b5b043b489b9b1b04fb1b051b1b050b309c0b28298b280ac),
      (10, 0xd22e5ec41061bc0b81c43045c43081c40fa3c40fb3d1965fd09ef3c9b0d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31296 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31297 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0xafad3caf8f18d308eeafad05af8ed5afad3daf8f19d307bcd3086dc5c41aafad60af8f48d3086bb1b067b1b06ab1b069b1b068c42d78c40f69b5b041b5b040b5b042b1b04ab1b04eb1b04cd40fcfb1b04bb1b04dae8a96ae8a91ae8a92ae8a93d306f7b0ba37c42d47ae8955c40f26b0ba32b0ba31afb1ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31298 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31299 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xd505fa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31300 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 5, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x1db0b6e0a91c1db0b5dc248ac686ce1db0b81db0bae0a91d1db0b7e0af8e1db0b9dc2489dc2488dc1fa5e186eb60ac6d60ac6b60ac6ce0a91bdfac76dfac77dea0ed7d09abdea0eedd20850c8993dc1eb8db1e98da0171d917987d09acd91799d9179a0c8989d81478d71477d60103)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31301 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 5, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (76, 0xe3a002d21b8de0a9251daf4ce3954be3a0a560aca1e0a917dfacb61db196e0a9191db195dc21b1dc24a0dc1faee395d2e718e6e63247e39516e39595e395aae713761daf4ee3953f60aca2dfacb71db1981db197dc249ee62fb81daf4fe41c9c739c32e3a02fe3a012e3a026e3a01de39ffae5a08dd82094d82095e2a08ed9179ed9179cd9179fd9179dd9179bd8147fd81480d81481d81482ca1ba0e0a928e41c9e08aef708af20d81485e39562e39554dc20abe2a08f60ac9d60ac9ee0a918dfacb3dfacb4dfacb51db19ae0a91ae0af8d1db199dc21b2dc21b0dc24a1dc249fdc1faf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31302 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31303 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31304 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] 5 21 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (23, 0xe814b3e3955cefa07dee99f4e814aedfacb0e814b2dc21b3dc24a2ed8a25dc1fb0ec9a18e814bb1db0b4dc248bdc1fa6e9926ce814b5dfac74eb0a70ea8df5e99271e814c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31305 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31306 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xf505dcf409f9f38d80f285fdf10704f08783f10677f08aeaf088d8f08b10)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31307 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 4, 5, 4, 3, 1, 0] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31308 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 5, 4, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31309 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31310 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31311 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31312 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31313 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31314 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31315 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31316 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31317 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31318 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31319 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0782
