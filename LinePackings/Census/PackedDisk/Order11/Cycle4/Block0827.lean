module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0827

private def images : List Nat := [
  0x8047c90662a2080aac3391259660611c6151488000c238c2929107018481854522551ae099b8ad30050428c023e4ca501279151434e304d84718545220c728502028834880532ae9a2271ac6d926b02bcc064d427101441a06441c20117564c48530c02468e9c0d5708045a5930089041a4c75570356440096d43c8c03933a08d05d5c99808c19e2a302125090eab4a0110d59414c7260e9198405102538d5608044cd51409f201a056d56813ea0340ad9acc07404892ead2980ea89105cda558db4826457980402a3564d0f38d02a488033db058082545943224f1011271a0aa34a4032b03395348c4aa30c023e29980487c8cda44ab149b501a055a5d4011d23414c48cc023ab09a98918a4fa80d02b5695468261012419cc011f3a450a38c486d40681573755d0330809204a01154309117c9a6011d28554c48c024488aa35f1399d5810025b51212a48200cf6c2a201914549d06944034288931cb2980475650531235524261010419c01228c22a1279c8c70274540c240194238c29291091a142004b6a1f49a620230677a80471a4a1520868194240c29290f3428e50812611228490e3028a231d54cc0460cf15008c720469d60b10088ac24c53ce01189592a0e62406112b07214c9b0807267411a0b756066101240940011d23414c48cd0730402266aa19d5608044cd51121f501a056cd6033aa464d1058c9302a2ca18487d46d925702bcc00404a711864526a0526e2311138d067d0025163363813a88d04ada560235119c99acab1a5d2ac0ec20006a3d42449a5899d3608044c55413db501a455a600955a233d2b2c66c509c405106801549b88c444e3731428101441a4643e80128b19b00aa448c9a1e7189aba80d02a66e01194119c98cd60646a23393359448a28c023e2c9815491848645e512250200cd5baa4032b154cce48cd2a2080135ea8b28a13880920d003984818545224a6504e20248342a39b20971d4400044748d0532a9031427101241a0023a081199592e06a394204984480443494863a152018a81854921e0110d24414c7548074102332b25c55413880920cda80467120a449a282ea0338a99b08c70275540c2451c99808c19e2a011869285472202449503028c239c40412ca08d25c0d272840a3089019c49205462a201189442a0e64c4022206931547815213880820cd03a066101240942020d45120e64c02312b04398a9004824dc682994,
  0x80531023466eab8d5810025b51240a50200cd5baa0209516511279e6b1a61571d8400806828887564d019d02004b6a24012204019ab74c0b1a61371d840095243080ac0ce0128c8205271960119d251214624026520823a4a388089308a855e7a3269011c71ae1564d20238e35c0408494443aad381c61558492151322505081571182921503028c23a0e20135928466880a940c8651e541a542004d7aa3014aa4019ab725d001133a094c3ba8402670508cd01a122004b6a1e034e040096d43c0692080135ea88052810066adc901046ab1c8941620291034994794022320672a934900c538c2a49100014261010419c0209538391461c0412a6e622913a85243880a40cd2014c9205471a040519040a4e32dd44cc0460cf15008e6204a85667201c692854821a0018536120853c80929c61520868050438c09288c2015271854821a4031c811a7582c8011aac72250580002260e12987409f5011478c98402a42440edaba4f20234620465a04f9008a3c68c201f5122076cd6813a06011b255080540c2436ae9900c518487ca152014c119c99d20814246011b453e15201f2620465900a918487d60d202503090dab96e34d820113155080650467263358910710065cd94121d4200cb8b24201a04521b593c04531023468e98952410066c1d4100c822a8d849f358d30a38ec200403388882e7568910518047c99412250510157198c33a820113154a024480671575600ce608044c5520008c119c98cd7198d2ea30ea200048290233e4ca004e418046c152331d02004b92286655c4009704484a44080336ae98810911486d5e70124c408d1a396254904019b0754404408a936af3880ea91105cda71224a3008fa322c91011a390232d869d0402262a7c0cd900482be8aa0193119c98aca8a284f9408033612409b5710065ca0403e8c408cb855c66c9040095090089ab84a61dc0654468266b2ca8a13e08200cd00193119c98aca0208d35311075448011f2a198a880824458a34a8f69a505081471133011503099443c13aa48c8ac677d4403351223a0b12a4871014819a02299240a8e3404032184542547804664904751511008a8190ca49e0341ca1024c2240022a0613248781c99808c19e2a008066a2447416814a0c2028e32ea011a2a221cc98aab980ce2a62c000468a888732751008f920cc54413aac46824ad7804454dc645191]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33080 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33081 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 0, 3, 0, 4, 5, 2, 1] 8 34 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33082 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 4, 5, 2, 1] 6 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33083 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 4, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33084 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 3, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x10a0d4045544012a63)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33085 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x152b75098f6204c7b2829839a132e8f09974944a60c023883d1034ef87a31883838341c1c1e0db4350622c502eb20a156f870ab7c684a250c20af4c0e5a440626a88291c40100cfa0707fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33086 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0x8685c4406b211f20dd0f0cf98710e623b893c1c43968d8752c64a17a3470bb19285d8c5e2ac5c10922d7461)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33087 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x1207c588e46f2452161)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33088 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (15, 0x171ed0cb8f68c5b8a902c1ac7159ef94aaf7c855543f29450f93a34e896fd063885ea28b9af13a34ec9b025a4b7e5a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33089 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x346d6934c52f9954b58caa5ae6b624334c52d0d1c2d8c2fba25f1fef2f8ff919e3470caa5bc63812130bee017c7f786c298e3615cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33090 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (77, 0x5840b75537e9aa61eb8383cce1c1c214b2c6490d8dc54c886e9658c752ba10101ac409d1b16a36a30509f44284fa24f0cb789e874a1f2207a59630d2cb1907783f74ec1bb26cccd932e80c9658c64aa03ea4d9be431134e8b70c20ab8382403d482ae10c361d49093c6323d1c881ccb827b77fd1a385f0d1c2e068e16a2e08483c32da23206d4f0cb6a8c81b40db41a8622c5d16e1948656a40ab7ada204bc50cad4a156f67428d0c1e196cc24f194828b1c40b1849f8c720f896787b77fe3c32db9e196c424f1907782153a83b21c8c980b05af2582d783919311c90bd48e71e870341f38225d1148610dd15d26c5472)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33091 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (41, 0x58364b26c5a514a287176fc344e8d352944c00e217a570f5ec5835cc2746a014a28b56cea3e557c195b29cb14a28656af018a578f727469a13a34dca513024b7e8159b7fc945cd589d1a6c703b0858453f1363330a5145c4b7e5921ae5d2b992a95cc952ad177f4806cb9edbc8068dada346d6a1a36b41c8c934b05abaad176c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33092 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33093 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (72, 0x6d4180382200068dad8ec8e6776469cab992add314c4e689826d4218b6227b468dad6c78dac76469c3ad48c5d6a48ec54760681d86340ec2868dbfe638cda31c669ab99aa1d314bae68a2f57335f39211adc70df672324c3919281c90b59b505f8da82fb70441b8d1c2f5a718c0df8d5e4b2c629de0fe0710e56dd414c6ea0a6b6a10dd85122eda84356d421a36227b068e178d7887e5f229a354c869a70460d3828569c156340d081a0897cd044bc1a395d33a2bdd9915ce965a963bc1ee1de1e312cb540cb81c364c0ab31df3d58ef9f4c51e8f61449430610317cc7e6bd63a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33094 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 3, 0, 4, 5, 2, 1] 8 54 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x1ea90bcf5485d799ec93c48915e24488f120de78906ebc48945e241c8ee126c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33095 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 0, 4, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33096 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33097 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 2, 1, 0, 3, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33098 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 1, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33099 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 1, 0, 3, 0, 4, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33100 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33101 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 3, 0, 4, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33102 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 1, 0, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33103 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 1, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33104 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 3, 0, 4, 5, 2, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x3d85291f423ecfc13797b0a3b3e84865ec2940f614817b0a393d851cdec2936f614b57d09193d8527df423e6f614a27b0a4e3d852e1f424a2f6156c7b0abc3d85629f00144f615bc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33105 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 1, 0, 3, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33106 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 1, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33107 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 1, 0, 3, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33108 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 3, 0, 4, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33109 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 3, 1, 0, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33110 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 3, 1, 0, 3, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33111 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 3, 1, 0, 3, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33112 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 3, 1, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33113 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 3, 1, 0, 3, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33114 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 1, 0, 3, 0, 4, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33115 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 1, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33116 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 3, 0, 4, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33117 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (34, 0x4c7b2d2c30629519d7ca51c5e4caf75243db9922e9ec899676429d201c1c110e0e07870703038381c1c1c0a8f34e4c7453e636e54a188b028c0853c5997ea280abf12040f8902f2c4021c61e09c50c26bb861379c28a2761033b306028b821971c0c70ae022552fe032d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33118 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xbd9382d5cc0feaa51895528c6bc059a4ec5ceeec14bb75583e9b41015cc3c4ee0b2a16f5818b63fc25ac26350a36cf69599bb2150ed9856fac85439642a1a9d8b9ed888f0a7ad3056224c69eb4b3a14763e762e793b173ab00155d7c0832b846755b0a6aac8022d5cc0f6aa51873b16e59d8b7a4e023a67011d13168d2a92ede4da080ea2b0b34f0eb7a62cbfcda08766af6614b57d498b463d2425fe6d04394759d798b463508b1ae881849422c69a116354ec5ba2762ded3808eba0a46950523628291b54148d4a0a46ecec5b9e664a713f234a9eb4bbccc90627ad2b2851d859d8b734ec5b92762deb3b16f39c04764e023aa62d1a733250998b46a4cc906a6d040933241998b465ccc941e6af664d044bd9b410f4cc905e6af6633168c59992844c5a3225e040b2f01c4),
      (26, 0x322267b9712f6c88982e444cdb22262f94099cca04de6445703222b6b911552c904996444af31c18398e0c2fc70602e342bb31414b18a0acdc40d4061ce65b0a16b98208e6c00d785f82bd2f85aef7b38fd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33119 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (94, 0x3f273c1fb2c2afc9f41678e5d3ec882bb372a2faad347a1946acc2a5b1b66cef93fc87c454a82ae3b9ef042df601defb0108bd40f9bea07cf7c00adfa19423d0c9e1661376f3860b776247db1123c1888f9e5b5e078593c390d781e464bbf1060b7859423bf11f3dd891eed89bb22d92efb2d00fd68b37eabb88f5a2f442ae114361d37e5b5dff21aeffaaa7c5d27b41e8384535e2f466af682dd4147e7c3f3731051f96d783c86bc1e38227f140eeb8610c5c0044fdf3403ef1dc4778a7c5bb1d371704236bccb875e2b21b81225dc165deda45fb6adc050c26eed9b3586cd9b12184d71b069cfd834e36c1a712182f09af14f0d68615eaa2c2f55160fa86867d3b25fe94186f44198c263d9b8a02ae68405233c4f951204c3ceb191899749f34d027999192)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0827
