module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0060

private def images : List Nat := [
  0x509840523349de0240c2a4dab4b804718549b56989006121d06ae74140c0239934aea271804a32295ce40652023156e4090401a8a8bdb2011023524d7c54aa008c11a6e82004408ca935f1a090401a4a8bdb5010467290d856401308a33933ac2349a46c72cc02094401a8c8a5f22018aa3a634c0c40518a74c6981880a2a4c88d2e35240228468b1c89b8d0a804d42893742ad120ea2004a200d26452fa99c201208ab5736380451851452425100663a698d194510138bce34ba7489d8a4080470206152655a582a2213011ea61850200c8555ed90a803310492a0e1400672893651091ceab8b80461c48300907556d94a86834407114888e934bd80228eca008a30a4883a9193cec5204020082530c87cab050880331c99c68a02046a48af8b000408d2815af500861228c5c5f250880351898be4ca008a309e8940043090c72e71a00440194c4c5f264ea91ba0b3008ea1a13009a85104071990a9572440460128e4adb2718024309154e931d52b8b80461c060090c245537080822a123b6ae00888931478d1d48cd2363966010060090c23d519023348d8e59804340024309454dc64004a7126cac048552402458e32c759a5b0019e548eb38adc0334ac72880ace271a480a299288cef40a4a450048b1c650184752633c50282255011ea61853442a023d4c31a0ea4c044b14214152a8089638d031002732695d5c9aac70934c02558a2027179c6995048800cb7308c9808a30a888380412986445f590a48854065b984141d4980c96288e31002a32295ce899ac6e834c0240c2012487b575730045185444a134d563741a60100e34282415b2509c033104a2a5088e557a58032cb11ceaf4b0065958e0114615112809040194c9c5f40300451852441c0899d3009a8510005119288cef4522674c026a14474cd0a804d428824008a71a2c9d04a0118834dd5841d2ab4483a880120c0251d15b6747426d120ea200ce0090c24951a09c0331048aa924425578947610104524d3386b2000e2328251e32401d09b4483a880654045184f44a00220469416d7d04a30088855af909060120e9adb59c6a91b1cb300806008a309e8940805328243e5034d9548dd05980400004608cb74100208d0521f2a310254aa02458e3100a954486c1c6009109808f530c0232551196e8228c510138bce348900339448b292a4d44045ed38d20628809c5e71a413510117b4e34b2aa2027179c69,
  0x3c48954808198a74a15689075100f0115440986849e02328812cd090a6c301d58a4ab145860566f495750114f4098684aa2449e4040cc51880121cc9aab0310024399154e941224f20206629d0a4da241d440500453d0261a12a09128900b33982510064522f6c9d3a416660d2400910a4c047a9865008c8a04e34a8c9552374166012af510138b4e348184550469ba0801848811937514022a9130a487304e84aa03258a2004893c808198a110066410f54a80119d1511a8950023322a23912a521348d8e59804011549984d441c23008a8392caca70aa46c72cc0251ea2027169c6904a0e68907510000114f4098684800231e812cd09540454902619d090910a900e3315512213201c66284a200d2a25ed8480455102619d09008ca204b33a0251006449f46c0440198e44950a004665144722127469359983490026180443a755c1e38d649600cb299c40098aac533121c605671595a02204683a6b6d448200d0555ed9caa0228468b1c8a4804608cb7410024102acd6d3be7133aa01350a2009040a555b4ef010c243a0d5ce8e8526b33069200043090c74d71a424eaaccc1a4800098604e2f495624008a71a4c8d004309126456fac1ca954041a5861a6919bd80228ec3100292aaf4c5cc0114614514949a2450c0511d045212699c359008138c0ace2b2b50271810acd656d44c302717a4aba098604e2f495637c6b24b006595d3855a241d44038c810212a34ab70986056714956660804822b25ba40a289078ced41a40121848aaae04848800cb730809008a11a2c721e79562d500482bcf48cdaa00905138803215593600a08cc2226e828c80094e24593a3813612a938d70809c605669595a8328409522f2b60640812a3da5589060128c7c573154066208f54a02800ce5112ca4910a49e251d84040c8102b27b4ab1388032151a36467080442a346c84a3008874ead838156120938d72128c0241c9ab64032040849ed2ac483008e6466babdb2ac0ea011237b63591d402246241804732b15cc04618548cd69789060124cabd7195004508d163912a89100196e610cc1009043e4ba9a00121847aa74]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2400 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 3, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (27, 0x550eec029a12100f7f0807d204cfddc2054d8102a9600a68382d303416981c0504d207804e02d30440e58880d0f4c05a60901cb11c0e5884072c460396228053434107ef4072c4b03962401413500605b8014d0b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2401 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 4 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0xa8acc0685664324a6a17912a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2402 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2403 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2404 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (95, 0xed66a01662cc3327ed042c728cc9ce03e6c365d83600598b382cc5dcc8528064293f32149e959301cc852781f361911b8c295617243e6df61f361a313e4002cc51ca01ddc500eed302cd382cc5641662e25e0d4a2ec1b082cc5b0b70b600b315a0598b902cc5e0b0617c56411e05989d156173c166296536fae05989f0846d403e6df43327ee28057a8cc9ce49c12aa4a30882604df928c21c9080541f36f80f9b7c9180a348c0518211d580f9b7e0fcf5cc16629405031c12961d9140edc8405ea4127cd1f97198f4360c7a1a003b5a5f0598b48e49b68724db6371a711a92e08cc9fb060226c0858dd19939b8c044d43e6c382f82b91640c382cc5b41662d42a65c00598ad8a409144c611e26308e1295db08dc744423ab21f36fd0f9b7f07011200a063005031d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2405 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (60, 0x43976021611dcfc345a7d4f6b41af109a4d004d2680e5830bc32149f1593020fc343a564c054037b79ae3338fc34607d4f672b20901a4cf88db18166933ed1fa55c0fd2adcfc34523f4ab61fa55a9a4cfb0c8733a3f52ad3d09911f53d70f426807963e13b273e1593018ac98086b8cd03b27400fd2ae87e957275105f39876a9cc3b50e1069069340337ac511a4d010d268126934082c185e959047cd267ca6d8c0c3499f89ae3348d267e83f4abb3499f80fd2af0d267e6661b14)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2406 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (68, 0x4fa8359a51258d28932973c052b2604a7d41a8ac824869448b4ea51c9a5122936234875108b34a24c264fd00d28936973c062b20919a5123cd2891c0b41520ca82282d054ca01dde7d54034aa4e19a511b8ea2a689302ef230147814115c0a08a84603b8469a7da34d3f51a69f81f35b4469a7ca34d3e83e6b641f35b3469a7c234d4251a6a188d350b469a8517835191a6a0a8d3508469a83a34d4191a6a068d35044581359180a3912068c9011dd4481a38f43aa11a6a048f153f0f9adaa34d4351a6a022902474581360700c19120692890348)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2407 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x532f5b2d0a4c8ac9818c88a7a64453d959049d5cef289d4a384ea51d27528dd6873309d5297632e0715930298cb81e9d4a366287662997f714c7fb4564126573c012b537153a94789d4a3b1daccd0cc9f7c10b2a8557f965a149aad0a4c57ad2ccc2155c280778b00295d0e5d5ab717665f30401ae04b906cb487515335a1499adc5d957ad3c4b717645d8dc40cc9f84a015ee4602915d8f052e14ff16e2ec6b439992301dc8ed66dc664fbc085912532f81ad0a4d1685260564c0b11b8b52c9f79960e3ae500ef053300da9900d54cc018a6400a2b2092ab9df6d5a9af0211afa1993f01402bd88c0520a2111a4e9e852ac0b307a1e4c3b5a741c936eaa02bb84235f63327dc1993ee8c02f0c60226e0858f2533050a9981b54c81eea4308411b8e2a8844cc38060ea00446),
      (2, 0x10e5d5885847f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2408 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2409 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (80, 0x78094e928c234948252481e7d5a1497bbc78cd68732eed1b8b740909ba043089461184a4128758eba89446f84a24c6e80efc7408619210f984a2250481d78199c8b0cc9c9c946116bb40a300a2490cc9c956852520144916fa1a6b9c6a39c66a1e33272672979d288ae21c66a1ce335105115e0b81637c0268000134066814aa92904880267becc71420099f5004cfe40267f8d74abd0099f4804cfe1be3976dd1ca76d8743b642f09a4b1accb31646598bab40a558948242cb313666389c32cc50996629ecb313c6b9eba32cc50596629cd525d56a92ebb549759a4b1aecb31656598bb340a55d9c8e3ccb3138663894b31c4c996628acb3146)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2410 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 8 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x7a86ccbdc4ed5ee2768f50d9c7a86cd3dc4ed9ea1b36f308c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2411 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 5 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xf815ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2412 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2413 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x7e097dbe83e71f41f3cfa0fa0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2414 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (19, 0x190b4d07e949eed3a378385e63b46d6a0835d5012efd321698bf96a887e7a3441394d2093cd0fcb89204585f012f00131a060991275fcb4fafe5aa3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2415 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x2262b630a0a80881178c388f2a1c478d0e23c78711e44343d9e141507090a72)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2416 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x32169c159319cac98d531633197aec34a8ccce545fef2a2d261fa52b8fd29647e94b03f4a569517fb4a8b495da746ced3a2e1fa94f8fd4a7a7c02cf3d00419017878cca09672ac31202f0e32169c990b4d4ac98d73b554f9cab0bca8c01e6c1eee500f0b9a8534480ab96025dfd012acf97aec1cce0d8a405e27202ae4321698190b4dcac98cc564c698e424ccc58cc25ebb052c840a95199d4a8c026545a5d130bbc1994131402c608c053f1311011f9e910fcf4907e7a463f3d21951804104e54628057a4502811e86cfc80bc44724da43926ce1c93678e49b40724da3290ad58097808cca0920255a1260b63922f0c48e0b2c6022ac0858dc901789480bc424055c626340f8f0925098d0344c681426340e13224f47210422ec1471b5964898881465a1a22e81f31402be),
      (32, 0xa21785ce55cfa405e06642d3a32169b15931b276ac7739573d9519994a8bfd47e94a83f4a539517fa3b4e90dda747e3f529d32169dbb4e8a672aeec564c689cabb80fd2956844f6d4227b8a113dcd089edce61d9d41335c97aec3c80bc124055a8642d33)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2417 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2418 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (76, 0xae93fc990b4c8ac98dd482bd9a4146c0fd296c7e94b54828d6769d1a8fd4a82be2e13070bcb768dacc106b76025df9535958ae93fd190b4bcac98db1c8498a9acadd20afda9051cc3f3d261f9e92d20a3888272a64139522093d00fcb896964b934b25caa592e5c04bbfea6b2b35d27fb131a05d693db44c893959506c8bb037d5a0706aab1e953595ca415fc520a3929051cf471154a388a651c454a8e229f471149a388bc51c45b28e22e1471173a388bd51c45e68e22dd471175a388b95442d8aa216bf510b5ea7858153c2c0e9e15fd4f0b04a415fd53025929051d7470bd5a592e2d1c2f629051d9470bd6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2419 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 6 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (19, 0x5b85546ce00836c2074b61038db081cad840e7682117b4108d5a0846ed0423968211db4108f0c04556d41dc36820d1b3801fd9431e2c414a3611f3b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2420 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2421 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x3f0cfd1f86788cc362a661b76c09579e04e8430255e0481b343f1c193e8aa40824f3e41279e7405873e8aa4f0255e97f3a05240d885f42c4ef414b5790b05bb8d32dd4a8eee64f4b712a8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2422 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 7 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x18208f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2423 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2424 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 2, 0, 0, 0, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2425 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 3, 2, 0, 0, 0, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x18c0bbac5053ee242c8b0c3f31850bd9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2426 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 3, 3, 2, 0, 0, 0, 0, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x64449232224519110f7c887da6643def2c1e0f960f95c887b86503b7f281ebd940f32ca072a644491f22244f9110f6c887d9e503ae7281c1d920bcdc886dae443767221ab18f16dc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2427 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 3, 2, 0, 0, 0, 0, 1, 1, 0] 5 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2428 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 2, 0, 3, 3, 2, 0, 0, 0, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (77, 0x1bf4805dd99e3eeccf1b76679bbb33cce087a66eccf2f7e9005bb33cadd99e768c900f464809a122bad0915ee848aef424579a122d6da05f5eec8b8b7a4a89bb22e1d585f56a48fd33a01f59d00f3d8007de84c1c76817d3b000f9d098396d02f8f6001dba33a60d19d30e84c24b7256e7a13093db15ba684c28f42614da130a4d09852ed02f8b4674c5a1309fd098546c8402f42613da33a63d09850684c2a75617c9a93a45ce807a67403bb6001d9ae0f8ad68672eac2f1356179da93a46d0984be84c29f4c2017a33a65d0984d684c2634a1fa9a130a1d0984ce8ce9934674cda130a2cf8132e7403673a01a39b0113)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2429 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 2, 0, 3, 3, 2, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2430 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 3, 3, 2, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2431 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 3, 2, 0, 0, 0, 0, 1, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (43, 0x7245993922cfbc91640e48ae37545577922aabcc15cbe90ac1f24598f922cf9c9163fe48ae2f4854fb92278fc91383e8a2cbf2459ef922c7dbf1ef1e48ae2730594f922aa9cc15cae60b40f3059cf9e5b75a33abbe48b3d72458f77e3db3cc1630e592ed68ceaf392278dc61bd1df8f487104a7b0c3ff7861ff9d585e7f0883ab3a01b58a0a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2432 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 2, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2433 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 3, 2, 0, 0, 0, 0, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x3ba2b4bdd154df00ad677456c7c02aa3e015adf00ac378053fbba2965dd147eee89f4f7455cfba2b73dd1529f00a7577c9b9bba276fdd13b0ee89b6f6c5dfbae1785d70bcbeb85e6f5c2f33b22509d70bca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2434 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 2, 0, 0, 0, 0, 1, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2435 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 2, 0, 0, 0, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2436 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 0, 1, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2437 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 1, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2438 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2439 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0060
