module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1280

private def images : List Nat := [
  0x231d355811a2046100d05110e9b2d40408e348576d10a008d2520948d98e9c4efb2aa201189232d15500f92046019d512090bc94c01194128d2bc10e25993550117a046231d5558138a046252d15480f6a046232d3550117a04681a57009c8a288cb091201950ab88c83ad3010cca28483004a8124c4bad5508069228d2bef1950c0bbd68895a38008c30a4a7a2977180284aad2aee96a297102267115331002559947c66932840a59ec4ce25140c0bd5ae9a565059849a63558cef32040a59aa9c5e5aa256101e66115131002551927de29991897540bbc0c2140c0ad9ae4cd6532040951aa8dde5138c0ad96c8cd25138c09d96ca452513880ade706ad279808c128d67d11070804559133c68d3de33a29e40090d3ddf1a2a440090d11006755975a6710204693697595f13c675b29e40090d3be33b2a840090d1cd31b32a4019cb0288cb468919df211804756169a56d3004a232169a5d50184885dcd2aeb302a57a44871a58e1d5779b9260119102a9195c4f2b5068008c128d4bbd121a676ab96401a0d1ad33abae401a0d1a6369b2a4019cb7c4f3b2a840090d8ccf5b29e40090dac0805dd327b467100ce231159c556009123408bbd5cc8004a232d33a5d5044f3a29e40090d9008c128d68bd149004a232153a5d7008d2450977c54c0091033897acd8a040d2b548b1a5cc048d485c8b1a5cc1008e341175b65403cf1a2a440090d9b8805d530bb46703ad59a4833c58a042d5724833cd8a01a578548b1a5cc032d3550512bd0625a697540b6c0c29b0808d92aa3ce3030808d12a93ce311006659554ce2f3ddf2a2a22011893c5f4b2a62011891c533b32860114f30804452517ddab1cd75b3926011911cd35b32260114f1a577aba660119111804859135d5af730809d92aa44e37008c128d4bc91030804549148dded3080444a147ddab1180475a134d56d239898540bbc8c201848936055deae100d0239499d99401a17934457d10a232697540bbc0c291804856e91adaf5b880ad92c8cce3241c995c0b6d0c223aa985c0b6c8c27004822ad13cd9503a17aa4833cd8a04257724833d58a611c98540bbc8c20115664dc71a6b0100ce231138d95401a571208f8d14c4080455a933c5ed030809d12a7c4e302993a5c512bd068008c128d67d112100ce231168d15200910338959d98a01a17120927d14c90804452f13bdab3004a232134d5d702848a5c913cd8e02848658933d5d073080ad92a8cce300956450cf2b650100d0239554cd9600914558913cd8e1008c339155de12ab0809d92a7c4e39080445a913bdab0118974c0bac0c20008c128d47c91000804551133c5ed,
  0x12d31194e6c1149b804aa6f138d6d34840bd1aa4c5e5154c09d96c7c525b38049a6b138d6d83804aa6f338d6d00a573408b4d5cc101d7231133c55400a17338954cd8a00a574508f3c54c038049a6b138d6d13006b4e8b2a62fb3cf1a2a440090d011931194ebc114011d5119506c916011961194eac112011d6119506c9141225701950ab88c8246bbbaa6011938246bb3aa601193644f3b2a840090f01a1512a446590f34aed00a08a288e01196819c244aab011d65098692291b30809d12a7c4e3342d5009c89288c742d3010cca284871804856491aeed009543410475a4d81802b55cd2ae69611d355811a204601a1612a446510f342b7009c89288c711898540bbc8c2742b3010ccb2848011d550986922d172c69ac2e401a4d72c69b42a401a4d4080695e8b2b5f1200485598f3c675610029c6b679d2b2004a64dd13a6b701193128d67d1103008c756091aef250804b469349ded40804a3e5689dab01193128cfbd11081804acee91adaf81804bd6491adaf50804b4e893c5ed40804a5e513bdab019d323051bd14801194128cfbc91000954230c99d9d071802b562d2ae6971804b46a91ae6d40804a5e0f3b64b00912228d48d98e71804b4e091aead4080495e0f3b6ab12a570110ca38d000916228d19d58e00956230d34d5d0200d07558b1a676122570120aa30ce9ac69b3aa401a0d00914228d68cd8e12a970110c9b8d0019d5230538d948232715580fa204601196128d47c910122970120a9b0cea2040bc5aa99de551002b3e7469e29300487120a9b2b711804a49175b5f13080442a969c5edaccf1b3122011cb3424b75c09ab08250806a22cd2be338a1f650a60232a760806522cf2c6753d1f2b2a220118930804922167d1ab6008e11950bc91411804941155ddaf011d353051bd10601191128d4bc90e91a8d00a08b288e532d30104eac0c83004a8124c4bab73d22fb2a62011895008c11a8ebc11230804922147b6eb7008c30a0aa225711804941175b68f3080442a568be8da808c30a0a7a257b008c11a8e5c11205617724833cd8a00914228d19d98e01a151208fbc94c5008e11ad06c9148008c30aaa7a257b2040a3632595e7b008c30a0a7a255259915500f92046]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x29ed612622df29ed632ae6d125aeda2622de29ed5d2766a62863482766b426259f25aed925aedb24de7009f46709f46b11717109f4b22258ce235703235707226c9d20d08b21dbdd04ee2b04eef004efa820d09f1fec87146cab1ef57b116e300339131de2641cdfc51cdfc71bb47a09f46909f46d1a5a7304ed7411717209f4b51961eb04ee2e0cf1ca04eef304eef503392518f0b817d9fd09f4a717da050ceedd04efaa146edf16317405a92415d6e805cb6204ef970d35790ce9c104ef95146f7413851a0005091271b6116e31033912102d33100f0b0f15a60ecda605ca2204ef740d35780ce9c004ef7204ef730bd57309f473085a040ae14e09f4bf085f3707554604eede06dfc705d00b04eedf0336960284750104d00004ec0004f1),
      (96, 0x35d0821a5a7604f0a11961ed04f16604f1d604f1d919603617db1217db1604f23e04f241463a92453e6d15d6e63cdb8f04f23644f066076f1304f23406f1ed4384401385371271b84274bb41f46e40b96d4091153f18040ecda43cda3704f20f35e430076f371cef8106ef2f3e70e609f50f085a493d752409f52b085f67075f7904f1cb06df683cdf5504f1cd04f1ce3b83953b839613852f13854420d0a034e39b34e4c73a75521cdfcc394a0534e39c38587034e4c815d6e434e4f634e4f73758ea3384793671b30ecda134e44d35e43334e44c06da4b34e3bf34e3c1338474338481322ecb321009322dd2322df1320f93320fa02e34853148f230511f3148f33051202e3563304c84304c852f94072f94082e34862de3512c9c102be64f),
      (79, 0x5bd80a595b285ac92f5ac930595b0a595b0d58bdfd58bdfc58bdfe57dc2354292b544b6629ed7056cc8656cc87551502551503544a2829ed57544a2929ee0a53b6ce53b6cd53b6cf52eb6029f08d29f08f514d7b52eb5f29f07929f07b4d713929f14f075a67514d61514d6530583a30583c30583d30583b2bbdf62bbdf734e4c434e2e717c03734e4f434e4f234e2ef34e44b34e44934e2d934e35b34e3bc34e3be31536631536750bbc94fbbe14e634e4d6e0f29f09d4c40154b65024a19fa4b65034a19fb20d08d49d84149d84249d84348e1dc20d0a104f1d704f23f47756a4274ba41f46f1cdfc61cdfc8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (66, 0x6ab6226b774a6971195c65956971616abfe16ab6216ab62e63e56a63e5705d69576971175c653369715f663fde5c654969715e663fd868db3f68db4168db3c68db4d68db3e68db4f6765bd6765ee63e56b6765be6765ef6765f0663cba663ca1663c9b64a58465761162d2de5c659462d37964bbd264a58364a59a63e56962d2dc5d695662d2df5c653262d378613bd15c654862d37b613bcb60905c60905f60904b60909460904e6090975f8dfe5f8dfb5f8e105e6f6c5c6bf45e6f6b5d69585c6a8b5c6aa8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x8ea8c48f58078ea8c68d35b88ecb5f8a6f9c73d59b8ea91f8d35b38ecb6076622273d5e18ea9228d2b6c8d35b48c659c8c6bf88bece08a6f51723e816d7429723e56896b68723e8288a98d6d742b87594d723e5784dbd484c3a87e577884db616e781673d59c86f62885d2c270f06d6ff6c684db8e6e7817836b6c82f70d73d59a73d599723e5571535a715359816b567f5b82804b717f5bb173d5e27cc49e7e5dfd7df2387cdde17b773c7a4b2f79c6827845b076621f7458aa7758fe7662237548b17458d773d5e073d5df723e8071524071523f70f06a6ff6c46d727d6d74356e780c6e780b6d6ff96c770a6c770c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 7, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x84d9771df52f35e3a21cf1ec92e1a092e19e84c37a91f19f91f18790f0749bf6fc6d72806d74379a78499a78486d6ffc99f81a99f81c8ea60a9849298ea60c9738948ec93129edad92e1768ea6179738928ec93229ed9592e1998ea6189733dc9738938c65df96eca295eb8d29ee6484c3616d744b84c362896c1984c36788a6386d744f87596184c3697e578984d96b09f49192e17804ef9f85d2e590f08604efa284d97609f496836c1c04ef9c92e17792e17584c379946f5691f1ad816c0b7e5d2c84d96a24f06392e19b7cc4927e5e0a7df22c7cddd709f4d420e45379c6bb9345ef90f07e04ef7784d97509f48035e42e04ef7592e19a92e19884c37891f19e04eeea90f08004eeeb6d729f0af40009f4d009f4d704eee204eee504eee6),
      (60, 0x8ea60d8f58088ea60fa0befc8ec9359e749692e1858ea621a0bf4b8ec9379e749592e19f8ea624a0c2fca0bf4f8c65a38c6bfe9ff45a9e74e884c3636d742f84c364896b7084c36a88a6396d743287596284c36c7e577a84d96e9d782c92e18786f62685d2e690f0789bf6fe84d9799c787e836b7699f81792e18692e18484c37c946f5791f1ae816b587e5d2484d96c24f13692e1a17cc4937e5dff7df22d7cddd87b773d20e3c779c6bc9345f090f0721cf1eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 8, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xad9e19ace633c1e9f7a89818a64ece20e45dc0695f34e49d34e4f9bfcb7da64ecb34e44f34e3c3bfcd6fbfcd72be645934e50034e45834e3cd34e45934e3cfbd1a67bd1a65bd1a66b74abc20e468bc693cb5e34404ef92a6518d20e46abbe76ebaeea9b969a7869be7ace64db82e50b1962ba64ed2b82e4eb82e4fb74aee7a4b3db66876b5e347b47590b0cf7bb3c53eb3c53fb0cfa4b0c669aa98f1aee325869bfda399acb0c89fb0c8a1b2172baf1390aa98faaee362b19634a399cbb0c774b0c775af138baf138caa98ecaee324ad9e1ca399a9a7e332ace636a7e303ab6971aa98f8a962aca8981ba399caa7e369a64f1fa54c1ea46897a399a8a23f9ea23fa0a19a43a19a54a19a6ca399c9a23f84a23f86a19a53a19a55a19a6ba19a6d),
      (32, 0xb74abd20e3debc693db5e345c4f62ea6518ebbd2c7bbd2c8badef8bad497869be8bad8e5c3a9eab1962ca64ed3c3a9e3c3a9faad9e1aace634ab6972a89819a64ecf20e3d6c06960ace5ccc2e523bfcb91a64ecc20e3d4c2e524bfcdacbfcdaf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 8, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 8, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 8 191 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xdeaa63ddc3d0deaa4bdfc936ddc3abdddbd7ddc3ceddc3a9dddbd5deaa65ddc3d2deaa4ddecbf0ddc3addddbd9dca730da3cfedca70edccaaeda3d1cb0c771dca729da3cfcdca70cdccaadda3d16dbdae3da3cfbda3d15a23f8fc7db80c9f121d65971d5e0e7c9edefd46b36c7dbaed9f76bd8f74ccef113d8f74bc7d973c67125d65973d5e0e8c9edf6d46b3ec7d984c67126c57115c67123c57113d3d89dd7d983d7d972d7d981d7d970d7d974d3d8c7d7d984d7d982d7d973d7d971d3d9c8d2ed52d65970d5e0e5c9ed4dd46b37d3d9dfd2edf7d2edf0d2edf6d2edefcc5b7fcc5badcb589cd1d241c9eb3ad05241c7dbadcff692b0f645cef112cd7644cc5972cc5983cb589dcad244c9eb40c85244c7d983c6705ec57059c6705dc57058),
      (15, 0xdeaa66ddc3d3deaa4fdecbf2ddc3aebad69edeaa64ddc3d1deaa4cdecbefddc3acdddbd8ddc3cfddc3aadddbd6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 9 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 5, 2, 0, 1] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0xebaa5aebaa2eeacb8ce93bbbe93bb3e93bb7e88e24e88e20e88e19e7c986e7c987e7c988e6d148e6d149e6d14ae53d04e4376ce1839fe317a6e2b990e29130e1839de1839ee00ddae00dc9e00dca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 5, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 5, 2, 0, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1280
