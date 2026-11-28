module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0425

private def images : List Nat := [
  0xa4cce00990411526c0d572c0448dc49a61502da610082519107b65543c4a3024c242a02090e3320bacc02229cc3553093aa0218505224d612915480f408c869a02051c454dd3010c2aa9106baa68004c9208aaccce009904114e6101454c4889eae64c04345424326405151121e7ab4d01010e22a4ea900c54c4889c403424d42cafa21a680812711549204a3020c23ab04900e6544a99c936455403d0233aac980868a84801848229d19b2a033aa460a715200d340404388a931c405153122279b080a2a2243cf17a05454c0461eaf40a4a8808c3804693a04aa58aab8d0009924114201194522277c8402394c44cf1a49e81515101187a308092a2243ce0610125444879c0f40a4a8808c3ba624181451191010469214d851e2400ca249cca44d2009c4829954c2a24180e5119310248854c55b9802184e83112aac4801206931d55c246708086115474195010d35090c24d2ea0170308c083655115e850082438cc5c2931280441a8e849ac99015724d058c04128c873650aa24251810611d50088a730c9ac24ea326021a2a1208e64d5404502311948aa407a046440ce1024c22a8023282519f2440c012a48815b574d2405191129e7011d53404d92142019b2820afa284033d1251634611934ba805c0c2820ce1024c22a95719820414444a0e6540434d4240804651483be5000911550879b1c68224013a8a230488540654dc4600c24114e8d19372480a3262544e033a6460a345200e3304082888901cc980868a848040ce1010c22a4e809060514464e6e120c0a288c89a001308e42a9364c04309ca442aba99c2041844480281aab734a99ae067081261114908c083aa462575100ca24dcc4c5061028a91191791f48b2604acc2998026128853e336008613948856023026ea912b6d00c24d3158cefaacce1020c222448c94ca012e3090f9361511566041667081261114934483020a23ab269a02021c455151a3d12115a6001c460946a49100448c128d4921cd59a02049c4451ed348404408aa09c03209062a55140065110e652487c950a88ad3000b3384083088901a241810511d322a5165009718559998203944441c600984a21519d6024180e51193688c09c2a47256d118128548e4add53304082888941c66081251114a4ccc101ca2220a8b28020a6e32002321d024aab6004e3328484d2a854ce1010c22a52819c2021845509154d94025c61404604dd52312b,
  0x12212301ca232a664e820394444004548c26410ea19cba88106111233a75009904114244284029c6648487d480540cc94ccba880e61110a8910301ca23262618149388a8a62a202927890d3c5c404ea93356399975009d0411910114613a486d4403394445191931c404e89341634b080aca2253cea6466020aae32229202757894d3c5240566f129a7689123020a23aa6100924414fab5a6850404388a918024308e92a9162880a4a2243ceb33a8204184449ccacc0434542440cda8808711528808a3099243aae122060514464dc65d440830889080672888a3250a2880941e2434f25101583c4869e667540264104530045184e92215100cc411d2542b09205453c0461eb040a4a7808c380cb9880e6111000910301ca2326e3328204144448c20120872a556c0cea080861152599d51020c22253332820394444202448c07288cac4045184c921d46008a309d244286408109388aa36667500264104554488100a7199232040a41c4549a2618148b8899adc6848806204aac58404e89339638a880ac9e2434ec510159444879de244880540cca3994980868a848909102014e3328da89060414474e34010c26290e9cc0c2468953ce3454ce1020c22a509090603944655c0612744aa271b8c01309442a518b00430a8a43a6d41a02051c454dd3650043454242046051d02326b71840822a4549ad9090604144755b5340404388a92046041d2232ab708c0a3264545301180e6548a9a6a0309d05a24d2ac46051d323229588c083aa464d2403ab34b1633c6b3010c2729106d5c0218505224d24d897500b81840808ca4125463813338482560a6480613e8d444ab849c6ab16022475838d362c0448eab340027490460046831c4acd2a6c8d01010e22a8f920545440461c159a5d120cec52a2c98082ab8c84b880a3262544f2428546440471e5040a8a7808c3c840328946262f042a974c833b155689060414474d4201984a39338cea67004c8208a10144a4d0c3c5e03090453a9164c0c11888a424a780ce81182acd48038d01209592982800c82498aa3ead81a6e5808918a403288873291802a974c833b14e04d3489067628550190483152782602184e5220d1540471a6a64530689060554474c906395404d02341a241814511d3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17000 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 7, 5, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (92, 0x2a0dc81112ea0a8370c521be11d0c7e85d45102aa5c8501b99009ebc93d17542aa7304c3a1b253fa480c501864db40326dec2040e400c50cc64db3e326deb1d0c8a12426f492137c326dbe239333910fb2064dbfc326dd306c2550dd30c486fb544081c71c0f230e079147032e83e1b3f06c21f83610e41b0864374c391a3bfb0d1dfd468de4a3a36171e96d58e8d860703c7c2645261332140dd3a6c68efe632860d0198a200cc54460e25c0331790198bd8b96554583e100d8429153ddb8a0552c4ccda624813f1100b508413283817be19287b0f85f88702f7436849e192aa802320405d45300628061751420aa971804f5f0242524121291080afb0382eb41b087c0d8438054138020914c0cbfaa065fd402341300cc50406629c013d74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17001 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 7, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17002 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 7, 5, 2, 0, 3, 1, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0xe079647c36d83e1b6d2ca1d88dd2f18ac7ffc3477fb1f0db415900bc7c36d2374bae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17003 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 7, 5, 2, 0, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17004 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 0, 7, 5, 2, 0, 3, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (82, 0x13ab91ab12837432c91a6da7fd6250708659600908d484846ac1c16609e6699579c152b1740d570b22a92fa55497d32988b0948ac189184b048c20e281826424234ea341184f32cca8182602423509e5b12032fe1a758a2d3ac5148659c84dbb4ba196a3424234c983c034bc3f223d187ccf11c89488cc494213a460fc11e9d167271b6462ca5a31652408c83c7271b7462ca5011907110b9ea885cfa453adf22173d910b9f6885d0d442e8221994a4202c1a8471543ea4da20a0a2102fc507f84b13ea4e41ee2cc0f2c5267962923b2c599d04218e4e50e7038af37a73f1b5c588d4970e69625233c54199e29e4c8c0286200b23002d29781880ba65e65b2a61)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17005 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 7, 5, 2, 0, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17006 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 0, 7, 5, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (65, 0xd0596d1a36378e064987c2fbcd05ac5682d5f8d1b1b9b6dc88bf1d9d682d538a9eca9a0b2ded0596c1a363c34165c9a0b2dc346c75453a74a216f0110b7acd86cdf1c0c95b416b0ccf14e2817e3f6bbf8c0d1bc39ab1bded262216931178c1c5407c2fc2d05ac01a363a33da194cf150a678a7d6633fe088046cc00b44ca06af64a96631d168988a5f4b8510f5b9e2530943d170a28a3819295c28882e144456e7892c250f5602715ae145197e3b38bc36c15d291c2e1444970a226b851145b9e2808804696a07d8b204fb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17007 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 2, 0, 7, 5, 2, 0, 3, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x813ded4052e55b0e1fee91dd97f8d5c3416b2d570b1af04f431ba6db0d1dfa9ef1872ac5c7a7525c6361c339faffdeea4b8b6c387c8e07734703b9eff1ab34f333f2b0f39158b89afd7ff17827973c13cc46e9ad03474887ebff93f5ffc068ec9ad059747db5e13edaf11f6d7869488c86c38090e077514682d29787eb4f334019e243129119af88b347bc6160d1d93d14e9bed87014748eebb416b39291090f78c2a1a3bf4b850abdc28526b851c670a144ae1471c703b98f4357670a1573850a01c28524e1428a5c28e4ae14721e69ebaea3fbc751fddbc11c55d47ed2e13214773ec9b84c811d4971cec718f751fb5b7540687c3090381bb51c0dda3a476ddd23b6ce71b1e709908b896c41c4b61ee54e11712d87384c7e86e9acede6a8d1a39a18d1d22570a426dd5018),
      (20, 0x562df6c152e85f6d64cab858b82a5d1361c3f5d23ba6381dd57f8d5a27999fd5878f2ac5bd555c2c73c13d046e9e88374dac1a3a453de2ea1ef1876347650)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17008 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 7, 5, 2, 0, 3, 1, 0, 1] 5 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x1a37882fc766e504127266f44682cb5c9528fc68d902d05970813deda29d38d14e9da885bc280a5b4361c40202947ad870166c3670a216f6c703b60381daf1c0c9bbfc6ae9a0b592d05acc682d60bf5feaa26fed7137f6d913f1a8dd3be06e99263477e47ebfd48dd397868efc7137f6a1a378a44dfdb1aefdc0d2621f6931168c1c545d23914bf1d9f908dbeb416aa1a0b54d1e52d28f39a90a9ecb60a96d26d71e056325144dfda23acd21054b6a6c3867b61beea362a9d137f7189bfb7c4dfdc226fee518687182a522361c0622ee3b4381db411008f0880585e8308e97729f4f3340ab1920a282cad137f6e89bfb48c1947cc00b462104bf65035944189860a973f0c698d748eeb4410d5220c4d2374f3f1a3b26439ea5e18d3230c699218328f42844ca10088b07126e),
      (2, 0x703260d05ac7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17009 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 7, 5, 2, 0, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17010 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 7, 5, 2, 0, 3, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x80a5b3d1d5d70703c7f10460b88339c8dd3bd68adf58fd7fc589bfcbc5d978860e259137f96a1accd0b96550583e133184b4153ddc1d040603817b73184cd0c9661011901c202bd7407d3202340fd01f4ec24252012128f080afa8382eb27eac713d55ae9eaad78208ffa7eac6f3d55ac9eaad6cf556ca7aab633d55b01c0cb40f861625f00833184ce1a364a0d1bc787032cb2f80281a378e4ec7bf24cdeab266f5664a9650e065ad70a22eb851485c288aae1451d70a22c1015e93a080bcbe015a63099804640602340e84057d27048cd382270280dcf1406e726308432f7ed09b399f4d9ccf0a03730501b9698c20f325383e6ce6773452149934e1cc9a67e64d38532699e080af604057aa6308452f7eba023410011a07a590cad2a38a58bb2f04a8e2e060e25b2a38a6),
      (48, 0x1c0f2c0f86da9fb004c374d711a3bfd0e0793a98dc554c6e2b1c0f2bb850a0970a3954a4029280dced01f4ce6ce67a501b97a03ea04d9ccea64d36c4c3ee11c0cb7cc6136868de44381e3c2041190d1dfc4583e173b1efe9d8f8d4c6132e4cde8f4853ef153ddcc99bd226309ba4082311c0f240e0791c7032ea3e1b407ebfe344dfe5226ff2a374c961a3bfc0d1dfdc68de4d47575a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17011 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 7, 5, 2, 0, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17012 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 7, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17013 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 7, 5, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (72, 0x2a0c3a1506deed6f2e95d4a5dad35481406e7c2ed6f136733f280dcd00573849ece00541873b8b286dc59428a830e57164f2b8b278cc9a6b0887fb2473f8e0bb5c004057b42ed6ec04682106c2020484a2ee2ca16065fd300ae6b8360ff84cc71e5d284eb72c7f8484a4c4c8a5226642bb697db0197f5ad6f2e6015cda8bb2f0805736ed25d9d66285ab238c71506144a83092501bb65f8ee19506c70a8365b625a1fb12d0ed85679abc550b5d4a67ad3547911004ab4d51d59665eacb0641406e9ea2301d4f1bcdaa8b1255c4126aa2c4d521e01a88c3084058aaa22fff4f1bc6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17014 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 7, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17015 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 7, 5, 2, 0, 3, 1, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0x2a0dc2dd52c7c1c1764a92843b31436950611ca8364e541b2bb12d0f5c8a1ec8880735a6a8c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17016 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 5, 2, 0, 3, 1, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17017 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17018 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 8, 5, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0x2f464397a331abb16895e8c866f461518363acbb14d9e0d8eb700bf5b7f2e23bea569de8c4d6f4642f7a31c6bd1899de8c85af4638b7a3132bd195d5e16916ec59b7762bbc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17019 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 8, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17020 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 8, 5, 2, 0, 3, 1, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x620aa62f468cd7a3300bd190dde8cc66ec5a27851fa1bd195e5e8c7230c4bbb851fd1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17021 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 8, 5, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17022 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 8, 5, 2, 0, 3, 1, 0, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17023 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 8, 5, 2, 0, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17024 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 8, 5, 2, 0, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17025 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 7, 8, 5, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x1961b65c814516586de31c967f961b66c8144fe502ebf2651578b1ac7c58d67e2c6b2b163593902899c7259e63098df1635a1851fec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17026 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 7, 8, 5, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (57, 0x1961b1ad41f3fe586c5f8e9683bc17eede0d596f06ad3886d75a84b44d41f2b709aa27783583a84b41de0bf3ef06aa3783555c1354cd425a3efcf1a77e7915bc1acddb14566e965db642e6bba5ad2dc349ceac6a976c407b7d484cc991075fc835f489049b521bed22412ec85ce760708ba44827c99147e91209b489051ad1fbed78fe36b47eff56354da82494d304c9e912057449017a000ffcf80ee670418b281665940b34cd1310e4ca31b265747985fb8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17027 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 7, 8, 5, 2, 0, 3, 1, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (51, 0x6586de78e9689961b67db14636502ec3265159bc1b36e3a5a3ef05ec700bf57805fa9de0bd75fca613b6534bd437b8e7c0edec85d6fb0d285b86941eb8f7c75120eefe447db2175de91db069120ef5a427baf2144d6909f6703f77281531d06a84c994d2e617ea79f067f9c0fdcc02fd56617ea392aa4dcd84e3e4aa6a72d53b792a9ab9c09c0c02c215fcb80f381fe1a437b7d21bdc6b49d8b5e4eedad2763)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17028 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 7, 8, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17029 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 8, 5, 2, 0, 3, 1, 0, 1] 5 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x3c02d79df21c0ca05d8f7ca027ba17e1dd0bf6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17030 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 8, 5, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17031 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 8, 5, 2, 0, 3, 1, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x3d036efad214af605d27bc9fcfd8175dad2784f40d8cfa89f9bd0362dad1fccf38d296b4800f5a42a5e42a08d693d5eb47e93c45c77ad1fd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17032 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 5, 2, 0, 3, 1, 0, 1] 9 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17033 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 3, 1, 0, 1] 9 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17034 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 1, 0, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17035 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17036 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17037 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17038 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 0, 3, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17039 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 3, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0425
