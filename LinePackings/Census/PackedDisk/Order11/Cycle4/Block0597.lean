module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0597

private def images : List Nat := [
  0x64dc4026a2341748b0804cc4672d6674e8204584449ea20234119893004883095929f2341b51012e22a8672e60136082262e20275119ab8d1c402662335719b8804d4466adc682ea013648208803310a9d22f11804641d49a5623008c9ba914ac44019885525178046648888d1ca855c81366032ca09b9026c406594c01326e2452ba880464dc68a5750008a9184d821d332e34101ec222066d662025c450804756069a56d71973a081161100119d4222336a844019ca65533888803328a9a62f5498404682339261008a9222fa34c01228c23e2a9a04a950c08b08e30048930957aa319b0804d44672c460119074d3558806745449a59499991a080f5111012254301ea2320675662025845080674d44aa591100ce9a8898b28f8a480ac8c2536334900fa184a6b848848c0a288c4c58404e823396e65533010f1508c012a6e2452caa66b202343098f100cca20917aa51a30804cc4672c0254a2603d246080454dc68a59500804549113bdb0928807d046625f251011a08cc4820a201f21198911804539948cd223008a9b28f8a6481008fa31513d502011f262a270204023e4c544f17a8809d046624066464203d4441802449847d15171993a081151102200cc42a3493c40332882464a788c0229cc95229009109180f511823008a8b2547a44c200d49b9698894401a937313168912a1811511d101154309b2438c8100909314fac552abc043b502899d49804b6a08271804ac54c4cc4c300949214f8898601274429f1899949804b72088341b51026e228c01224c23e2aa49147c44a3b08030048830957aa52855ab338692028a945e021da8120cf6d4409c08a3004aa308f8a67233db510130228c012a4c255e98a66c202343094f018486c24f2aeb454e2f010ed4098400914549e78c90201291628ef7d1840466232d223008c83a695d66aa45e021da8144cc9d4025b9046008a91855821d4332330096e4118022a8613e48831549c4043bd0262ab3880877a051a28807c8c2435f25101581848688803310a8d1f2100cca208f92a023008a732914cc125100f81848688c022a8c93d318d26b33d8201130339751026c222505101571848688803310aa49f0100cc92095829cc33a7500970410066466012dc82098601274525f111006729934c6917526d120ea200c81008e83152ac8cca44025b904899949080f5110261804a490a83c4c30091a21527d0cc940407a888,
  0x11012923098a43a48100958b1477a8801228f934f155271780876a046746750096d410cca466012dc8219919d4025b90401153a984f6a202535f530269242af61011988cb4c5ec202751196933a6ba804d820958a8807c8c243440229f2444eda890dac8c08a88e129b599811491c012291611e754c0454aa613da8819cb9d0408b08801152a984d821d5828807c846626af51011908cc4c902011f562a2733271a080f51102442b2301ea230487d66402e066522a201f23090d011949a051599c2442b32016e3326672ea20458445404548c26c10e1566e43600228e651002a49c8834ca200559391069a08102b26114f12dc604ea823222930c0ac10453c54618119208a7c4cc950025b90414d6604688231e09b8c25d488835ae9d60241d440024c30a34221cba99928080f5110b33ab31022c2204c200d1a397349942012546262f9808aa184f6a206408049518a8bcc810095931517b28a202323090f599d3a804d82082718049d14c8a68022a4613608744cb9d0407b088909548980f4918650804ac9898bea24424603d446544a944c07a48c60804549113bea6408048498aa3cc810095831527aa2c20274119c902046849b5595e2200cea326b4c64f8204da80cb288803394cacd31ab269880877a84f8a8809d046624403328a24e297b44aa4cc08a48e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23880 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 0, 6, 7, 7, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x90a5c088f9902895f0223ea20e1a5006846882895fc1214b60608de01849b80c24f00612760508e800046900c2dc80616e00008c6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23881 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 4, 0, 6, 7, 7, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2906b20f897a47c4bd43e25e80a88b393d546c6c43ae507a9e0a874b0d4290c5c2bea4f551e1911560c892e498f56e4981be25aa2e8c88aa093030a46744b2207f80f897d46c43a83e25f40a874a10cda888075ee150e95170afb10cda8c8075ec403af5219b5390cda948075f02e1da41f12fc0f897dc7c4bec3620471eb0910c8f75074200e150e001c85e28d89f983836323627e51a858c8c8bad0647be82b1fcc0e0d8b0ac7f28563f922b1fcb0a88ca0c051705a41c42d20e016906f8b48384564006151a521590008ac8000564004150e97170afa0b483cc5a41e22d20f01690790ac7ff0563ffa2d20ec13076d0ac7e6c563f341300421180c88a047a04c15962609231286fb88c06804214801f21310e0d8c06c7ce8363e9a180f2f0b052885823682a1bec130033),
      (15, 0x16cb6fc6c4faa5c712a0a88c30d42c686028ca5b2dc31917530c8f7b8b2ddd24981bb2b938b0c8ba88a8fdaa3d41a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23882 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 4, 0, 6, 7, 7, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23883 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 0, 6, 7, 7, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23884 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 6, 7, 7, 4, 2, 0, 2, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (36, 0x3913251c89938d01a905f0afc3386549c85cf8be14845f0b143614771c03fe4be14805f0b1237a5af17c2c54d851da6a3526351a4a9a03514be1602670ca6329be0994df18d01a8e5f0af83386541a8e4c0d01a7c670ca52f8588994d324ca72da5f0b0030850298c2688c223da5f0a27)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23885 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 0, 6, 7, 7, 4, 2, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23886 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 0, 6, 7, 7, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23887 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 4, 2, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x592f0dac172fd64b944b03d584906c9a4836491466be8a32233f07ed228cd8d1466c48a3225451912228cda51466d08a32274519b524836a1241b54920da95493c9aa49fccfc1748ad54615493f92b55188fc2054ae40f655aa942b5522d5aa918ab553a532c11a995f7d4cb006a927f5532bf02a49cf54cb0087e10203f080fa919f1548cf8ca383f450c70027842fd38b0729c58354e2c1c1dc09c5360a30990ff34b01ba24823d12811809209684904afa4825a92412c092095e4904b4a4000010400268f14da46894b1f830d1145bde8a2dec4416e2a180ba50c05e08413a34100058ac9e10fc175c2b27821593c08ac9e0cfc21382d2e134095f80b4b8545a5c282d2e163f07f78b4b8705a5c3a2b27881593c48b4b878f81ce2260adc3d070e9e43a18ee04fa750bb5),
      (31, 0x2d4bd256a57b8ca1c956406f73185e4d6c162cb6092e6199a18d8a04d4cb17c7e104a5b058bb11100186668eb52f4a5a95eeac978798306cebf2abc5a97a42f181e97683f8b8396649068b248345d241a2a920d143f07edad82a3c9308c4b529b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23888 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 4, 0, 6, 7, 7, 4, 2, 0, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x60c0f5b49a3e938bedc9c5f6d5e303cb649955241a06920d054906820d880a95aa8eca921de56aa3bb385c695c716eab553556aa582b552c556aa8aa657e3532c03aa487814cafc8a921b4532c043385c599c2e40a467da5233ee36e3809431c029e09f54e2c1e2e15fa538b0767701d96c8ba2a50230d2412ec9209734904bc24825d12412e49209774800010ac9c206c43982b2709670b8a0b4b6805a5b46b522961696d08b4b688564e022b27021696cc0982485ac035a1608d84800163385d39a82d6a4984615a9102b49a3f560b69cbc63c6581d9ea4835f5241af8a65a5b532d2e3385d2093084649839c60c0f0349a3f138befa9c5f7c5e303e3452425241b0a920d874906c32a485319c2ea22d2da71696d40ac9c10564e0a2d2d993d06039dc07199a12a2900030),
      (96, 0x798d1c13d56b49eaa283222b419125f131eae493042c4b54551911583b1a5e1d8d36cb837b81f0b808f85c087c2e003e16ff78346abc1a359d6395ca4682624c103926082098f570ee693577349a3b1a5e5b24cb03e17051f0b820f85c0c6c4098ec69b3191eecafcd2447c2df03e16f71590a50706ddc5642902b21471590a4bac74ec5a44942d224e1691260b4892c5a449a2b21951590ca0ac8659d639602d227016913a0b489c85a44e22d22731590c80ac86445a44d2e8148e1305678982495ce38dcd601af728d250f85ae1c425cce10a500b046db7c5a31ba01f84f55021b10e429963019c2e1ed4168e27aad193d54116a4534b5221569347db0607e096a88ab522995e303c2f18f01706f6a920cf849067ca4833dd2419eca65a4a532d25b385c2148cfb649839b),
      (69, 0x323ea980ab6a43175ed8c2f511018cf87a536430f802163049083ea56f8b492f18f04647d290156d35f9a8ac197b41241a32920d188209ab0b4a71e043ee8940a265e31e39bd287138c4e6920d954906ca0b4a75e04405c940a33451913228cdad241b570156b780ab5c3f9e271f8c4fcfa19ed7c06e10b4a73c647d622d29ce7b92b9a5028ed8c346a940a3a6196f18d89fa1e0d172eb1d39798d2eb0cf0e1865bcc322ebb191efcbd1dc40930420bf274219175bbb1a5d88ca6f4bf392c1f0b768f85bb87c2dd83e16eb27aa890d88769e0d176eb1caf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23889 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 4, 0, 6, 7, 7, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23890 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 6, 7, 7, 4, 2, 0, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23891 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 6, 7, 7, 4, 2, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (95, 0x4b8fbd202adc71636969a0d4bcd066ce5c4995271a4c9a0d4e9b0a3c0d840c3271a4a8d90d74805aa644406920169e9912c4cc89632644b1c060aa30304868182b0a3650446f49e8982abcc7155de4e34ccfa19ab971f79c055b862c6d1cfa1a857d0cd14b89324de4a31271a47938d1ecb0f10254782afa19a7938d33ca4e9d1f435186c28ef949e4e9b08180de4a17271a64938d22c9c68f16a437b20169b5a90c4c805a596a4eb325384e929c268182aa40c1223143936891c8d81824000c1580b528cf5a95e62d486f2402d38b52188900b4bc6c86c63643612016aa900b55c8880ce44406520169f900b502d49d623ea9011c54a6030555018244a364e6b1b27348caa3f46551f62c6d211636880305520182a940c121c06090f8a13aa4489cb40c1202b52bcb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23892 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 6, 7, 7, 4, 2, 0, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23893 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 7, 7, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23894 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 5, 0, 6, 7, 7, 4, 2, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (48, 0xa90d864889fce4440a9271a50a90d89d409f62a040954e08de8d90d7c805ab244406d2016a18d90a54805ae00c155148214aa6901b5348152964094060aa60304885349fce964fb00608f4030561d209e12364f09430aa8a2852651c6c328e36273608bba18561d1422ee8611e9430910a28468cfc5ab2821439430aa6a0850d4d829327e2d713f16a19e0d284ec237a7014353608d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23895 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 0, 6, 7, 7, 4, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23896 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 6, 7, 7, 4, 2, 0, 2, 1] 8 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23897 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 7, 4, 2, 0, 2, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23898 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 7, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23899 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 7, 7, 4, 2, 0, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x15a2e4dac96d4d64b6aaa854a95429fbab92b2550a7eaae4ab1542a52)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23900 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 0, 6, 7, 7, 7, 4, 2, 0, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (60, 0xbb8daddf92de2fc7dc37d57b9b918545e85bfaf02f13771b5cba9133da06bdecc4fb7681af1b52583da8f716c412df681ad9b525805a8f702deadbf72309fb10678a104d3ed4495f620cf2b40d6f5989f5ecc4093640a17b40da35c52c26d47b976f56e0b69d3158835e508273b6a24b6b106bd5a06d26cc4fd566204eb2051657486a2c41b1566202cb205185782c62ba504d5e0af5ae93f75749ce6c412ab5e0ba3ae93f55749cc6c05b73602dbaaf05d15782516bc17555d2815)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23901 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 6, 7, 7, 7, 4, 2, 0, 2, 1] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x302179d8a3a46c4984be24c29f0c2017810bc4c28672e0c2c8b02179f7520ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23902 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 6, 7, 7, 7, 4, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23903 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 7, 7, 4, 2, 0, 2, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23904 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 7, 7, 4, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23905 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 7, 7, 4, 2, 0, 2, 1] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23906 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 7, 4, 2, 0, 2, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23907 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 2, 0, 2, 1] 8 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23908 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 2, 1] 8 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23909 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23910 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23911 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23912 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23913 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23914 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23915 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23916 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23917 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23918 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 2, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23919 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 0, 2, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x6302ddb1816e78c0a7a)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0597
