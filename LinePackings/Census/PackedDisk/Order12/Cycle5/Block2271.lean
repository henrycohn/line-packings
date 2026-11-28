module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2271

private def images : List Nat := [
  0xa58048204a9b0ce950048204ab30ce726d3011878d14212156818149b08e83804a48ccb2848b39849d55030048202124b1c6a5d63936d501a0b1a5c4558049204cab8d09a6d1011877d14264ed5300891add00104abc0cca490f64e97100913bd48936970090f3c5440120e408ccada4bac2ce1ae660118912212200d45ddcc011d4408cc9da0b12912200d46de0eb3c049204aab0d064ed1011477d10254404a204cbb8d25444861014bc8cea3c049204ab30d048e6e5d6c401a0d63ad3011478d10233a152004dbc90a20191a2ac919df2a5a4f011476c10265a91011477c902742d5100893cd8a20189941d538d7799eca7c6840090d331d620053ac10a12910200d7acdcc89e8a7de440090d3399410091bc948942970090d3bd44922d501a0d1adc444a970094f3c58453048810167d0d255848710146c8d022994408179b8d0010d0a28576bd12b5209231c35c8c0010d2628577c514bb6065d6602392333a16200556c90a12154300978cd8eb51d3129874c08012154818179b08eb4293019cb1a58484ad5019cb1a58450a93300978a58e010d062856abd120188e409569c594341d6408159b08a12912200d76d60ebbe4a3c68201189b55c65ce2023123010ce92856ab5101215281817a308e1014f91917895b50088a819d49a5969b2d1011477d1029d9d5129874c080940d4610177a04a50995300969a5d0546cc3ce82011c933a56200506d10a34114200527d94c95c048204aa30ce936d01aea6011c951257300547b510ac2d3019cb1a5843221650812ab88c3028f5091269636a48048204ab30ce88e8c4cec4019cb332162004eac90a982f12328919dea98ece5a6a401a0db1e8a7c6440090d61eca8ce840090f702d35118919e341495681808a308e64c40bd1448190f75404940ccb2848802ed11a55595e861a97100938bd4891a970090d7c544982f15118919df4982d15118919df471a97100934c58a0544abc0c46490f50ad3300948a58ea024d3091779570b5191121479b880bd24f011476c102b3291011477c90201046b514e6c11281a572004d7d10a40a54200cd5de0e010c2aba0a6a257838d261017a204a50ad4011914cdc63418e10093bd14881a570090d7d1445504861012b40cea3257100913bd48b42550090d3bd4412006b51509b88c01046b31507c914922970094f3c58471a16200556c90a40a12200d75d5cc010c2b3a0a6a255302505090d2be961024871a0d2aeb6819d6100954cd8a5304871014bc8d0550049204cb38d05504861012bc0ce702d5408cb2b61270217408cb2b65470a97200d34c58a809d6200d54cd8a702d511a0b2b648,
  0x5504861017940ce95c0482054530ceb540482052530ceadc0482052530ce0588a71854649100540482052530ce980c2611d452216aa80482057930ce33840b41146115240a547b6e022a2740a546c2e0229e753c0492057ab0d053c0492057a30d033040b4dd451110120c0bcdd051194120c09d5d05119633040acdd651110010c2bd18a821d3330409d9d451110120c0ac1d25119633840ac1166115212080bc9507199415d54300914cd8e356162004d7c90aa26d1011835cdc674e97100893c58a05cd26284f2c51415d54818134b08eb01844cea683963355d6408138b08a15d12200cd5d60e34d96100917d148a81848cee2429e7a81848cec2429e734dd6200556c10a981848de82429e771880add9240951626d3011c35d60690a887b6e022a278a6d3011835d5c680a486d6e0229e792a8c3c6c2011c981a6e5dea0231237a80492054b30d003ad35118919e346284871014bc8d0042ed11a55595e804ef12328919deaa3e57011476c10235994100917c948351d6200536c10a03ad511a0b2b64864696011477c902a4dd6129874c08055048710176c8d041840bc24e6115410206a224463aeb41840bd60e61152101448d106732d3808c0addc851193408c0ade0a611d3708c09d6c85119171840bd60c5111212154300928d98e708c09da8851191342562004e6d10a71840ada0c51112a18409d9cc5111073004940d5b2848301c4bca02532a95484861014bc0ce808c0ad9c851193408c0bca0a611d581840bc90e6115412804b4112a30ce1215481812b308e0284861012ac0ceba80482052a30ce64697011477c902856d3019cb1a58455004820579b0ce5300492056ab8d08be97011476c902508808de8871993718809d59040956508809d988819d550880bd64871991856570090d3bd445484861017ac0ce50880bca8871991718809d9904095490880bd1487199150102bd24471a0d9280482054b30ce0308a71854bc910028c2611d4922165480482057a30ce0280482052a30ce8d848610145c8cebb9849d55030048b28049204cab8d012212200d75d5cc102466a28ebc1650104aab8d2bc10d011cc408d3ada0b9428a3bec201189bc24a3be8201189011cc408d49da0b756d3100893c58a85dd5100893cd8a34a16508154b88c854d2610177a04a342572004d7d10a349142004f8d94c43e97009513cd8434112200577d14c64ea9011c35de06a3cc05de4261209b4669011835d5c60104aac0d2bbd0d75596100933c548011d7408d3aae0d12216200d55cdcca5c048204a9b0ce652d3300891add0659d5300891ae129d995300891add0b4d94100913bd48,
  0xbbc0492054530d080ad3019cbaa58463a97011478c902724809d59030956bc995341c34a8805500492056638d0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90840 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (70, 0x2fd9a4075ada035ea384d2bc4264f501c30e70e18f8070c49c3d88e8092ad10e8b728745ab8387a6c1c3db90e1eb486e9eb43795ea103d6307ed6f061ac88357a74195a5b0c358f82b697c12785e17ecd003ad6f81af5180a95f20527b40b653684c9eac2696261327ef0a8ccb84c9fb4295acc075adc035ea504d2bcc264f54134b120993f7048636c2332cc103d6207ed6e83b90e81b2ddc0c4a6c05b58c02b68481278480869e903ad7001af5240a95f40527b502569400ee698091dfc03914d01045600433ac01594c00aca3005654002b28001594a00ac9c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90841 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90842 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0x5c7a1c075aac16e4110ad66f40eb55c27d645166bc98a1311859af282cd7be166bc381af46c55af1e284c4915ac4d0ad626456b13006bd18156bc88a1312053effe075ae603ace001af4684faca4284c4713eb2989f59184faca206bd1912151788ca8c84897aa234bd8131653096c66c489642234b241134430854ab0414cf81f3ace)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90843 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x29fb4b01d667c44c6fe52e0f426e9ec147db400eb34250a7a823346681527948e77f64653c002a4e8015283c9f94001c3e000e1ee087b0ef83d87bc40bf5a2779b910f15ec9bbcd8417091205fad93121e0878af84b50ef25a878102fd7095951849d29c2169a5113d62490a972473bf92329d4015273c0a941c4551ef21e2b391547c08aa3e240bc2b227ac410f15a085a3de417301205e160fd04dc7e82e43f41741fa0ac8fbd2785098943ef4a11efa2d8d5222c6a911a35488e1aa4460832a545098823cda991a38620a1310c76eff2076cbd03acec8ca5da0758002284c451cf92881525c07127e837f0b01426258dfc2c40ed97636765a1426210d5d96c68e160284c4419fa7601db2f00eb3ae329767188b380c459c4614da02f26ce1793688bc9b4c5e4d9e2f26d2),
      (61, 0x673d940e1950870c8dccc89401ec4ce0f623a9969c0cc463ce642939318b7b98c5ae4387c281c3dcc0f61df988f4ac3d87be623dae0f61d0188f564c2df4854e7a42779c61534c7c9bbd6a4dd7d82779c9983c9e4aec454565a282779bc9534c049ba8b44ef38203accf11cf51c9de70a0549e102a50c0986afc4b6ea25fd0ce2fe86797f4340bd24965d45df2e640493f1bd4b626725a9b0e2d4eb903b8e14a9a63c4ddeb426ebeb965d540b1cc4a57622b2b2d14957d794a9a6004dd458)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90844 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90845 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (24, 0x359a061acfa80d582446936fe0a96889ab0490d26e0669370b344e331b27730d93b9a6c9dd0344db11a26d5cd136c26b40893560871ab0444d26e18689b64349b7f9a4dd30d26e08689c0f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90846 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90847 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (77, 0x7f97b53fcbdb1fe5edcfd2a0a7e950e3e6bbe1f35c0cf6b8427d71a61426421f5c2e0acb624565bdc2b2db495967f4ef7bec5643b13e6bc01f35c1cf6b8447af8131426429e5d29cacb62c565be12b2db71596814ef7bee5643b43c2b3e9e159c4f0ad007856811426419e159d0f0ace678567f3c2b3f1e159c8ef7bf05643b73b31ef1d991a0e8a58e76646a3af49e9d7a4f0e8a59074676e39937a1cc9bcce57b1072bd7c239ec111cf5fce3842e70e30137508e9c38c000a9612054bf402a59e01527900a4f8e052a542853761429ba4de60746d689a3750b71b5a2d40a9616054bf602a59f01527a80a4f94052a57)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90848 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x364ee71b2773cd93ba2689b58344db19ab043cd582206ac112349b809a4dd3cd26e0e689c10)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90849 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x44e68ca0fa1fd10cd447326f6395eba11cf5dc8aa3ee0549e328537a919a1940a93d2284c691426328a1319c5098cc284c6814263521d00605098c48547661426358a131b05098c686a3f64291229a26f1cd93c1e6c9e10344de41b27870d137fa689bb5364f051b27830d1376e6c9e1a344df41b27824d93c166c9e19344ddb1a26f9cd137606c9e06364f041a26ec8d93c30689be6364f029b2781cd93c2e689bb1344df29a26ef4d93c1a6c9e0e344ddf1b2786cd137de38938f424b952125cac7127208497381c49d68e24e15092e4e8497291c49c3a125cdc71274a849726424b942125cd871270c3893a4344e339a4dd38d138b67665e81426369d997d107cff0284c6e4179ce9cc9b9ce57adc72bd6f3b32f6a07a529004dcc3ab6c01426320e7bf680a92f03893fb),
      (42, 0xd582406ac1213560919a4dc00d26e0c8fb70c3eb56b8152899139b1c89cd7c45eeaaa2f7545139a94565a4649b26fa49c96522e1e28af81d48764a95969291f80348ef25802a52c1cc657d0e80368df0ea46f87821cdc34acb49a50995e46726f01529949baada8bdd1b2b2cff13755c515f03c565a0626eab59e15618f0ab0a89cd1f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90850 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (81, 0x9d37f94e9c0321cdb411f6e167b5c1e3eb62a0152d940a525289cb8a44e5c0a272e0d17b73c8bdba345edcda272d94acb7309bbe4749b26e9ed707124e4ae9170ef3dae0ea73e0f521d8a8565b9b4ddf2423f0064f6b83e8ef25702a5c1814a554e632ba87401643a00ca45c3a4f6b8368df0ef439b859596e79377c9250995d4d2622a3393740a971405295d26eb24a2f6dd117b6da8bd8412b2db426702a09bac987b5c203d7c091596f80acb6da99c0a426eb241e1592cf0ac9878564a3c2b24a67028913967a98453e41f43b26114fce64de472bd80239ec025e874d2a8a7e9645544aa29f014a94ca14de494a18723343b0152fd40a967a052a56)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90851 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90852 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90853 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 7, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0x1452e20b13d9457cb772baf4e9579782af96f0575e9e2c120395f2ddaaebd3d5609592b475dd5a3ae6ac12b355e5e12a8f05d52248ca89695544b4b27e4c1d4e4e88a2949c53092a297286d4824e8a3bbf251ddfea8a526d42115ca03c004fcb53a7e5a153f2d129e80d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90854 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0xb29340)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90855 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90856 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90857 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x6149ae3126cf1893676cd92465c4d91ae26c7571363cccac6e514b82ac4f475627a3ec109df589ecaac4f685627b46b13d97659eaeac4f535627a9eaebd323e6e97b211a91821546bb4de96579b72df8fa96c95d2c95ae764ace0adf91b55d7a66b047b564234eb042a1d608f72b047bb5823de2c11ee9608f6cb047b75823dc31ec0cd5a3ab2c292b0568eac30427995a3af6ad1d7d624d3eab475e55a3af4c551d861495731916cd821554c53a8362a8f2b1269ed6c95d4c3e37354499630a4949512656c10a8d544b4c2a25a69512d36a89697544b4ca9d2acd4e92b0c0ce996058f929c9d0d452894beb69b5fc91eafada757a1372bc05cd5da6f42eb99dd713308b896dd5b25872df90617292fcb899825bf275ad932c1452892b5f5c75a6a6928422c166072e9e80d6),
      (21, 0xb89d645fcb38ae27599713ac6cf16eb678b5b30a5c2d893b74c49db9614b63b127685852d90c49da2624ed02fe5a59713b18b89d875c4ec43384d018526b6a8996b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90858 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (10, 0x1a4b312a2970169ab1f28a5bf5a4b314a2970068eb1f28a5bfda058dcb29325)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90859 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0xd49ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90860 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (76, 0x700cce3a26668fac8dca74a6f53a53f3a72809d14fdce168da53a4f7b9f18e9cf8c84dad43b6d6a1fb6b50d9ccc962e5e0f27269ea38da2c592b344e23bf270a9e2a9d27494e9422e01710398cb037aa84dbf5420deaa156f550a3764951b94d82dca6c06e536136b4985769c7adad2636d6929b6b497d5d7a207cd77f5da71e36fdce192b5d0c959c2575e889e15891769c767856273c2b131e158955d7a24dad3ff64ad57b64f3a9b18d90d8c6d23af4591d14acce64de272bd8353a55529c9c1dae2ceed71676239ec09c70845acce94a74ab253a4aaa9c9c50a14dda6f30396ae422b57211dab908ca7270d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90861 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90862 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90863 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90864 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x1a9358cd49ac4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90865 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 0, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90866 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 2, 0, 0, 7, 4, 0, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (40, 0x7a4ea73d2753de93a9af39aaa79cd54bdd25015f2db0eb494357cb6cbd8ec595f2daeeb49474fc9903d45d193f263ef49d497a4ea53d27521e735dcf39aa779cd533c817c9e3240cef062c7849063bc18addc240ced05fc7649393b25165d692909f968e4fc99ea7e4cf1d4266eea133d75099e3a85aa5d4281e9f96a9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90867 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 7, 4, 0, 6, 4, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90868 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 4, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90869 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 4, 0, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x1f27800f89685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90870 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 7, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90871 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 7, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90872 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90873 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 4, 0, 6, 4, 1] 5 21 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90874 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 7, 4, 0, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90875 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 4, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90876 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 4, 0, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90877 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 4, 0, 7, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (19, 0x3fa5c4208901d00bd3d819eca402f4ea05978300bd3c80a10ec02f4edfe4e88fe949c7e49b0bf24d79fb267afd933c7ec99bbf24d01f6115cfa80d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90878 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 0, 7, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90879 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x1059b2e)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2271
