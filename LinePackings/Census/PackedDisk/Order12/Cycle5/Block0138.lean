module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0138

private def images : List Nat := [
  0x1101454ae979db002052552e579e2c1100a952e979db050900611d5b4cf114910019c55d6cc0184e232cb9a63434a08009457deac0114e11a09addb21224051195b44ef019c222a8dbc5331009044acbab4ef1008854acdabcf1011823220fbd57314a08011477deac81a4071196aa46b84ac23008f6552b44ac2300917556d009043328fbc573042823008f64d2b85a4610089551ed0424610089551ed30808742b7695733080e65a75595311180e442b3595b71100a44af179db512a8041a13bb4af10088542d3ab4ef0090051193a44ef0184e511959a63701142619d5b4d315008292216ab4ef0008252213ab4ef50a8c011c74cef00088e342a95b6f2201d6532633c688010d01224b6bef420196552233be48201cc55a633c68830212121ab2bef410112341af2aeb61200683ab3595b76580271a15595331200492a9179db7120045329389df72019674d271aeb0010d075aad58d3301048942eb69df4010d063ab758d3301048542b369df701152122076d6ce0118e342a35de4895e0610089551ed1008c552293bef212a8801a056de6e6bcabbd65030048ab4abbce0e300487008c855271aef21224a011878deae0094c011c74ceb04080683ab3595b7008ce2326b4c6f430048849af2aeb6011c61224b6de3400912229ed3c6f41008a449f13b6b60080643a71595b5022461008b6522f01154122477b6f0b4040719949a4ab95040419d1bacad1228a011878ceee201d664d2b19e34452461008b65a2f0288e11a09ab6f2038c222a8dbc53314248011477deac81ace011834ce8a02040819d3aacad0188c12a898bef204a0610089551ed201567327138d3534248009457deac8484071996aa4ab1291201a056d6ce12250019c55d6cc44840819d6aacad008d023aad5a67601048342af6ae762015465a2f38d330184a2328f8a67692040819d6aacad71804b327148d7581804732b348d771200482a5779db53380282257695756588071a12aac690388a30911936f502040819d49acad04040719949a4ab12806442b3695f70088c33a714aeb6018047327148d7540a4a011878deae2028a122076de6e20152122076d6ce2018e342a35de480114c119c99d6f00090a011878ceae04469acd8e3008a0118e11a095d6f20128c119c95cef09a46bbd5d03008c9c469add8e3008a9520610089559ed2018a122477deb0000ef8c9481008c0020610089549ed2014c119c99d6f02018e11a095d6f20104a6522f3a67600910019c55ce8c000c222a8d7c5334cc6bbd5d03008c0104663a755a6379c469bd58e3008a0246b9d5d03008c0006b4cdd03008c000698cd8e3008a,
  0x8c4a315693d310104a71997a453300000408d172cad142c041153a3ced30812442ef695751181465a2f49573100cc22a898bef2300901224b6bef41298801a457deb02004c75a674aeb0011861220baddf2aa46b9ddd03008c00904332cf8cd753008e1220bab6f21008833acd9ae3412280819d3bacad019c412a898ddb24081484ae76956e2004a3328f8a67644ae2300917556d85aa23008f64d2b44a861008b65a2f84a8610089559ed942e23008f6552b5101465a2f38d330114292215bb4ef300901224bbb5f41009033acdaad330118252255bbcf110088342cfab573942c23008f6552b011c25228dbc4f35081444ae7795b020052652e78a56e4081285aa76956e2004c33ad19a5750114292216ab4ef3080a92291795b720808542b369df71180c83ab3495771180c75a71495751180cb522f49573a094041a13bb4afb1a0040953a3cad1100e5327549e371100c5523349df7100c4532c99c5f43424e011834d6ca000861224b6be34100c442a938bdb79c4efad9481008c008c822a8d7c67691a0040955b3cad100c4532754c5f700900819d49acad1008683ab34adb71290c011c79d6f002894122477b6f07008232251bb5753080a44af1795b51180e942e9595b41100e532c999e341100c552e989df2008c822a4dbbe34300828224fbb57500906232cb9c5f410086442cbab5f23004483ac9aadb20118a122477deb000900819d3aacad000c412a898bdb20094801a056d66e000462328b8a5f2000861220bab5f20080a44aa7795b00080884aa76956e3080a82257795b5100c442a51bbdb56008271a17aad3390900819d6aacad0205222a8d79e3601a0040953a3cad000443328f8a573100c472217ab57330044732978a57300082619d59ad310309674d271aeb0922823009175d6dac2c23008f64d2b942c610089551ed1510a011878ceee942e610089551ed85aa610089549ed9a46baddd03008ca100ab49ed38d311215201a056deae6ac6fade4830090aac6d9de083008ebc4ef9d1481008c042a23008f64d2b02c6d9d6083008e50900611d7accf14ac6dade123008e84ae23008f6552b008ca232cf8cd3551012b51ed38d3151012a5ded38d31a0900511979c4ef7008684a966ac696100ab522f38d3301142619d7acd31bac6d4d6123008e00900511959c4ef01012551ed38d310100aa49ed38d319090051195b44ef3081075aad595336008674254bac690389034ae35b6881181044aeb695f43080884aef695751181475a69595b01180e85aa9595b23080ea5a6d595315008292215bb4ef3100c75a7148d75]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5520 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0x198f2217091819ad440d4cc818078817148816cdc010c95a15892210c9590283b114824113806010cfb8038c5f128ee611873310cfb7038c5e0f8d5f05d175038c6005d12b038c6205d121038c610283d80e38e90a96ca0a8af90d0c550d1b340c00330c00340b00220a949805d05209ad1605d05108d05b0283cf0702390683a205d174038c5b05d12a038c5d04494b038c5c0283dc01802d01802f008000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5521 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5522 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (61, 0x3c3dbb3b89ac3ac70739a915384d28384d2e23d50e25ce8324c5ff23d3e42c59dc2c5af92b10852d8d302acfc52ac97d2af66d26e383376cb42ef3b436bdb135c9c0348c613370fb2153a02075f91f4e063283bd1d808b1cbbeb3163b71a83db30026a2fdd3c2eeca82b31412d8d312acfc62c6f5a2b37222ac97e2964eb27cdbc27cd1c26e88728495827cd3327cd0826d39025ce8424c5fd23d3e32275bc21539e2075f71f4e031e83ae1d808c1cbbe61bcaf31a836f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5523 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (93, 0x2146df5fd2f82ad07e214ff52075ea2ad0002ac9ed5796c22149c03168d25ee4f05799701ce404214ff15d59a02acffe5b49d15b4a102149bb5b49e75cc9ff5b4a7c5b4a635a5a81579af52146dc2275932ad07f214fef59d4562ad001583bfd5793562149b91ba7aa1b998e0418e01ce401560c082accaf55126e543bef53ca195249ff524a02519276504a6b4f92014f92374e16b046c9594e14214dcd90376f904c351725cd204b64d44b64e52ef1c34a54f32c5abd128ebe4977124875d6434ae247da3136bd5b35c9bb46cfb7348c5e3283b94584c13d050d300269425f1b2ee9b74259bf12acfa129adc2c6f544319824254cb44f5cc432794433bfe4253dc41e4394099674099053f196e1e83983e85543d04ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5524 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5525 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5526 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x6a494861968e6894596905fc6892726196a967140f6716a96208b066d4d265f5c76080d6640397619685633c006208ae6196a76196896080d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5527 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0x854cb08194498a497e86e4eb70b69b70b69d8909b9884de887e67786e418854b0e83998284923d8399848396dd8205cd81949b80ca1b7ebbfd7f12547ebbf27d12747c5abb7b0fe77a498070b04166d40e79f3b378be1a77507f6ef59376c6dc75996074e4b173463a46d12a728c5b46d17471eccb46b70f70b04470b0436fe89c62091666d4d46ef5bc6402376403ae6403986d822b3d04d96c264a6b0268)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5528 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x97dacda3a91496b05197d9a997dac5a22af3a11f9c938918108f22108f649389c0938919a08f5ca08f879388b1a08f5b9f8788908c55922934915cfd908c5a908c589e5b487b108395e62196b04a9cd2f99cd31878bdd277507e9cd2f876c6df96aa139de0f273464246d12b728c6046d17571eccc46b71096b04f96b0509cd3338f095966d4d59b70fb8d02638d03bd8d03b99a822c9983f66c264d6b026d985ad17b313f97dc8e96b04695dad2948940108f21108f63938ae29388c8108f20938b04938ae39388c9908c52922933915cfe908c598f092566d4d38edb838d02438d03b30280b48c807f0280b28b805f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5529 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5530 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x8194b98a497d70b69a884e0ea6efd3a7c9d1a5a6c0a7c9d2a42ad961942f8a497b70b699884e12a6efd28194c7884e3a8a49eda5a6c180d3c5a42ada61949180c6fe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5531 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0xc5dc8eaead9dc44e7f86eed2852d9ec44d1cc26887c36440c2691d8527cdc1b78883a79483a79583a0deaead66c05adcbf4af3bf4b127ebd4abf27aabf27eeb04945be9327bd68d1159702bc1356bbc94bbae953b91b06b88243ac04e1b7036fb60408b50554b483671483dcb3049bb2013aa99322af1b00b169167a1459a9a073b00d9caf1b2eaead69ad8f556708b0670ad8a800d6ac04e0ab80d6aa05cfa9924da800d9688de6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5532 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xa7c9e7a7c9ef85170868c980af2d99d3e9ee68cfc86a1327d7f59268c6b5c3644268c5f46a124ed68d3bd589d3d589e8d485d0aead68d3e9eb80e3b780e3bbd2699680e8d280e8daaead6ad154e2d046afd046bec5dacdaeb12ccb6cd6cf5ad3a22af2468f6410ad4410ad75a0adaaa0ad6ea0ad6dc96ccc10b710aeb12d909b34ce6f44909b0aa6ecc3909b3a909b3f909b3da22af4909b36cc5126ca9b099ce79f1596bfbc16c246d121cb6f44b91b0ab88263ac04dfb703dbb6040c9984c1cd840b1483d89984c86b022302824102823e8b80dacc4cb1aeb718cb6cf5caccb0caad9eca8f8210ad43159442bc144bc96ccb10b70faeb12e909b31c86953909b06c853e0909b39909b3ec78237ac04deb703a30282cc02829e02829cc68d4f),
      (14, 0xd86621af2d9bd3e9efc96f34851b098a766dc26383c36445c26408851993c1d1a483cae283cae3a7c9e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5533 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5534 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xf1926eeea9349ce7cbed45fff56126f4e4d4f3c64df2a914f2a916f2a9159494ab93942193942293948893948993940c8f149b8f1449f2af8cf1944a62149162142ff0c5d8ef1201eea933dd64baed45fdec19f3db1905db1906eb940fe48959770f54772d68e1ccc2e18f7fe1ad9b774cafe6b6a0e1cca6eaeecb77312d774e83e6b6a2dedc8deaeecc774d20e9a6c3e86898e7301d77312ce5bdbbe6b6a4e5bd5fe5bdb39396b09396e79396b193968ad98916770f52772d66e1ccc7770f81772d9de5b1f2e5b0e4e5b110e5b1ebe48925770f56772d6ae1ccbce18f7de1ad99e3ca6be2198be1cc9fe0636877312e774e84dfb69ededc8add6521db1967dc98d6db1968db1aefd98ad8d988b0770f55772d69da9b2ed98ac3d98ad6d988ae),
      (3, 0x8f14c78f14b9f6d3b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5535 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xfa09acf91271f885fa8c8103f70df5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5536 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5537 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5538 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5539 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5540 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5541 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5542 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5543 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5544 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5545 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5546 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5547 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5548 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5549 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5550 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5551 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5552 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5553 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5554 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5555 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5556 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5557 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xfbf889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5558 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5559 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xfd85bdfc9685fc8ac3)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0138
