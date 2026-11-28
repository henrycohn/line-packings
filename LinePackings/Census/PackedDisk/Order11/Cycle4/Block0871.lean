module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0871

private def images : List Nat := [
  0x201503090ca49f38d5a77a869201c2430c02424aa38048184862a55a008e3090c54260121860121253c80ab1528a1e7182628b0c07208a04c0b7184c2220ba8a6e3020823123945f461d4404e805b8c2611102028a64a2672473a896e30208232751458603904552628b0c07208a01262342ae4adb558a6e30208232b302dc613088800025b8c08208cacc516180e41153709a88540659452430c0251ca84a142004872da7922a4009506bcea60a702028833c0434e8a13a0868086ab1428490f018959204e62a3484c803390d58eae4808c9ac678894871006a4a0d230099d1ca11a13aa404645633bc0224e8e3214c88044ac1c642993201924094675220312b0409cc548043468a131c891810a284823a4d1011571a04549aa151c6011126440434d8a13a08a090a7c8c0a3090aa5d13cd83590003128812a0e64c4a44080332927aa828b080920ce7198b942a02246402a6e6504889d4264648a008e3c0ce6a25501163ac264019c86ac703394201255624041468c538c89100cac0ce12a69a4dcb1a6076100a132060111474c50580ceab4a99cc486d5d0011477090dac240228f233102011d554448a1804549af8b8cc5ce91011231390c3009482a4e121b3a400451dc662e14980891890e51006855930198b83a60224627514401a13624507288034aac4c0486ba92011471410c30094929e8129f09500461e50a90024396d3c8486ba14011470090d74240228e0129f04480461c4891804541b478a543008a835e934a0d5081471122012b2428ce64455580ce9b4a988213200ce43563852640090e5b4f0954803390d58c0454e06132887890a71804951910094e300889322201ab25208e83440356488118e588049d2083314f610099d1ca11a001228c228d093eb372c6981d8400046a288c441d334a0d4081471140232081195474c0c24dc6151488008a818486524f008d5928887322022a6e309944400a1458404906709543008c93e2933988100949aa267414400a92434488308034aae5d2690119158cef1299030092a39228548033a4d5a4cc9880455531782553091053da5349a012a882be3150a6c2028833814888ce9b12b281d311a1562565049e45522869c70129c60111464c0e9919489969199cc4080485553628537101441a007554464cd048cd09288013a8869804aca0e12989332a20114e4ce3450a2c20248339868100243972ac0cc4080474d54,
  0x4851804651f19900e5329334123ac84d81808511c2530c023a919a40aa18489322f29a0c4080474d54122a4019d06ae711bd33a30ea20054430c023a0a93286510027411214106011526beae354402320b4cc0e14d8451914899cc40804a455248e2bacdc7610024408033a4d5d48064954899c9199142004a935f1a38099b08612a20149845511079c068308eaa24b1b1c651002849141290c200d283ab33a5f1a306b200027514461a134b8105119534923321ca10090ab2731c569ab8ec2004e430c02424aa3a004d584309531414e30088a326033102011d3544121360602144700e97c66c1ac80030ca2004e8225494404625e71ac0474902332905b293011c989c6b0124e3090aa41a403a8a64cd048e748808c4bce3582510118979c6b001d2511868246064c04726271ac0e0266c2184a880828d18a3224f12a04019d26d53269a8a1020e2259332eae80048280cc1008a9a62f011c811a149ada0248c24428f6ac8091848851ed580065b1d000905121c4019955ce24040c243a4daac0091848829ed28094408ce9456d012223326f4aeb278234510466261503e4a208cc48013119cb8a4ad7c811a288233120801f2510466265003e8a208cc4d6007c94411989202a6122127b560001f0510466244899006655717a04f0115469e33202a6121d06cd60148c022a0d7a480538c2452506a04a7180495191a32602393138d60019a81020e228806410232a8e980028b08a3224f011e244ab13b56024c46756295b4003288013a086900f1225589dab]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34840 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 5, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34841 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 5, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34842 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34843 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (55, 0x88c04c38cd82032efa18af5a81194f0005d5c2e3c08073cf481194c408ca742883ae1696200a979a851075a2787121116988116a88065dfa24438c0ab1cc065726c327a3422406610158486ce5343ead201c66d50d93cd064b89000582a172e250b971201194cc08ca3c15607602329e800babc2430d4104595073cf0839e7b808ca640c44c206268901194ec12e3620b33c504b91c025e5740c681806449d022d3e8116a8c065e00002c2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34844 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4090c7a048634fe16ea2e3c093e0b6c090fd781cf3aa0465183d91339e02e947436b87701e51696209d02a2054bf4a720fd33634f90b4fb845a74362a3f8e3634e11b1a6785a96f02a1b47380b7f0e86d6ca2c0326f12093634ee94500c0d661505e57b9340bc49492be4cc02266406981903300c81990c61770610bcc188dad088b4d062746e194a4f2f2bdd948f6e8a4ba7c5460b22597ce1795ef0b8970c5a1b591125e616017b04035d43628052b94a3920bb746c507654659229174b1458ba87087c20975f116a5bb0a86b687436ba4f0616169f6f8a8e8447a57144d838d25979502d119c8a7f0a32066524176e0d8a1608ccbb0342d8d05a682914be1c16a7e83d3a3b1e966c909ea50805f583e54341e8daf8e86d7c1d141a3832fd1b14810d0b640640cd0320669),
      (12, 0x450f351686d61102db85a1b5a430bbf0892f344480d21c66a64219aea0c4a7062bfb6313fd9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34845 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34846 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4091bb9acc2a5a2679ccf83ae65b8d8aa5f1d0d8938cbc83d53624e6331eb1d3a64f2c665d64cc14732dc6b152f96c99828d523bac2660a7d92f9b8a97cd24cc14f291e7205a7dc06c49bd4ea1990b52ddd80e304a065795032c39b125ecf647947b23c63d91e39ec8f210245e2c65a49622ea4acd65f0a8ce885467435717d42ecaa597650e0c6594f623258acd65f55abe24ab71bc54be6ab0a313d48e5242d4b756038b3a8195e140cb0cb459da5f421d2cd660d52f9c0bc83d3571fe72eca1bd68b25cb65f1159acc3ae4a41968b260b6658459acc42d167711cf512b3598458b8ffac5c5f55c975aad658555b8deaa5f3594f1642a471bd1f2a19a89f35940cb0a9f25254e8a80269eb1d34f57a9982b24b2ea525992c92910e09383fe48af6e239ea651cf5148d8a0d),
      (14, 0xf647f27b23f53d91fb1ec8fdd02464c9f24e14f926f27c93893e49be9f24e03d92271ec9128f648967b244c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34847 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 0, 3, 5, 5, 2, 1] 8 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x1a614dcd30a72)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34848 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 3, 5, 5, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34849 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 3, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34850 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 0, 0, 3, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34851 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34852 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34853 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 3, 5, 5, 2, 1] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xd508f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34854 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 3, 3, 0, 0, 3, 5, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34855 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 3, 0, 0, 3, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34856 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34857 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 3, 0, 0, 3, 5, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34858 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 0, 3, 5, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34859 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 3, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34860 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 3, 5, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34861 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x6d0d8ab686dd9ba371cf312fb768dacba06b75dc02cee30bcb788020bb80599da36b4ea16dc740d753983839cc1ca8e51a657185e638c2f35c2160adf13406e8dc5b686c51b32254d70bc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34862 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x3f85701fa45c2fd22e27d8aa6be05545ec1dbef500f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34863 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34864 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34865 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34866 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34867 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34868 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34869 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34870 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34871 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34872 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x42caefa120b5705125f831963c14b4120722d3001586)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34873 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 5 29 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x2241f731143dc7f3179bd402dd80e5523d112d87bb2a93c18889e0880df1341831939b7cba3e1659bb0b12427f0ae9bf8cc621922dd0014fe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34874 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34875 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x8d07b84c43b7e621ebd2f0b9f828931cb0b892585c4b2a279a9513d04a4059a4c5c6720279e9013e6c900a06444f4b20279f8f07cf472451e3419df1915b1800aa8c0056b62c1501150041)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34876 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34877 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x9b0ad2cd855367e2b592f0b9b8289315199b5688ad21425690a12b45ca4059e0c65ef3c3a41829683500132e7e65ef3c2d069d09314e245ee6c26991915a58c8aa6c0056b2681737320167)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34878 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 4 8 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x1495a7f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34879 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xcfbb4de75e004627fb0313f7dcd26abe69371af28c43982eabc413ed660f7c72c35fd8669f9c334f1e1078130cd2d1912e9bc8974ce44f7ab282ed7941767ca0bb46505da7282ed5930acac8974ee3c4e8aecb5387811e4c6428a5d608e2d2d0eb8b66d1b741fdd9d8280a2b2c76b10b5b4b439d9d03d6be0835882722c41392620e45710722754434fc324c061102770454482e3c04121fa46061ed8487e937f628cbd41efdf56ba6fab51d7a83e0bca30f5d96a10f0205f0f88e1bac1485c9991ae08fa96e83a0b624e21456a52d62167696894b3a07a5900bbac807cd63077eb0840257c0bf6be08335d5d4ca9af99d4d7cc8547f1b5b439eaeaea2575750ebaba8ec072c3ad8e96c3dd96ab2ecc0513fd1ab15d6d51898da2679b535f3ba882f5538171a9a0ef54b0646),
      (10, 0x1062536831140d18f01e8c7997225d2fa34543c89ef4680c9cc62bfb4315fbf)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0871
