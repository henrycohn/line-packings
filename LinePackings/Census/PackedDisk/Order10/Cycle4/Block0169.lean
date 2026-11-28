module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0169

private def images : List Nat := [
  0x5ba336184022542200cc74e2950880331d28a600408ce64d651022a231d349e4c4b88011a0b989c60114c8a4027180453229041ed408c022848200d06ae6e58db34c1c40184a3008c8a66e58e134b98401850200ce5a66c13880332698a9e75466c4900204046935657a2408a88c724673304022a2f9204d01a135a5c48826a231c919e62818046392b04c8c8a4677a84f011938a56633402549f14912c9b88011a0b32002549f161246508047313133840231338a9409b08e824679b12e2004682e004b88c54ce38a9f24080669406508046262f0304022a277a00c8a4803094f120c0229f19b0483008a93e2c12080349ed5c0026115283ce9929f040806694064080462a2f018801220d7a8008a88c724670312e2004682c0a8b080119c933040229f2821ed941023008a13880331319284b019d34c5848b24a200c243d8620048849ea71880121b28aa464080462a2f120c0229f28b1ed8c9023008a035f0408c02280c8a8803090f120c022a127b22c5cdc600905139860110a944d2200486be2a20133740cd58c6b74d306980432080129f19b0ef4c64c5080441942011cc9c4d020048935ea1a5919b966011d04ac80309939b92b200c2644ce508046263201a4a1220d2bc029b8d0434ab93402445e751004940ce6246b64c4022a277a24d0095179d24128c0232514b9d04b08030953339020118a8c98a9b88011a0920133638d058c804b1d034963128c0232334ba064080462a4f34080121b27a9e88c9423008c9a404644ef5084a818046393363a6a200c2444ef64e2a408044ba6c200c25440a9b88c89c697240464cf150852200d06ad2e63a69200c25440e408d09acad1408033a6b4b050200ce5cd2c6c1f2408c02286b72670698048aa6c200467240a7119389c69809c60114c9a40c119d38aca83bd9192902012604b08e341633304022a717a0126115179c699822c2284879c103090e934ab3304022a327a1ae941023008a048c2441ed2ac0f119938aca80408a93da71a586200487424a1a60b9b98401a6c8a4803094f1a5ab9c1c401a6e4b080309510394464e0919c715a66e6100692a2c20046725c66100242a511c5c99b14401a6c8a8803090f,
  0x33a4a101844c44e510069b13104d0233a2b2b4cc408049aa2f8a40474c6b6980e9a88c82467339420126c4c44c818049392b1226e3014464453200ce5a62c34880129f14b2229b880419ab14c80341ab4b8116115379c6914c80331317a8d11008a7c9a8640801226f3a853200ce5c52c99a2c2010253c513008c4cd6e148c0229f14b00c408048a8ef01270309487b4049b8c25220d331020124a7c192408048a8ef84880121af3a9f1129b33a4803394400a086c9af12a513a48074c801222d3a9102004a9bcec50a2e201066cd026ca0e019651218401a0e5cd428b080419d3129c60124c4c4cc408048a9f26bc48848ea201cc408049a8f1740801226d3aa2f011523b5020122e309486cc4861804829f20122c3094874c486100672e71731738180241448510067327101248119d05b4048204663a6b48dd38b144019236ae7071006129c40190d9c4808a9937246720232531c919c807c95162467201337315138e511008a79da874142011893cdd34ac80309919b402545e74922753e4c4900274d2c200c25460e20048934ea2012e6495138c4a6100643a71339020118a94250200486bcea201307315338d938a8803090f64e29200c253e4f49e2c5080412a040190f6cdd24b0803095154a2c200467244a71006441b364a2a200c243c048184893dab011c6122506ae406a0467416500a6e3220d2ae51011c91ada66c17371840226006c8c2521e5509c401a0d9a5426100683a6934080121af92a007c9446246704c46835657a1c66100242a3302a061224f2b4028b08a93ce9044046246b71802710068356933880121b092848200ce5ce2c79d528b1240084a3008c4c66e144803312f92a426100683969121c60114c8cc02610068396971880121b092a51011891adc664c047246b818049b15179c6940a060118e9ae4a7c502019a500a6c33a0b2a4406a0d074d65009c64424d2ad6e8c98610089]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6760 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 3, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6761 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 3, 0, 3, 3, 2, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x2c49b257747002649804c9d2a17365340f0a155e8d8d561b1ad205a76402649004c9c258f264ea41c968ce13639a25a33a1e2814383f88707f20e0fe648a1b48f3d61153de22a7aa42b5748569b1024ca1d367e3d6d4c7ec470f5b6f1eb6843d3eac747c38e0f981b1ad02f75585eea60d55a418aa0a2f752864eb08c550417bac02f752c5ac648708940099422d182c4c8e68991c7154fec2a9fe84a7b1894f6212964a28a8584c88509910512964823731c3448c08086a0f20001c224c346a1004c950c8bda1917a82a3f905c6900b8c16151fcc251110457650108fe0212041d2e582855a0333b60a15601b4e2828f020424dc0da71c0ce2f828f000424da0671840b4ed004c94011bb401325c02651804c9f),
      (96, 0x154e762a9cf0a85cd2151ce244f525e3bb4913d50d61971ac35635873cee22ea062f840c60c828a71031899c1871215ac8705f848569d1dc4a93b897a3589c46b143178ed83fda743583b06b0781f2e1b3d547277103ca85bf098c741318de3275582a44a1e4c4f2e4626327bc064f7c0c9ef1193df2771038a85c29c1827215ac6705e7c7ec4781690f08aec8705e9ceb7179cee2d382f585c8c980cceb93aa0837d39a3f5fec7ec46969e0736386e66362cd69c48fd6cb34b960664c487eb6613a9151faffe4d8c847ebfe969e052d3c0058956ccac329958642c49b4577b0c1b4ef950b7a31b878067154a85c1978f3330dac20da7101b4e3178f402e4a7a0671440ce2a169e042d3bfe589568b4e40969c7d),
      (1, 0xaa73a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6762 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 3, 3, 2, 1, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6763 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 3, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x10e02321c04b4380c48706190e108a1c195)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6764 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 3, 0, 3, 0, 3, 3, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6765 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 3, 0, 3, 3, 2, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6766 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 4, 3, 0, 3, 0, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x1922723244a4648a0a649104c9a5cbf4f797e9f28c91fc1923f03247f4648fcae72ce5e65a2a4c87551917aa322a5d640ab9cb4973968aa3329536884a4c8714990f2dc3335a82d0577bbcae8fc8190790320e8b2b8107aa1f2c59f857a6ca3a409c0c83c2b322855e3f0a8cc9d4da2729324552648ea2263940681a6490d481dce903bc120776a40ef1481ddc903bbd3c0c4a704464e0a4e9c136938204878b984d9ffa9b3fa1367f4a6cfff4da0029b3f99367f3a6490e4c9a58904e01209bf8051c800a38a014728028e70051c900a38c01472c028e7a5ceef00a3a0944435260af00510700a2080144240288600510d482a923841700288323b1f046e44e8dc8a116037a2072f440e602d1a451039722072d),
      (93, 0x368bb665cecc992429cd0e7b9a1ab70cf54e6865dc33d4a5ceed4a239ce97065c33d5a511ca734388e68675c33d63b2388754b82e9776db450e0c91384c921ebf4f60648fd0c91fb732b48e44509c82c2b881a76c4388429eb1c3436b7e4c0192284dc3d85b87b1370f636e1ec8da3afd9ec123620ef19224e3244fd32698264d294c9a62d67991ab5adb49a536934a4d12150648558991c667b0dcccae29973a1306a7564570499243132695b124b32154dc42a9d0853d590a7a960d7b67aafc92e7772511cf4a2218c6aa41835ee91ebf423d7e494472d2888491e86d62498047af2c8f5e90c64c02150da7fb5758925530ac1d18d4f2c2b10d835ec098c6d1322083244a0648a00c9143)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6767 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 4, 3, 0, 3, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6768 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 3, 0, 3, 0, 3, 3, 2, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x19241c771020a87f60fd8b608af77058dc9e958cc253c6031cb70609b60c1344182672bbd940dae08a87f3819081032110543fae0b1963d2b5a8134a4af4d800c8400190870e10d81c21b4384370d88ea1b12123624286c4858d890c1b121a3624386c6950d8d2b1b1a583634406c6940d8d297f8bf6ff17f2022fa0bd14e17a2702f44e45e8a18bd14217a27e2f4500648ad8bd15917a2b42f45040c83f07086f1b121e3624406c6973fc5f87e0bf8f91cb82e348bf05f87d0be8f91cb422bde3d9e45031cb8f678ec5e855bd2b5b03211e0642380c8480d8d2f1b1a623634c05e9068c915979a120f3421de68470bd20e79a110324569e683f3c721d78e43ca4c87de3923a932484e08109b3fb1367f5bbb1f8),
      (30, 0x2a4368aa765154ecd13340ca88008aa741154e84543ffc913d60d619d1ac38877111a22d9fc3e4ca8686c43589dcff69b0d60eb1ac1dec2b11e175c51dc4092a1fd22631b0648a705486f5fa7aa324814649068c9206)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6769 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 3, 0, 3, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6770 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 3, 0, 3, 3, 2, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6771 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 3, 0, 3, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6772 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 3, 0, 3, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (88, 0x6d1771332e6a3f39e47e73b8fce74e97076667ffc7e7428fce83116fe8e0c05368a1f723a98e4450e603484c06916d20771f9fea3f3fb3a505d6d1d82cf609a5ea27b49ab2132396cf61c230dfc214c733fd5232daa30855484b6bf296d5232dafd10a8e5a151093fd7e842afca5b5480c6bdd88b7f1116fe4e0c381c189e1318e62644259ec4f461bf98b89ba70609a54a27ca5ab293e68324ce15444c7c8c98f90341b1f99da3ad06a7818a8d00e89c15053826e878b9a0f1ffecf602a30dfd14cbb829943e387074a139d14273b284e82509cf0a13a124c18a2bba9857450e2e2a094d03b299d82384174a13fb1427fa8a66828b01d110348220691)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6773 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 3, 0, 3, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6774 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 3, 0, 3, 0, 3, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (53, 0x4d1c159a383a854728913d5cd1c1988b7ef116ff4e0c37c3e5233b89073682b04c6391c182587ca3f3682a222dfacf99f09ec13c4d8c743c5cc94cbb72852e134708e68e14cd1c2e29a0753b9a8e68e1593a90226c71eff18b671259ce24c022a7cb3892a87adaa0e1b511c1f3334416268828cd105a9a20ba253d926882d878ffe9a20c93441a8346a08645eb9b416802121268e1a808ddc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6775 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 3, 0, 3, 3, 2, 1, 0] 5 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x288182d08293a0a8534150aa3080ed0543b8c20454150f230811c932534e09b74150ea30812453243)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6776 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 3, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6777 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 3, 0, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (75, 0x17681eea6bb1d4d759bb40f97896ea2ece4dda07fa533b117673ae8a675d14beba297b725072e051d5c93f6b81418663636e0505dbdd85b7badf6c2256d4c5e55e4d4a9aebd4e9776a6bb55a98bdabc9a15f6dfa9d2ef5a6e2eb3b0b865615ccac2b53a5e1a533b55c682ecb37e45dab3ae342b4a71722ed61568924ad1265594caeaf267d7db7da447ab63a6f2c246755e4ceafb6ed488f9694e2dd71a0aaa992355326ab44aed64dc3abc9a7552c62911e9d54b19a74bb7535da69d2ee542e18a74bc14a6766911e75369b7a447c14a716a911e651cb0a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6778 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 3, 0, 3, 3, 2, 1, 0] 7 126 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (55, 0x1840f9f081f6e103eec2105f8420d70841b5c9b2eb9361e664c52feeb8dfd169bf8b3f7f75cafe8b55fc5a032b0bd7f45aefe2d0e0025bc004b97f7622fe8c75fc5c9c132877f4642fe2e5e00264bfbb0f7f4636fe2e45f41e9be83d57d07aefa14d5f429cbe85377a1176f42235c01b7ba0b2f7415d2e82b9c5ce468b9c8f173926885b3d10b69a216d15a39eab4742d08ad0a1159d232572f4699508ad1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6779 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 3, 3, 2, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6780 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 3, 2, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6781 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 3, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6782 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 3, 0, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6783 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 3, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6784 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 3, 0, 3, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6785 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 3, 3, 2, 1, 0] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6786 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6787 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 3, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6788 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 4, 0, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x624063c484558908a712116618074c301978603430c0446180d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6789 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x628113c502298a04e31409de2811e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6790 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 4, 0, 3, 3, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (53, 0x64ccf8d38c838c27f7184fe6309e3c613c58c27a3184f3e309e6c60dd58c1ba718377e306eec60ddba71b3318369e306d2c98e539424f75c497eb08dfd5a62fa95b8f52b726a56e2d39359a55a674ab4c695697d190ed8f22673a454e86958cf41b39d22ab34d0fe61e33cbb403942a871833063065fc60ccb8c199318331e3064fc60c9d8c193726390e30b70c60e1d903b971e45a630678)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6791 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 3, 3, 2, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6792 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 4, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6793 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 0, 3, 3, 2, 1, 0] 5 29 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x6c82eed905dfb20c2b641846c8302d803cbb00af7601576c0245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6794 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6795 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 4, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6796 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 4, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6797 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 3, 3, 2, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6798 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 4, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (19, 0x1cf132f98e30f31090e45289cba71f914a2f1ab5be2bcc9c20acd382852704cbe01360cf60537e477ef19f6ddd1dfb969136e0b7ed31fd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6799 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 4, 0, 3, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x32854feb08efef3029a726c334d2213a8efcbb3eddc05bd0a64fe50d3029953fdb3a53b064f94cd30ebd28bd47993a54e3f46b5b)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0169
