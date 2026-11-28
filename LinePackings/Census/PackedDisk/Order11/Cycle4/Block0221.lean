module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0221

private def images : List Nat := [
  0x79e2dac940120a878ab0301845cdcc3288014911a41a6920407115463a6022a878a04f434d0acc6b20193328801410fa3220ab8c2920ab1024e3416d2a6b2550046446971a6c055c6141055c94261006a39319404a200d4625ee602b030a482ae50128803558978a0e200cc4ce8a04a82332255b9037c931a300659404a184893dab8008e408d0aadb20488c3091572e22820c0229f49b22c055c614905581809b8c2820ab942a0229e34b0d28500453c6961a4aa808c88d2e32a54011911a5c62014e309136c6948cc697b00451eb198d2f6008a382331a5ec011479c2a0229e34b0c01026e4120a3b404a08ce9adb0451e09b0c2820ab00200229e34b0c02504684d6d7a080a299288cef4424072046aacad20150309157b6738d4697b00451c0013080345697a050011527d18620206121cb9d1825208033a748b2ae6891091d44028523008c4c68e821a6756635900252080341b59b804908cca2e2e40092119d45c5a850a40232898b8ce35402441b2511c6800489368a22050019d45cd84341881009453e4880a8e301845cd5213080351c98ba62a30c05113171a040090d9515070aac301444ce6c8808aa1de81360f122543a88033813a309148d6a130c023933ac0d0055cc24d235a202ab8c061173740d24080c22a86831020126a7d0807094ca1e7143aa68204061152754536180a2262a9098401aae4c4048184872e74651809b8c2820ab009c4019898c94e14c06651315105404dc82414768051019924bd441220033a8b9b082720c022ab28b0488180453e546008a309106d66e33aa01220d9288674002449b45104e980cca262a219cc40804a2a50121c401991a4942750803313192848538c024593a41cd122543a8803398810091552402310233973ac20e349020308aa01cd122123a880038d04080c22a48140c0229f2a308051848836b3720523008a7d22c202461220daadc4028c2449f56c0045204664693700483008a7ca2c01188119d3aae0013104552713bded91e34500891c9b03be8a01123138158209251db06c8efa280448ead81df250089189c86180492a34036077c9402246070a6c301444c48052046646937090e510068b2922014c3091374680121860120a7ca4e81db4500891c1d23b68a01123a3a076c94022475740ed9280448c0e81db2500891808293148abcf12014e309158366eac0ed9280448c0012880345897900c7184892a14,
  0x8a7204693234011528204c33aa243e4a20206651f49008a88d2c3008aabd0261a13011558204c33a624424a201c6652159808a78d2c346931a5ec0114734a001228d7a8909540453c6961872825f4600cb299941008a7ca0815220332497a890011c811a6b6d5424308034dd1a0e4f4c68c01965780946185042e6aa480464469718128008a78d2c30048610068adf2341c01224da28901214401a8c7c9d56891091d44030ce5100282254600947185042e6a0120811a6e6d5d35999488d24036503be8a011238008e408d462e6a0120811a8e6ce024288034d8fa008a618489ba340090a200d163e4e940eda280448c40351c82414d9d60e3b64a011230008e408d262e2365131938065946c92634700cb2bc04ac1026197378912510103328a8d00464c6971a4fa808a88d2c351f2011911a5666468023a634acc2ac4066492f51260251c8130cb88a8e019924c54403088119d3aae02439860120a95200255c8130cb9a804ac102719b3809125100e332938accca3c69202357808a91da81564d121d03a880011526185043a8da3c48848ea201d46891091d4400046ac144721b3955e022a076a0400126e409865c40244144038cc90092309106aeae00a4a221ed3c68072ccc9c46920051055c8249476cde0ab0c2820ababc136185041571782ac30a482ac0f04d86141055d600720469acada400e408d3595a0801c811a6b2b5e392634600cb2d4704be4c0196580e497d18032ca01c12f93006594ce608045469240948610069ba34821a675263590002198a121f19d1d05999598d2404dcb332911a480ab96664e23490024388033271a28047204682db59008c408ce9aeb084c4a200d4625f035402449af512279b5f4500482c0d2009146bd44]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8840 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8841 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8842 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8843 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8844 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 0, 3, 3, 1, 1, 0] 4 9 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x33b00019d6000ced)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8845 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8846 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8847 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8848 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8849 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8850 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 3, 3, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8851 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (52, 0x1e87b68f43b9c741eda3911001b08720d075a0483fdc221fe019859e0c40298483fae221fbb110fdd0bc6cc4483fac241fd81788cc0887ef4483faa221fbc160a2e8842cac5441b0281fc6120fed0887ef84c1304241fd9120fed8887efc421e201e01930e80c685829ec361724180cea0b053c0107d10083e8a150035090fa40407d301c3e800c1f430500c502806241403160a01880489790183d4c083e7802911a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8852 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (43, 0x1089aecbc35125d0b8728141a9382e0442165a5b0b812d857096069fc844d744226402b941a95ca0d0aa51ec520b2d2905961482ca8844c7c5028342705708842cb07c04744926bb2605c39249ae8924d7242263c258d4492498f8924c8049263f24931e92498f08c51ec451a7f1085951089ae4844c7a42263f20811d10408e48204703e0239)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8853 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8854 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] 7 95 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4a941924ca3d496b20e9059083b12d8140a0c948b22270256e3812b828c95c9464ae2a325705192b7a8c95b9464ada4925b02492d792496b942b230a159113eb8a712d64213d02847625af23147aa71c538e04ada4e0f6d2707739143db53614f0990c7747178aa2480852eb31c702578448fb4a2869052a505489201e49946d1ed54f912403e90593d3b13219d896cd123ece8e2f144490102360528e04aee891f68450d201c095e5123ed4872c3d41163ca1483f90458ec822c7541163b9bc80910458e68148bd37901320522f0ec4c827625b1378fb59fd5248de404a7d718a3daa9f9bc809cf302967626423b12d91bc7db0e8601c6f2028393e581c095d8de3eda6c1a431304819a82cf0d03fc06600a61087889903c10c81e02640f033207801882320c0006a600007),
      (6, 0xa05066a459183812b79c095c4e04ae4952833)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8855 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] 5 13 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x2a433a93614f6a60b92)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8856 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x63063bab45ab55a2d5c150007628b4c30c5a558201fcbf0a1b5e0001aec3d4d6425e4b81f3c5bc88d2d44bcd6425e8b116b904897a2b84bcd5a2d72aa9123)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8857 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (89, 0xea21447511a83a068ddcc147e68213a34109f1a08d0cd0469268213d3411a3ba068d9cc147ce4223f72120b1a084ecd0468868213c3411a2b882925c02b74520f0229077fb7c2979a442acd2215c6910af3488561a446c6d223616910acb488d89b812fadc097e6910aa3488569a442aed2215d6d0f188a89058d0468c6c1a4e6910aab48856c4842ac22213a1210aa890855db23c6222213c1210aa08884ec4842a624215c1210ad89085744842b4d60a5e15111fb5456e850428824215911109e89825f44842b024215e11109f0843c083c03862223431111a30888d14444688d221531411a80908d8844468e26097e1211b08908d8c444692210eff6800e187808119e147ecf0a3e668524b2c68dd96346cc91a4e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8858 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x87101244883fa203ed5101f69880fb44387db6203ecf0e1f6c870fb5b2c6905963480ed1a438608803c07fba163ad10910e45c0fa22e07d15622d5ab116ae83050dc14bc19e042e7012ffb81aa993c085e206aa670133377c24613c08db11c5e0cf0217b7faa383ccb1e1e046def32c7a7811b53ccb1ede046d2822c7b41163d208b1e1e042e2822c7440a4613c085d9029182822c7240a461bc08dacfea8e0f021747ec5751ed54cde042f2f48aef7da0cdbe12305e046da7433377810bd3d9066de658e4f0236e360d231d0bfede042f8f48aea79963a3c08dc04842f6f021721210be09085e04842ee2421791210bd09085d84842ea2421731210b909085d04842e22421701211b48908da84846def021701211b80908db1e042ea24236d1211b70908daddc3b96ed1a46),
      (40, 0x82978ac14bc5202601d03553e81aa9fbe122f4a05054ff549279963bbccb1e634587aa325795192bc28c95dd464aec4925b32492d912496c630b31d16814a8abe5812d64f53d0296f848bc2493219249908924c824628da4e38c53ccb1cde658eaf32c76881010c4080821c405110201f871013c38809a20403d0e2025)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8859 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] 6 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (69, 0x2608fd13047f3a87f18d03f76681fbf340fdf3908360d03f78681fbd2907883487f5da43fb6d21fd9690fed3702609a43faad21fd89c0d989a07ee8a41656d001939c08cc3487f5a6e28bb34018d1087820843c00421e06210f0181aa72bc085fe06a9ccf848bf40a45fbc085f502917c8148c03daa733c08601e915e2f848be1210bf89085f848430024217d990466cc8232e64119d3208cc980fa42e07d0e5c3e812c1f4c9500c54a806225403172a0189948b4c49c5a564a01fd22090391047ec8823fa4011911e08cd8f0466478233a3c11971c0003)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8860 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8861 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8862 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (57, 0x14e0cd4a70646d3833269c19a7432581a192c054466129c19174e0cc7a7064653833229c19a5530904a98499d3831feb611915b08e6ae047256c235eb0182f4e0c8ea98478d383242a611c14e0c80a706655383356983e4f571b2faa85435307ca68c158b4c1f45a60fa2544df5ea6123d51198ba70647d307d1e8c15713a0058a50fc7d287e3a7c3eb93e1f5a9f0fadcf87d6692425b460ab7a1909b514940286426b410a1e9f0fc14f4002a7a000d3a0057)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8863 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (49, 0x1690bfdb485fd5984acecc25696612b2b30958da43042d21825690c13b48608da43096d2184f690c28b486135a430c6d2183f6612adb50607db0303ad418196a0c0bb486185a43076cc256d6612b8b48601da430b6d218356612b5b28d52d946a9eca3547630a92b1854ad8c2a52c61527630a91b185484e8005ec22d696116b3b08b57d845acac22d636116b0af8f7c57c7beabe3df33a0018)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8864 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8865 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8866 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8867 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8868 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8869 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (37, 0x18c0ad4c4961ce3caf430a34f18c0ad3c605bc62c95a7164ad78b2568c592b3e2c95ab0a350d892c1fc31c8861469e6f415cd7f0aadbf85b86087f9f043fcd801fcdbf8565df469def415cf4c1f23bc052fdd800dee03e7b4c1f3da60f9fd307cfae83e97741f4ab7801a5c8293ae03e756f0036)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8870 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (54, 0x3181473892a35c311c7e6869271814718b257cc310cd62c95ef164af5862388c4951a6188e3b4050638b257fc592bf62c95f71254664c0f7aac0759678296f0c46f9961f54ce8b4ee6868ff18146f98097ac310c76187feb0c46ed961f55c311bde587d4f04401f82200e2d87c4608813f2c3ea54c1f32bc052e5d800ca983ea34c1f4ea60fa85307d3ef014b7821f8bc10fc2e087e2aec005d7208d1ca8d28554237b2600679000fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8871 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8872 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (42, 0x34e66559a1a6ec605696302ddf1817098b2575c592b9e2c95d33434c18638f6cd0d365e82cfef415c982202ec11016e68695ef415c7821f75c10fba6087dcefa34a7a50a40ca8d256546916fe15657f0aafbf8558dfc2ac2fe16e59808fbd10465688231b0042977f0acfbe8d385e82b96fe14b380235ac011addfc2b3afa34ab951a3c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8873 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 4 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0xd48b50ea45a83522d3fa9169ed48b4bea45a5ade0059ab0a1ad28513dc82933522d716f0030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8874 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8875 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (39, 0x602e283015b0180b7bdc85386e429483014e8180a81dc85366e42937721459b90a17dc85186e429cf7214a6180a75dc853bedc26676825c7b412fad784db6bc264b6825c5b412f9d8896f6b02657581373b30a9ed889736c44b7f581331ac0ee5d607b4eb03e0f5e1eb7af0eddd607b46bc3cbf5e1eb9ac0edb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8876 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 3, 3, 1, 1, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8877 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 3, 3, 1, 1, 0] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8878 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8879 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0221
