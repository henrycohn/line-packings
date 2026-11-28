module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0874

private def images : List Nat := [
  0x79e2dac9440090878ab03024c22dcc32880156488c1a692040ab88a63a6022a833c50e4b0f1a48025159332880156087b220ab8c2549051024e341746953255004644e34ba6c055c612a082c94261006851c99404a200cea312e602b030952416501288033aac48a0e200cc5a67404a82332292adc37c931a308032c04a1848945ed5808e408d09d56d0488c30910ab962820c0229afa4e2c055c612a48281809b8c254105942a0229e71a5928500453ce34b24aa808c89c6972a540119138d2e2014e309159b6348cc697b0c022ab198d2f61804502331a5ec3008a9c2a0229e71a5801026e4119051c04a08ce9a56d851e09b0c25410500200229e71a5802504684d2b6bc80a29928a4677c24072046655652015030912abdb38d4697b0c0228001308033a2b4a050011523be8c20206121cd5ce8252080339b3a468f60d31980cb2a8523008c7a6348a5877d240128a252080341edacc04908cca257170092119d44ae2d50a40232874c5ce35402440ad929c680048915b452050019d42ae6c3418810093a29e880a8e3024c22d52130803428e4ba62a30c08288971a040090b6ca9070aac3024a2266c8808aa0cef4322e1a6750196533813a308a8a46a130c023a299d4d0055cc22a691a202ab8c09308b740d2408156114683102012b353c807094ca24f38baa6820409b08a75453618105112a9098401a15724048184873573a51809b8c254105009c40198b4c64e14c06650a98a85404dc82320a38051019922a5ea1220033a855cd82720c0229b59444881804535f2a008a309107b6b333aa0122056c94674002448ada284e980cca1531519cc408048d152121c40198b8d24275080331698c848538c02562c9c5ec1a6750196533988100938aa802310233a2b9d60e3490205584501ec1a63301965038d04081361148140c0229af950805184883db59a0523008a6be91202461220f6d564028c244a2fab4045204663e34980483008a6be5101188119d19d56013104551d389ded91e34508044c9b03be8a10089138158208c928f06c8efa2840226ad81df250804489c861804ac951036077c9420112070a6c3020a224805204663e349890e510069c5942014c309159ba20121860127053e4e81db4508044c1d23b68a10089a3a076c94201135740ed928402240e81db2508044808293148855e72014e30912ac1aeac0ed92840224001288033a2c4900c71848ac950,
  0x8a72046ac9910115282054619c243e4a202b0331f49008a89c696008aabd02930d00115582052619c24424a202ae332159808a79c69646931a5ec3008a34a00122856bd509540453ce34b072825f461006599941008a4be5015220332454bd50011c811a935b542430803566e88e4f4c68c200cb78094618528216aa4804644e34b8128008a79c6960048610069c56f341c0122456d1501214401a7463df460d31980cb2b0ce51002ac11260094718528216a0120811a93735f251db5800482b6503be8a100898008e408d2a316a0120811a5473602428803566c7808a61848acdd10090a200d38b1ee940eda284022440351c824a0a6d60e3b64a100890008e408d093163651319388032c6c92634710065bc04ac102930cb78912510158198a8d00464ce34ba4fa808a89c69651f20119138d2b6468023a671a562ac406648a97aa60251c81418658a8e019922a62a03088119d19d56243986012b054a00255c8149865a804ac102938cd809125101571992828edab802416357808a90ced4526c1a5f1019650115261855821ccab8698cc06595f560d31980cb28046ac1449390d955e022a033b5000126e40a0c32c024414404dc660092309107b57500a4a221f569e207a8ed9400241451055c82324a3cde0ab0c254105abc136184a820b1782ac309524140f04d8612a082d6007204664d65a400e408cc9aca0801c811993595e392634610065d4704be4c200cb80e497d184019601c12f9308032cce60804526349094861006acdd18a5877d640128a02198a122af8cdf151db4900482c9ea3b6b000905a3d476ca00120a243880331738d0047204684d6da808c408ce8cd7584c4a200cea313035402448ad7aa279b5f451002440d2009142b5ea]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34960 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 0, 0, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34961 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 2, 0, 0, 0, 4, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34962 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 2, 0, 0, 0, 4, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34963 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 2, 0, 0, 0, 4, 5, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34964 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 0, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34965 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 0, 4, 5, 5, 2, 1] 4 9 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x33b00019d6000ced)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34966 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 2, 2, 0, 0, 0, 4, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34967 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 0, 0, 4, 5, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34968 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 2, 0, 0, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34969 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 0, 4, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34970 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 2, 0, 0, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34971 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 4, 5, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34972 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (52, 0x1e87b68f43b9c741eda3911001b08720d075a0483fdc221fe019859e0c40298483fae221fbb110fdd0bc6cc4483fac241fd81788cc0887ef4483faa221fbc160a2e8842cac5441b0281fc6120fed0887ef84c1304241fd9120fed8887efc421e201e01930e80c685829ec361724180cea0b053c0107d10083e8a150035090fa40407d301c3e800c1f430500c502806241403160a01880489790183d4c083e7802911a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34973 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (43, 0x1089aecbc35125d0b8728141a9382e0442165a5b0b812d857096069fc844d744226402b941a95ca0d0aa51ec520b2d2905961482ca8844c7c5028342705708842cb07c04744826bb2605c39209ae8904d7242263c258d4492098f8904c8048263f24131e92098f08c51ec451a7f1085951089ae4844c7a42263f20011d10008e48004703e0239)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34974 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34975 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] 7 95 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4a941924ca3d496b20e9059083b12d8140a0c948b22270256e3812b828895c9444ae2a225705112b7a8895b9444ada4825b02412d792096b942b230a159113eb8a712d64213f02847625af23147aa71c538e04ada4e0f6d2707739143db53614f0990c7747178aa2480852eb31c702578448fb4a2869052a505489201e49946d1ed54f912403e90593d3b13219d896cd123ece8e2f144490102360528e04aee891f68450d201c095e5123ed4872c3d41163ca1483f90458ec822c7541163b9bc80910458e68048bd37901320122f0ec4c827625b1378fb59fd5248de404a7d718a3daa9f9bc809cf302967626423b12d91bc7db0e8601c6f2028393e581c095d8de3eda6c1a431304819a82cf0d03fc06600a61087889903c10c81e02640f033207801882320c0006a600007),
      (6, 0xa05066a459183812b79c095c4e04ae4952833)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34976 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] 5 13 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x2a433a93614f6a60b92)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34977 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x63063bab45ab55a2d5c150007628b4c30c5a558201fcbf0a1b5e0001aec3d4d6425e4b81f3c5bc88d2d44bcd6425e8b116b904897a2b84bcd5a2d72aa9123)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34978 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (89, 0xea21447511a83a068ddcc147e68213a34109f1a08d0cd0469268213d3411a3ba068d9cc147ce4223f72120b1a084ecd0468868213c3411a2b882925c02b74520f0229077fb7c2979a442acd2215c6910af3488561a446c6d223616910acb488d89b812fadc097e6910aa3488569a442aed2215d6d0f188a89058d0468c6c1a4e6910aab48856c4842ac22213a1210aa890855db23c6222213c1210aa08884ec4842a624215c1210ad89085744842b4d60a5e15111fb5456e850428824215911109e89825f44842b024215e11109f0843c083c03862223431111a30888d14444688d221531411a80908d8844468e26097e1211b08908d8c444692210eff6800e187808119e147ecf0a3e668524b2c68dd96346cc91a4e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34979 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x87901244c83fa223ed5111f69888fb443c7db6223ecf0f1f6c878fb5b2c6905963480ed1a438608803c07fba163ad10910e45c0fa22e07d15622d5ab116ae83050dc14bc19e042e7012ffb81aa993c085e206aa670133377c24613c08db11c5e0cf0217b7faa383ccb1e1e046def32c7a7811b53ccb1ede046d2822c7b41163d208b1e1e042e2822c744024613c085d9009182822c72402461bc08dacfea8e0f021747ec5751ed54cde042f2f58aef7da0cdbe12305e046da7433377810bd3d9066de658e4f0236e360d231d0bfede042f8f58aea79963a3c08dc04842f6f021721210be09085e04842ee2421791210bd09085d84842ea2421731210b909085d04842e22421701211b48908da84846def021701211b80908db1e042ea24236d1211b70908daddc3b96ed1a46),
      (40, 0x82978ac14bc5202601d03553e81aa9fbe122f4a05054ff549279963bbccb1e634587aa225795112bc28895dd444aec4825b32412d912096c630b31d17814a8abe5812d64f53f0296f848bc2413219209908904c824628da4e38c53ccb1cde658eaf32c76889010c4480821e405111201f879013c3c809a22403d0f2025)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34980 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] 6 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (69, 0x2608fd13047f3a87f18d03f76681fbf340fdf3908360d03f78681fbd2907883487f5da43fb6d21fd9690fed3702609a43faad21fd89c0d989a07ee8a41656d001939c08cc3487f5a6e28bb35018d1087820843c00421e06210f0181aa72bc085fe06a9ccf848bf40245fbc085f500917c8048c03daa733c08601eb15e2f848be1210bf89085f848430024217d990466cc8232e64119d3208cc980fa42e07d0e5c3e812c1f4c9500c54a806225403172a0189948b4c49c5a564a01fd22090391047ec8823fa4011911e08cd8f0466478233a3c11971c0003)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34981 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34982 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34983 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (57, 0x14e0cd4a70646d3833269c19a7422581a112c054466129c19174e0cc7a7064653833229c19a5530904a98499d3831feb611915b08e6ae047256c235eb0182f4e0c8ea98478d383242a611c14e0c80a7066553833569a3e4f571b2faa85435347ca68c158b4d1f45a68fa2544df5ea6123d51198ba70647d347d1e8c15713a0058a50fc7d287e3a7c3eb93e1f5a9f0fadcf87d6690425b460ab7a1109b510940284426b410a1e9f0fc14f4002a7a000d3a0057)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34984 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (49, 0x1690bfdb485fd5984acecc25696612b2b30958da43042d21825690c13b48608da43096d2184f690c28b486135a430c6d2183f6612adb50607db0303ad418196a0c0bb486185a43076cc256d6612b8b48601da430b6d218356612b5b28d52d946a9eca3547630a92b1854ad8c2a52c61527630a91b185484e8005ec22d696116b3b08b57d845acac22d636116b0af8f7c57c7beabe3df33a0018)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34985 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34986 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34987 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34988 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34989 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34990 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (37, 0x18c0ad4c4961ce3caf430a34f18c0ad3c605bc62895a7144ad78a2568c512b3e2895ab0a350d892c1fc31c8861469e6f415cd7f0aadbf85b860c7f9f063fcd801fcdbf8565df469def415cf4d1f23bc052fdd800dee03e7b4d1f3db80f9fdc07cfae83e97741f4ab7801a5c8293ae03e756f0036)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34991 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (54, 0x3181473892a35c311c7e6869271814718a257cc310cd62895ef144af5862388c4951a6188e3b4050638a257fc512bf62895f71254664c0f7aac0759678296f0c46f9961f54ce8b4ee6868ff18146f98097ac310c76187feb0c46ed961f55c311bde587d4f06401f83200e2d87c460c813f2c3ea54d1f32bc052e5d800ca9a3ea34d1f4ea68fa85347d3ef014b7831f8bc18fc2e0c7e2aec005d7208d1ca8d28554237b2600679000fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34992 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34993 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (42, 0x34e66559a1a6ec605696302ddf1817098a2575c512b9e2895d33434c18638f6cd0d365e82cfef415c983202ec19016e68695ef415c7831f75c18fba60c7dcefa34a7a50a40ca8d256546916fe15657f0aafbf8558dfc2ac2fe16e59808fbd10465688231b0042977f0acfbe8d385e82b96fe14b380235ac011addfc2b3afa34ab951a3c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34994 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 4 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0xd48b50ea45a83522d3fa9169ed48b4bea45a5ade0059ab0a1ad28513dc82933522d716f0030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34995 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34996 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (39, 0x602e283015b0180b7bdc85386e429483014e8180a81dc85366e42937721459b90a17dc85186e429cf7214a6180a75dc853bedc26676825c7b412fad784db6bc264b6825c5b412f9d8896f6b02657581373b30a9ed889736c44b7f581331ac0ee5d607b4eb03e0f5e1eb7af0eddd607b46bc3cbf5e1eb9ac0edb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34997 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 4, 5, 5, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34998 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 4, 5, 5, 2, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34999 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0874
