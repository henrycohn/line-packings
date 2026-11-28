module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0445

private def images : List Nat := [
  0xa32322280f408cc74e845022811a507d10a130803080444a906adc69d18b740c54081573170918a8102748ad8e315020424bab98649002ac173730c920053aae2e6192400a12698404388aa34d00205222a8f118109368b2bd00611349b86b8180c2267570d70300c25c2ae2a66c0184bacdc54c582301d05d5256c80612e71a152f640022198e5267563aab848c5408060088e6412bacaa66810281152781c49c2a65b50261009a46433bd4c201338d0677aa0668102911547808e62a828c9061008683a4b6d102855c03126c521e668102911548808c50906a4a0e7808261a885ce2c0104e3510b9c4c0111cc82935940062094863e92819c040a44551b5338081408a935156ce0e32c801484850086a31d0449b5838cb20055434460414474c0614a1572d2c200c28526e5a5848090071aa464d70abe4850984019cc9d08a045023424fa2142610066566b740c5408022018a8a2677d04402a8f444ed9526c5ba062a040acd8b740c54080eab170918a81001362dd031502001cc5c2462a040a4e2b638c540802018885418face359ad8e31502008806215289df51100a43e513b6a09c56c718a81000612dd3a153162dd5018502224d8396030a44451b572c06140889340e580c28111268804619d04aeb288082522466d5ef1200a248cca458021a8e989105b8d00309512a69921a23020a23aac010ce8544892dd0a98022490a64a0d3080871154656322280f408cca4644501e8119cca80c2811125c28f92142610067526c22811408d474cc011208532ac980c2711105980263a70226ab3004ca45c44cd7464c061388882dcbab61231502008805522861df21101493d0a3b600611c2322ab84a905cdcc3248010a5040086a298e008c4629c88d262019109388aa36155cdcc324801020b9b986490021008e855065c9a082c460390464e12588c07208ca980263a352266b8090051246651e2201488c9877d4023118a921f58d66b8b98649002a4d71730c9200409ae2e6192400840321d0a91526d26b1180e41191acd62301c823233aac460390464413588c07208c8c16e018522228daadc030a04449b55b4460410474c0b700c28111268082819cc5a6747556030a04449b3a2c460390464615588c07208c9d60b1180e4119300160309c4441aeab0061408892e75600c271110581cc018502224bab98030a04449609b0061388882c00600c2711105cc8060906a2a0e,
  0x2e0e018522228d9080e34175495b05c846039046540b808c07208c9d66c0184e2220baae02301c82326bab8061408893404140ce655699d66e1180c41151aba023018822a749b8460310454413708c06208a8ceae1180c41151756023018822a60740460310454dd4808c06208a980828224fab4ea010504495569de0030824195283aab980c27111068082ac2665a5cc9d6203098443962434103488eaac067104a4329281a0d0205222a8f71009a4d833c5424494021a8c74112688c08288eaba93300448214c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17800 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 5, 3, 1, 0, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17801 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17802 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 3, 0, 5, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17803 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 0, 5, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17804 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 0, 5, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17805 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17806 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 5, 3, 1, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x134b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17807 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 3, 3, 0, 5, 3, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17808 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 3, 0, 5, 3, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17809 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 3, 0, 5, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17810 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 3, 0, 5, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17811 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 3, 0, 5, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17812 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 3, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17813 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 0, 5, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17814 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 5, 3, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17815 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 3, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17816 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 3, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17817 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 3, 0, 5, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17818 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 3, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17819 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 3, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17820 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 3, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17821 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 3, 0, 5, 3, 1, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17822 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 5, 3, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17823 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (61, 0x131bad098dd789c6108263760271843138c2784c6eac263758131bae138c2087872443c393c1e1c9d0f0e4704c6f0c522ffa131bc2128c3b86804d04602441a013711809004c6f4826378827183d128c3b06804c84602421a0130100f43078712c3c38f4201e850e8f898807a5c403d18201e8b0f0e3b07871203c38ee1d1f120d00b786052682c2eda15185f098dea84c6f5c2237b40e91260748928304e1c0c277c0a0de70506f40184ef41001a80400720400698184f0c08010802911e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17824 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17825 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17826 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x3425f51686c6cb4363a662a08331503998a7f0c8540636276c1b13cd98876ccc2925461494630a4a2985251cbc86725d3f652d0d8c164896c8448824224422112219089100763b9c59225d21121e90890f084487e42243e2b90b410890e484487442243b2a0d548d89daca691043627a129a440940ed54a037c64e0bed18118d134612860463a30231e18118f8c08c70763b6630231b1711880b88c445c461e4a23e12111f89088fac8447e04223f2248b2b9088fb08447e64223ed1d8eda8ec77088447de4223ea238a748c08c805c462a2c01fe1600ff9105cc08447ca4223ee2111f48b007f48004303f09cc1e80b10c08da86046d23921701811b78c08dc06046dc3b1dcb1c90ba8c08db06046d630236d1b13b50d0ed88661c1a3023731711b20b0081c5804102a1699),
      (14, 0xe4a8cc7163a51b13b68d89e70c43b6a6c56c9362a951b15728deec6c3627a2362b601ad3cd4d09acc684d65)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17827 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x3a16f99dd6c6ce85bea61492b211253108929ce85bec53489b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17828 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (38, 0x1003bf4111e1f400efe2007820223c40801e05400ef82007855003be6801de8410d7220079a8f83a0e7c1d063f0f631f07334fc3d8a3b1ebc088f390447948763d72111e6f088f281e805d8f402ea7c1cfd1d8f5d84479c4223ca27a01783c89d29684530b422a85a11522d08a79684524a8207a5a1284)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17829 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x1601060b0083858041ab65ec95394b22d96ab16cca86bb4589594123aca09195d04bc6f78d437bca6aed374970c05ab6660057413c1bdc8a568b346b2824056b7d9ac59d695d053aad70c537b8d09a13588d097d0684be955272e2a93975509464642a0c32150829ca58d4292c6a1496432150128524b14292daa1496e50a4c6a8526394a9282a2434451219fa8526b4ba7ec69f20ad4f905827c82bd3e41569f20ac4f905727c82a93e414e9f20a64f9052a7c82a53e41509f20a44f9051a7c82513e41269f20924f904727c823d3e41229f20904f9046a707a45383d389a13c84c903826481bd2e410299206b4b904025484592a42329521184980db24c06d52603689301b34880dfa4406f922037a8f1f75478fba23c7dcd1834a68b1f81440c7ba184f310c28d085018e),
      (96, 0x6439039ad3cd8d09ade642a0b321507190a854c85428a1496c321500990a8194292eca1499452a4a1a9525118e4df6c415975e11952f87cd184f4f8c27a7b594125aca0934def1a46f78d1613d3f2ca090d5adf7ebc23255f0f9b285259d4292d0a1497150a4b9285264142932242247e5390fa10891f08448fa422487211242908921884490242248221124190891ec84490842248021123fb00763c8448f242247a21123c10891dc8448ecbc23305f0f9990892f08449704224c021125d10892f88449724224bb21125f90892f53243d89921eb4b90fea64879d2e43f89522c44a9163a548b192603c69301e24980f0a4c07812203e09101ef4880f710008a48004504002271811d00c08e7c6047428c19811711c70b88e3c5c4710bc232c2111df1088f0084477e2c020f),
      (96, 0x4f910d27c887d3e44409f22184f910aa7c88713e442e9f22164f9109a7c88793e443a9f22146b916a35c8b55ae45a2d722d34f910935c8b41ae45a4e01bc4700de937860f53e47684223b32111d8a7c8ec93e47664223b04f91daa7c8ec53e4760dd18c4410c0020860b1b42d2cd92d9e6c96cea7c888d3e44169f220a4f9104a7c88153e440c9f220c4f910427c881d3e4408d722cf6b916735c8b353e47589f23ab4f91d527c8ea594d244a721fd65346eb29a761aaac5cb282485741329bde364def2b2d557686534f6aba09e8dee466d268c268b7dcab5bee0d09ad8642a0d32150929c87f14292d4a1496b32150228525d14292eaa1499250a4c9a95250944868aa2434050a4d8974fd9194d242ca69d7673f08b39f7955d04aa6f795637baf5b31f89594d3d6c871ef),
      (46, 0x17868d4e870295941252ca0924def19eb8602c7436c72ba09f4dee442e871de5941212b5beed62ceb2ae82a256b8681bdc654d09abc684be63425f3b9de998dee3285d4b8472ae1538d72f8ba9706642a13321507a8525954292cc642a0550a496a8525bd4292e0a1498f50a491a890d19448682a149af5121a1a890cf942935c5d3f624f910da7c88893e44429f2219)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17830 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17831 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 6 42 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (85, 0x10d4b798438b742995ea10e3eb06765981b8ff415960606e2f2ea4beb672ea0b317cea02970ace5d4a662f9e4052e19fc5422fb49697da4b9bf10d1df88684fb49b07e19433f0ca15f6938ef833cc7b90f83dc87bdee43dcf721ed7a91663d48b2dea4594f522c97a91643d48b149448dc4a247025123612891bc9448d64a246a781273bc09399e049ca2e239a1711c68b88e405c4712f720747b9039bdc81c9ee40e2f5211e7a908ebd48471ea4236f5211a7a908bbcc7dc9d8467eec233e76119ebb08cf1dc480eee2406771202bb89229dc4912ee248878127404c6dadd8474eec23a67611d2bb08e91d84648ec23237611913b08c85dc47d0ee23e77711f33b08dd5d846e8ea4bec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17832 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 3 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x7712023b8900e2801e6271b14890dc5c404d001d22550e0bc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17833 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17834 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17835 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17836 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x100f63cd47a966a3d692f1e6c9a8f51cd47ac8403da5351ea49a8f59cbc79ae6a3d453301390d00bc830580c0c286d301143060b0203058066022880c1612030a67cc049f01001bb2c195b978f15cb0651e583c212c1940060b01030584e54275a131bbf098dde84c6ef82637521e1c930f0e4f878724026379429180c098de489461f8340270230126098de589461f43402621a012c0d009786804ac403d10201e940f0e2687871f0403d0e201e930e8f8c0807a38403d321d1f170d00b98807a681827100613c00506f50184efc1001aa0613c501488fc7c587a3e2c391f161d938a1c4a4455e4e2873291158938a1bc7c587e4a208f1f161b8f8b0d494411a3e29a72112868f8a68c7403824601611f16208f8a694844a163e29a11d00df8d8a9bc6430fc1001e1170a01),
      (24, 0x100f6dcbc76266a3daa201ede060b0b87875fa5832ab2f194a978f0bcb0656a5e32912f1e16960ca34bc6526583c1f2c193f9c0f50cdc6e6e583cd0201ece0f0e848807b3c403d9a1e1d0a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17837 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17838 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17839 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0445
