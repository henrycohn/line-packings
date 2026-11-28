module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0023

private def images : List Nat := [
  0x1010e3424d2ac806204a9c4ef010d1509126bc0224dc66452b01890409527b48c0464a121e7010d2509106bc805459279c6979daa8c902010805399289c6958db04cde6011f2680d058d245304e200d09a64d80d6e30089010516291279c80640ce9a46b1a5d19b0c0228d04100253e4c0090e341a55ce514808c3bd4274d20230f150804640ce48d7274982011278a8046204a89df281982011527a2136804879d44449e012a27612025180464d2e1ae099b8c0230127915138d2c049e2441a55980e9a88c48cf130093839891ad928880449dea03a64645233a8716266e200cb64a22011477a1877aa324080489daa7c902012034b24f5980488d6e4cda601048710065ce2c331c4009109298023e5051c69018536114f8a58023a5051c6912204019ab9b98e9880449e2a8a84c200ce9a44a8808c9a5c613906011509324a1308033a2979daa94102010487100664e2a01daa7c1020104e990066262a141c4019899a9e34b2515980479da98c942010504180453e4c48d6e8cda60118e9880451e2888d2c7cd66010034b1f15980400d6e4c5a6010076a5f050804849a033963490d0728402266d10092429913bc0a1388033629041a0339634904034e0872cad011503090f6ccc024a0e6246b341c81008a934488100672e6c33a040090d928046204674d70100d25220d2bc403491072cad342440090d7a8024308a93cf10284c200ce8a44024e0853ced008d2511914bd840266e341630114e309106cd634ba716100633982011338a98a1408033e6933982011538a1d03308012a6958d306cdc4019634bdb38100620191549c919e4f680d058d2401a0c23a4b1a6237b13351006030903090f9ac48518046466e9b6035b8c0225237ae326100658d2d9c5c40198a13880342690094e232513a40c238c24426b33982011528220d3aa4f49002141603393361004818486ae6e3398201131928028288869df2009c4019698b0487808a8cd8650a04019c99b0048184872e6c33982011519200e988d0595a86bcea9452400802710066262a13906011528b1408919338d2e14146011934b813238c2441ab14d0e3008c8ac133308e82c69901e4544e34b2407891069566,
  0x488c3090e8ade76aa714080420153732271a6277b13350804010d35090d7c6506804879d4420150732671a40434942435f153050200cf9a5e76a67150804101503224f2b48c0266e3416301892409517b48c0466a121e750986011d34c24f51e2c1008912904019ed9c142918046452e010cc509127c44a410068366e5484c200ce8a44853cc02426d121503008e9b4c082848934af]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g920 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] 8 46 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x69d211525c8295de452bbc0985870d3a941a45002c9be04d89e09b13e1362843489409012f1130702105f43d8c707b1280e871c1a7580348ad0600b40b27d61550f026c4e04d89d0862020f06001e0bf83c18805ba940b45001aa8282d13f05ba960b4504102a8020546038a1004a85806592800918)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g921 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 0, 1, 0, 0, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g922 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 2, 0, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g923 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g924 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 0, 2, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x1a0f8e396790727360d07c41cba923944f8615930c2b761a0f70379b60683da8ca9381856442fadc0580ee0b0227)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g925 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 2, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x2116b846ac808459c912cc621166e4096107d1f48fa3f01f47d63c0198741730e82ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g926 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 2, 0, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x58ed2112f4c5066e48d18d9125d01940d03281a82c7961125cf1940ce3281a49cbfe0c2b232659904cb324615920c2b2525233649a4c0615b90c2b74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g927 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 2, 0, 1, 0, 0, 0, 0] 5 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g928 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 0, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g929 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 0, 2, 0, 1, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0xb01d81603a82c0758580ec8b022016043c2c0884580ed0b0223)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g930 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 5, 4, 0, 2, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g931 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 5, 4, 0, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g932 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 2, 0, 1, 0, 0, 0, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g933 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (38, 0x72cf28e4e6f1cbaf8394604db26d1b64d9350f4e6513d05827716b3053528d86814bc5828196b30f338f14671d34ca52b8de6d0309810673f78ce753994ad631d3da613018be3c91750cb2fa1da5d4330b598216b30d2c17e656270ca8f00948a602c17d656271ca8e3f148af7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g934 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (42, 0xf0b6d1b8fc537371463a7bcc261d1e16db371f8c6e6e2cc74f8984c453c30a26e3f3cdcdcf1e9f7a309884785ba8eca531e16eb3b294e7862e8eca541d337b3a66f872cdb4e24cf1589a22b13485829ccb0539160a652c17ea5626eca8f1b1b8b4b2c17e85626f0a8f011b8b4c2c17d85626f8a8e3f9b8b6c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g935 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x4b0d40961a7d360028897ab4687a8961a29581e40b04ec4962bcab18f156301a5869c4b0d3a961a79521d799c66354801e8782591a1eaa1e08f4962cc8783654ee6b9e16d54187c2785b88dca2520712d3a66fa671bb54a07621e0754687408781c4ce3c699c74f51259a8a5a2114b4499c7aa510bcc8d0e7458276a296804480948781a8727302817d73c2db2830ea8dca25a071223fe6fc7cca38f994b0743104f34fc9d47ed2c34a2586934d80e4163cdd1a1e885543f18470e9867b92c3422500d6160a0092c574ce4f324008d3439a68e09250f03819cfe1339d5268434d14b4122968333a8de6815251a1ce0b0501452cea8905f90f0348e50b9421dc2786129061d31b945640e2427fcdf4f99459f3293),
      (14, 0x1689202586b1590deeb21bd84c2baac43af4f3bb09e776c2c76e2343d257c1583089c53ced0a79da4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g936 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g937 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (85, 0x279de34f3bd2ce2df42c76d8c228663b5b6c76b79be0818897aa18463c9866dcce330b768ff6b5596da70b4a8f1cb6294c3c2dccd6b38daae57af17376930b4785ba10f7af342a02338dd6a283086158d8c2b1c4f35109e6a319c5bc858f361847229867c930cfaad88dc66a5ee7862cd9767f1269333393c8687234615b30c2b681844ee156dc02a7d6325d21639e309e6a353cef5b14b2a6112244e5ff46118e8c23214c3370ba1178be3402fe33160284e308c7d7ed3b1e16ec5fc754bc5ce4f0b769b63f12f8e2c6d9010db2ad92919d18471e308e6930cf9ae8d535c250c9867d96c46f1e18c336c7d85f3118db2011b655a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g938 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g939 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g940 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 8, 4, 0, 2, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0x3b8799770f3af1075dd72f1bb42e375cba68a5b5114b70bb87977685c4eb974514b682296dd71d436e3a871d12c7b85e3670bc04e17805cd590b9ab6b72cdb2e3a959c2e3fb85c7e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g941 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 8, 4, 0, 2, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x90c755038c6d0e953baecc843a5571e978dda59ac716cb452d548a5a9d14b55a296a8452d528a5af914b5da296bf452d788a5af4ce7efa1d2a5769f6a6751b514b4da2969c452d2e874a822cd50462a337db47105975635531bf8c3f8b354318a811f6d1cc165d68d54c8fe31122cd53455cc179b44e7a7e34f4fc63f8c417c951af92a39f25443e49d28b347918a8c5f6d1e3e49d38b347b18a7fdf6d1ebe49ce8b347f157309e6d144359d389c64b05977e2171039a31c350f4d0e976a0ccddc35c4385c7b7038f711575339a3863528d7088f220ccfe419a017b34ae379b3df6d1f4165e61bcda2fe4381ecd30bd5c4679b459038fe6035cdbf90dd7c93a2f668a1f8e613eda3f7c939af668bdeae23bcda2f),
      (76, 0x770ebcee1d6ddc3afbb875c770ebaab1b1d2c393a587284b0e52961cea583c9bb8770770edaee1dc5dc3b73b876f558c74961ce12c39cc59c818b3c092b4586568b34a293393c7d905973d0e9624a293043a5af1e9745e2522a818658b3c0b2346f6468dfc62a0293c7e30597410e9543aecc943a5591e974dda59b4716cc452d628a5ab914b592296af452d608a5b1514b612296c6452d868a5b10ce3c5a1d2a6769f6c671ea114b50a296a243a542ee1d59dc3a9bb8757770ea8ee1d552c39025871e4b0e3e961c852c39a4953128ab960843b8e468df455caf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g942 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 8, 4, 0, 2, 0, 1, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g943 : ∃ w, groupOk (mkPar 10 4) tab10 300 [8, 4, 0, 2, 0, 1, 0, 0, 0, 0] 8 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g944 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 0, 1, 0, 0, 0, 0] 9 78 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x4d80649b046e5c0394b8086)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g945 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 0, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g946 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g947 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g948 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g949 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 2, 0, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g950 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 1, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g951 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 2, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g952 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 1, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g953 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g954 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g955 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g956 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g957 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 2, 0, 1, 0, 0, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g958 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 4, 2, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g959 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 2, 0, 1, 0, 0, 0, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0023
