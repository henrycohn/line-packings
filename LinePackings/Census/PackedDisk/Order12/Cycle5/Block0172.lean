module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0172

private def images : List Nat := [
  0x9808a71854441b77008a81854449b7b008a71852441b50008a71852441b503af511a09595b2a020e408cc95d658a804a204e34aed051f722a2d38d33052ef1224769570ab8804cd8255a27a28049204e342ed05a752322b48cef01848a309054aef010cea285044aed121568180c23a750308a81854449f7740804d58255a6712004bca0c33aab01046a315044aef0188c920565522f038804cd8255227010c29b1c885aab1010a81a4ca5de5028049204e342ad011428d18895de72004ab38d2442ad01048bd19033a6b638804cec25522701046bc94e442ad0088ab38d265229012f511a095b5f2bd4807c94664523012d3119c9aadb0a3c808d94664d23bbc049204c342ab2023762a6f38d35201f75522d38d3395c048204c33aabb54048204c33a6b7dc808d14664d23ad8807c94664523012ef122476aeb003c808d14664d23054807c946645237d0049204c342eb202b763a6b48cf1202765323548cef012f1122877b572adc048204c33a6bbc8807d14664523048807d14664523054048204c33a6b000807c9466452320048bd19033a6b20046bc94e442ad7a4779c68d510067a4758de4d510065101684a8c7a4675101484aec7a4676101654a8e8a4676101454aee8a4675101265a8883ce351012652c883ce3bbcf16d64951002009047198aa5e33011428b0c875ab38a4775ce8f61006122407a886652f1510148b2c893ce3122407a88665ab11100c9214ea5e2769a407a04455ab105257229ed38d31880829b0c875aab052cf1224769570980447198aa5e29052d32322b48cef000828b0c87526b01a006a0445526f000447198a95629100c49b90a85aad1100aac10c95de73bdb58de4b4080430808bc24aa3da53080a9228cb45e5600829b8c885eab3ddf54c64d508041cd357c6cb618041a5778cead718041180e942ccaa5653c5f74ce8d508041c5337de8b618041cd754c6cd71804308087424aa5da5909007a886652f13080a8224ca5de5800c44094ca4eef1180e44a0cb55651180e442cca4d65a9a006a04454aef2cd716d6c9718020205271a14bb4ab2080892a0eb55a701850b31d2aaca90184ea32d09aca9300448d18a95de91180ebc90c85565300449b98aa5e293080aac10c95de51180cac1cab4d251180e9220cb55651180c9bacaa452530808aba0a95da53ddb58be4b408041d5778a66d71804041d511a49bacadb80828b0c87526b3d5b37de0b40804a00447198a95e29a00828b0c875a6b909006c0c475aab1ce375a6af6100691a006a044552ef1100ea2990b4d27800447198aa5e6940044819cca5e6b1100c92a8eb4527600829b8c885aab,
  0x2015471852441b774004bc8ca1228d011429b988a5e27011428b28895de7a804661152459f1700466115445a33aad23836e79b880101449190ca5e2f0004661152451f1]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6880 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 7, 6, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x55eaf2c1b350dcbe80dcb312b65172a27b407bbfa0553d90554592962f42962f328895c28895d28895e07bbf823c54623c54727cf5526ce43055e6b2564702486c82486c923c56723c5680557d70027a807bbfb0553d8055458055eb4221b0e02e37f2175e520638507bbf91c534a1f4a8c1ed0ef1dc8781c51ef1b75881498e000198e13640111c9b90027aa07bbfd1a500105545611cfef0f13561a507f19f59311c6dc180c141706f11691ff00198d15c5f51498e100198f136402128a8f11cae70027ab10861b0f13580812490e218b039abd08124a0daa44039abe08124c0553d7039ac008124b0cd0ce039abf0b123b0a1e810992de00199a0027ee08125407bbf2062a100553d404543b03996002e4b101463a00199900199b0027ef),
      (18, 0xe184f0e18520e18540e18510e18530e18500a119d0a119e0a119f2d183f2d18400a119b0a119c0557d22a27b507bbfc0dcbe90dcb32)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6881 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 6 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x14934b00198913691511a79d14a07e0019973927ed0812473612b33861213498dd0b124637935c37935b3612b2351e553498dc0812480b12453313303313313200d03104063081312f05bd2e0ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6882 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6883 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 9 382 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x47062d4806374806384806394705a34705a43d0db83d0db93d0dba3d0e033d0e043d0e054506364606264505ec440d84430d7e409f8a409f8b409f89429f61419f393e12743e125a409f853f93f03e12753e12653b97a33b97723e12563d0dbb3c1aef3c1aab3a1afa3b982b3a1af9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6884 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6885 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6886 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6887 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6888 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6889 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6890 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6891 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6892 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6893 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6894 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6895 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6896 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6897 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6898 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6899 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6900 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6901 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6902 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6903 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6904 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6905 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6906 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6907 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6908 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6909 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6910 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6911 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 8 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6912 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6913 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6914 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x4a18df499251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6915 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x6190e060140b5f8b72581c6e5e1e515d9c6d5c91345b8cec5a977159940a581c6d57140a560cec5400f85501665400f94c80f9539e515210e04e1771510b725011344f940b4e17704d01264c80f84b000b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6916 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 5 26 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x67c67b6646816518de64cdc263924d629689)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6917 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6918 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x6da7066dcaa9880b1286d4d1875d6786d4e985c6ab7b9db484dbbd789b24771d6783e239741709826cc1815f9c8084597e0cf47f0b8e7f0b8d7d08d07e0cf67d08d27c007a7b9db37b9db27ad5e679c158789b27789b25771d69771d6876ce1e75be9f74170a74170b64cdb773f5bd64cd8772c72871dfe6700d0864cd786fdd626e999d64cdc46dbbe96c47276b83ca6a4af2694025688336)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6919 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0172
