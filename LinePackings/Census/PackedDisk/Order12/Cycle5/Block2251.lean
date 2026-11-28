module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2251

private def images : List Nat := [
  0x5524261016820ce009146114684acf710104b2ca11a5501844ac1d242996142b3019cbba584aba06610179204a8bef4011476c90212292200ca6de0e009547118644ad1838d25d6e0121a5122f2200cd5d60e122b0200d75cdcc0128a918568bd0d012ee408d3aae0d012ae408d69ae0d9b8d05d6e0121a5201934baaab44e3202d14b26aa3ce385eae100893cd8a1228a818179b08e64d36011c35d60664d35011c35de06a4536011835cdc6b4533011835d5c600a15611c695d69202174baa693563201549b2c243e276594271014920d055242710176a0d072676011878d142202504b1c6a5d63122ca818149b08e43e76009513d584012b0408ce5de4d2020e4b2a695d639a636011877d1422020e4d58695d6301206a284ebc90d65636100933bd48a36360090f3cd44342ce408159b08a12ac8200cf6d250201d54b26685d6333af0200556c90a12a88200d66ca0e0128e408cc9da0b5524261017820ce2014c9bac245227201548b2c2449e764e36011477d10265542810167a0d2452360094f3cd8412aac300969a5d0012923090a7ddb064d4271016a20d0009d55118685d3350aac300969a5d04b974242436d8c000a1541a4472eed12a92200c86de0e202714094ca9df61022fa190a995b7009d591a04626ebb522c121479b88090af501a0d5a5c45328271017920d074cd05d6e0121a541af40094f8cd8441a960094f8cd8402a12408c475e8d6394281016a20d2901af11a97596285468261017920ce1410a30092a598e12a50200c8a5dcc04d8471856a291080ab6019cb4cd849b236011477d1029daae129874c080201d0408cc5de54b4246610157a04a71200b31559184840aca818149b08ea22360094f3cd84a2a42710176a0d0010ce9b2c2442abb45f4011476c902bc5f4011476c90201142ad9cc920d0742b6100893cd8a23140acdd6408d0010c2bd18e8215200944ac0c8b31d3b42ae100893cd8aa49f60090d3c544bc9f40090d3c544202923090a6de0ea2a4261017820ce40a8a300928d98e201543090c7da5012a4861014bc0ce22acc408149b8d0102125110675a8d011c6a284cb41120328471856929101424871817a288c1228a81812b308eb3db2122855c0c0302125090475a8d91a142004e6d90a81af22004e6d10a231c0a595381848019c492050b315440a92200ca6de0e00a50200c85d5cc83a4661017a204a5328271016920d01014881a4465a8f1011271a04552ed03a06610159204aab9961a66022a2754676011834d5c6a3e36011434cd8680ab3019cbba58463ad4011478c9026394281017a20d2bcaac341c34a88075606610179204a,
  0x7018481856a29129818471856a29109818471857a2910989c830095b414c88284618579290e04684618579290e819d35dea023123201944bac254a27409547cae02322764d4271017a20d0341cc10093b514801882bd60e629122300a8cece3091401046acdcc522172300a8da8e3091201046aba0c52257726d4011878c942646d4011477c902349cc10095859480104a8b28e32257011934baaab44e39b14271016a20d062676011c35d6068a676011835d5c601a8fbc9a2444ab322960094f8cd847314281016a20d2049af11a9759628142b6019cb4cd84646f4011477c902baeae34a034b080011d0408cc5de5485a46610157a04a23a00a594c918486100a8cece309141008a8d106732d395df40090d3c544bbeb2011476c102a3ef2011476c102018449d5d042996019c4a20509b1561228a300928d98e011543090c7da50342f22004e6d10a6100e4ceca11a153008ebca02532a9]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 0, 4, 0, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 4, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 4, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x44856033d6302735f01421e00e981)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 0, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x6ae4a06a1db078fd4068fd7078fd3078fd8068fc7068fd2068fd10589e50589e4058aa9058aa8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 4, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (85, 0x3331a233319d3241553241533241a032419e32419232416a3241682ddd072ddd7431f50031f4ff30ed032b52572ff1852edd062ddd782ce68c2ce68a2ce6672b52552a633a291e57291e62281d5d281d5f281d5b291db6291db5281d812764b22674f3254f6f254f7124e36710ce2223beae2274f2219b3c219da2209b22209b1a209b20219db6219dba209d8b1f09621e46ec1dcdbb1c2fb31b500010ce061af5ea1af5f918d3a0198c6218cff515d4c117078715d432168f5415d4ef1477af13f3b511aa150e68b111b04e12ba3111b04c10ce330f543f0e6cb50d026c0b69ef0b69eb0cef340b54f20b54d50b54ef0b54c10a43e20a5c040910840884df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 4, 0, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (38, 0x32417831f4fb2ce5fa47da8f46f84345f2dc445c1d00e97b31f4f04376c342753341c2a440c49c40c47f3e52800cf2053e52843f6b113e527e0cf2013e52820cf2043d466b3d4fa63ceab13beae23af3e33973663af3e739736738e1d238e1cd37473236cf7136b43635302d00e97c340794)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 4, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x496f614e408e4d74744ce6184becd7496d7b496d7e4a226c496fbd496fc7496fc1483636)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 0, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6ade31496f5d496f5e626ab86ade54496d82496d856ade0c6ee5476ee5316ee53e705368626ab96ade30496fb3496fb600e96f6ade2f00e97200e969496f626fe0066ed0bc5c65f56d74f758c17f446cfc00e96d6cd6266cd67f6bdae86adbe16adbe96352536adbdc10c84768cbf669cab268cbf46270db4d74755ff2ac496d7c496d80496fc0496fc8496fc2676d67666d9a666e6b65eb9c64672964672b60d76760d74060d7b46271aa6270b95eea1e6271a96271a56352545d6d536271a260d7476174a55eea555d6df860d7495ff2785eea815d6b4210c8435c64695c63e25c63e75c646b5c63e65b6edb5aee015936e958c18a573d865673d052a1225146a300e3e500e3e955631954a6fa53697352a17351469000e3e050dafd4fcac4),
      (13, 0x496fbe765eba756ad468ced76ade437556e774479c6addf8736a4d736a4c72a3c671a260626b02)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x7b24497ae97f791d95786d0177e7cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 4, 0, 4, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 4, 0, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 7, 2, 0, 4, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (60, 0x9130bc903d22903d21903da6903da5903d99903d52903d5160dd0660dd738be68c8f739e8eed026352588df18460dd0a60dd774ce6874ce6864ce6666352564ce67a791d69791d93791d918cd5e68be68d8a41a3899b27899d93899d8f88167087170a86cbd1854e1e209b11219db35146ed84cdb9832fae82b6a3814d2f80dd647f47077ea91610ce091af5f818d39d15d4bf17078615d4ed168f567d55d612ba3010ce367cdadc0b54ee0b54d40b54c00884e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 2, 0, 4, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x94eae793736093736192e1c87b24477ae97d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 2, 0, 4, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x956218)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 2, 0, 4, 0, 4, 0, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x99dffb986fb197d23497d23397d23c97d23b97d22697d22e97d22d96c68f96c68e96c6a296c6a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 2, 0, 4, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 2, 0, 4, 0, 4, 0, 6, 4, 1] 11 2047 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (49, 0xa46faca7d28e9d67585146a400e3eaa6e746a53d1fa53da34fa7638f60b6a46fab9c2a4aa32d1588167788167488167388169d88169a881699a24aaa254f5824e84aa1d1e7a1d1e5a06373209b17209b16209b14209d7e209d7d209d7a11b69f11b04911b0489fce959fce6b0e6caa9fce999fce7f9e6ed20b54f113eca90931409d67599c2a479b39a488169f0e6cf29ae4ba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 4, 0, 6, 4, 1] 9 78 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 4, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 0, 4, 0, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xaa8746a90633a80635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 4, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 4, 4, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 4, 4, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 4, 0, 4, 0, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 4, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 4, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 0, 4, 0, 6, 4, 1] 5 20 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0xab0b0eab0b0cab0b0fad0c2fac0787ac0784ac0785ab0b0dab0782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 4, 0, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 4, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 0, 4, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2251
