module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2245

private def images : List Nat := [
  0x5080c9d2c6811c9b40066d6445090fab1d01a6e401a4b01212408ce5de8d2020e4b2a695d6385646610177a04a65942810147a0d283806bd6445090d122ca818149b08eb3806ace045090d55242710176a0d08180e9d6c251189936f501a0b1a5c49a636011877d14264eb7300891add05080c9de86811c901206a284ebc90d64ef4100913bd48936f40090f3c544342ce408159b08abca0e1aea601189011d0408ccada4b201d54b26685d6333ad0200556c90a8180e9da82511890128e408cc9da0b12a88200d66ca0e12250200d45ddcc83806ada445090d2014c9bac245227201548b2c2449e744a960094f3c584342ce100954cd8a64e36011477d10265542810167a0d285eb3019cb1a5841214c300949d9d0012923090a7ddb064d4271016a20d0009d55118685d3350aac300969a5d012a92200c86de0e75606610179204a9daae129874c080009d591a04626eba8dd05a6e401a4d030467120aa225741af40094f8cd8441a960094f8cd84702b35118919e3664c02bd1448190f6394281016a20d2901af11a975962898d8e4d6c401a0b12a50200c8a5dcca8271232c919dea04d8471856a2910702b711a0b2b6480398481856a291250acc300934d5d0bd1f2011476c102b3a74100893c58ab42ae100893cd8a010469d9ca6a21591ad0508154b88c201cc409533c6d481af22004d7d10a40a92200cd5de0e01046aba0a6a2570188c409509bad42019333ac91aeb050a96011914cdc6341cc10093bd14881af20090d7d14441a540094f8d98440a5601a0d5d5c475a06610159204aa32f2100913bd48922f40094f3c58471ad0200556c90a40a50200d75d5cc01046b3a0a6a255302125090d2be961011271a0d2aeb681ace100954cd8a5328271017920d083a4661017a204a5524261017820ce201cc12ad33c6882019612a913be489b236011477d10240aca818149b08e1200a8d2c6711930104a9b986a22d1201d0408cc5de540104a8b2c69228f1200abca86711910104ab32868224fbc2b3019cb1a584b522c121479b880b3234011477c90203234011477c902b526e129874c08023a00b3155918481008a9190e8b29753282810177a0d2011c2a31568191202a42710156a0d0000467120a6a2550118692856ab91084af5019cb1a584b42b3019cb1a584019c4920568b154ac2f3019cb1a584008c4a21509b9961008881a4c7aa97042b3019cb1a584b45f4011476c902bc5f4011476c902940066de845090f23140acdd6408d0018449d9c8a2991010469d98a821d5231c0a59538184800944ac0c8b31d3b32ae300891ae12942f40090d3bd44b42b20090d3bd44,
  0x45f4011476c902128067de848490d732b7300891ae1265880acdca408d0010469d94883995128067d90484a8d0088a9b8c8a599103080acdca408d0008048d1067315301046bd148839930088ab38c895191042b20090d3bd4400804ac90673151012b61220d5cdc601276119cb6d608001f2011476c102000809c58a408ce0026e129874c080202b61220d5cdc6002120090d3bd4440a54300907d94c202563090a6d60e40954300928d98e202923090a6de0e95d026d60a200cea5d026ca0a200ce0104862ac684a8f201543090c7de5034a0e40817ab08a01154408d28d98e100d2229107de8c0114c408d49d9d0100c822ad07ca8c008cc4114e8da921224a300978d18e1225051017ab8cc50914300928d98e95e066d10e2004a1224a81817a308e00912300907d14c0090a300928d18e0008a3090c7d250451427de4c200d012a4861014bc0ce1225051014bb8cc50804a22c683993101126114685a8f800d2611c2452eb1291261014bc0ce038c2b3090921541490a81814b308e1228a81812b308e1424871817a288c951026de0a200ce101548190465a4f95a066d10e2004a81ad22004e6d10a40a92200ca6de0e12006bd24463a0b12806bd1047424d80a56200c85d5cc650809d9ca408d0030809d1ca408d0048808d18a408ce00a50200c85d5cc04a066d10e2004a00804a214683993049026d60a200ce01046b2988941d51014881a4465a8f0088a71988952d1000486114684a8f2014c92054b38d02018a71854bc910001026ca0a200ce002066c90e2004a0014261012820ce9818471856a29107018481856a29129d942710146a0d085eae100893cd8a300905d24cbb92312292200cd5de0e43ef4009513cd8401196409533c68f12250200d75d5cc64d36011c35d606408126da8471a0b300905d24cb3923011d0408d55de4d100c87aa90bc9a51228a818179b08e100d26a28ebc165a4536011835cdc665a75300891add001182bc0d49290f011c692856ac10d0118e408d3ada0b12a88200d76ca0e0118e408d49da0b008ce51192bc2a9a494c3c6c2011c9b4533011835d5c6b4c027d1448190d122f2200cd5d60e756cc100933c548a4402bc9447190d0128a918568bd0d012ee408d3aae0d122d0200d55cdcc012b791a091adaf012f4409533c5ed9d4027d9448190d64d35011c35de068d14c3cec2011c98cc02bd1447190dacc066de045090f9c406bd5c45090d9c406ad9c45090d01275819c91aeed012f4409513be4dbc402ac9447190d201934baaab44e3202d14b26aa3ce365aae300891ae12202174baa6935636594271014920d072676011878d142]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89800 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89801 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89802 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0xa1e550a1e5f091d56091d57091d550a1db30a1db2091d75086121086122074f4406c7320545b604ce1e03be9f02f39901935c0196c800932900932800932a01970a01970b009694)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89803 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (63, 0x25414f25414d25419a25419825418d20b76225416423415524dd722341a022e0a221ed0520b76320d1881f3d221d481e1f3da61d481c1d481d1ea75d1d481b1b3de71b3de91b3dc01cc3cc1cc3ca1cc3e91b3d341b3e231b3d631b3d620d3d360c371c1a03371a033904ce0f19f37412c5e018dd12175f9d176fad074f490f46ec16735f15e4ab0d3d370c371f1403e913053c10480610480712c5e11150cb1150cc1150ca1048050f46ed0e48560e48550d3d380c37230b03850b0386)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89804 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89805 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 2, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2846b133e3b333e8cd1b30e91b30e81b31f31b31f11b31291b31281cc49b1cc47e2c2ae84316e84316e64316b24316af1b3d381b3d371b3dbc1b3dba1b3d6b1b3d6a0748574264a94172394062fa0748563f735f19f3893b70fe3e6f353b6ddd3dbd3d3dbd3c3c5a593c5a5a2a69e63b6ddb2a54df2dda5e2c3c4a2a69e829ef422a54e129f1fa3a73b02846ad33e3b239e2f62846ae38ca6e38c9ee2846bd33e3eb33e90437199937199b3727ef36ad6a36ad682a54e235e9eb3469962846af33e3b733e8d22846be33e3bb33e8da3218da3218d900996900996a07485531e4ab31e4e331e4e431e43b31e43c3096ed3096f02f4a692f4a6a2a69e52e6dd52a54de2dda112c3c392a69e72b69e82a54e029f1f929f3ca2846ac275a332649d4),
      (5, 0x2a69e944ecd02a54e429f1fb3a7385)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89806 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 2, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89807 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89808 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x46acb946acb2450c51)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89809 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89810 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (38, 0x25417354f4a21d493357da8e4df0c94df0c1565c1b55e97854f49b4df0c64df0c853c29e52414952414a2a527f4e608a2a528352667e2a527d4e60602a52815171692a52854be1bf50eaaf4feae44e603d4e603c4df0c74c73684be1c44be1c14a1d574a1d5f4a1d6649302b4836b4470797)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89811 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89812 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x5e340d5e3ea15d749a596fdf372d1460e610596fe25bec54596f695e408c5d74785c493a5f6cb9596d88596d8a5e408a5d74975c48395bead75a226a596fe0596fed596fe3583634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89813 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89814 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x8071a475522b75522d75526008627a7b705f7af1a27af1a16962b68071a018d76777d74677d7b77f71aa0862867e61157d787d7cf3e975523975523b7552640862857b71287af1a97af1a769631c79734474d23478546077d7b874d23c73579b76534f7357b77357b675523175523374d23873579973579a7357b47357b361c8b47357b504c8420861387263df7263e408627c7263e304c84108613d71e9677071830862876ff1316e26f06e26ee6e26ef6dbd896dbd7d6dbd8a6c3d846c3d876c3d8a6bf13008627366a1236bf1316ac21928469f2846a12846d308627255e3e855e3e655e3e369631855e90268a6eb68a6ea68a6ef67d21e635eb366a17465696764303728468c28468e2846c9635eb262d9e055e3e255e3df61c97255e8fc),
      (12, 0x826d99826e6a73597b81673481673577d76677d73f77d7b38071a808627b7e61118071a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89815 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 4, 0, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x8070da5d747973597e596d89596d8b8070dd5d74987357a6596fe1596fef596fe663610b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89816 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 4, 0, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0x8ed61c85eff57357729a5323596fe5976ac599cd7b8edd5e98f09d98f09e97569f96401595e2c49247658edd1f946a4e7355c793a3c5922244806b0191d908907104596f6686e32486e325806ab78edd708ff21e596d8c8ce4958ce4978edd2d84e54673596f8d60e38ce4968b53808b53888b538a8b53858a45af8945aa55e96e88c8d187630355e9718762a486e2bc596f6a85dffd84d0bb7265f383f39b6dbd70566cfa55e96b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89817 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 4, 0, 6, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x99cb66b06d709636ce806c5355e8fe99cb828edba48edb95af7256aef843ab6e58ad5c4055e901964014acf0c9ab6d91aa4c4355e8fba4d625a4d67ea9d9c28edb6e8edb7575522c75525f8edb698ed842a3c0a9a4d627a4d681a8f738a7f813a6eaa375523a7552637af1a6a5f163a3c0a5a4d624a4d67d73577f73578073577e75523275526173577c73577da3c0a304c84699cb3ea2c95599cb3c04c845a1e89aa0674a9fe3016e26ed6e26ec6dbd816dbd826c3d836c3d889a52b39a52c89ea1d52846a02846d29a52c79a52ea9b353468a6f168a6f49d68b29d693d9ca18a28468d2846c855e3de55e3e19b352f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89818 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89819 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 1, 0, 0, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89820 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 3, 1, 0, 0, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89821 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 3, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89822 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 0, 0, 4, 0, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89823 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 0, 0, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89824 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89825 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 4, 0, 6, 4, 1] 5 21 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0xb20af6b20b1cb20791b20b1db20af5b20b1bb10c35b20790b10c34)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89826 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 0, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89827 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89828 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 4, 1, 0, 0, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89829 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 4, 1, 0, 0, 4, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89830 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 4, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89831 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 4, 1, 0, 0, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89832 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 1, 0, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89833 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89834 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 4, 0, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89835 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (59, 0xd5ef54d5ef5ad44fc6c21adccab722d30d31c4d9bfc86ca8d25d3cc22d16c22cfacab141d1d052c869b7c4df1bd06cf5cf3718ceccb1c86ca7cddad1c86ca9ccd4f1cb8f81c22d04cab13fcab140c954d7c86ed9c7aa11c21ad3c66937c32ac9c21adbc21ad0c58fcfc4dae5c32ac8c22d15c32649c22cf9c10298c000d3bc823abf02f3be04e2bd0465bc8239b883cfbb0d3bba5bc2b98a90b882ccb79b2eb78c4fb60ad8b616a9b58024b40039b3002b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89836 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (48, 0xeb8a7aea085ae98f46e80b50e410c6e41043e7a718e431d0e6aa5be44e87e590e9e42f86e44d23e3403d6c3bfe6c3bffe08df6cab047e285fae1dab2da6edae089e89d53dcdfd55a33e439de09cccb8e23ddd05bdbce95dbcd33cab69fdc0c51dbce6bdbcd08cab049dbb1ebdbb0e4dbb110da6caacddad2d9d390cb8f82cab048cab046d8807fd600b2d783c4d6029c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89837 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0xf18767f1876df2133cf2133df19337f1933def0005f0000cef000cee803eed076ced076dec8005ec800c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89838 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89839 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xa1e56fc1b2b0a1e60fc1b2cfb0bc00a1db4f98bc2ff0169f700bcfee10efc1d97fdf3a0fc1d98fb0bc1fae239f98bc3f802dff700bd01935a0193590196c60196c5f609b3019709f589c5f480d7f300a6)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2245
