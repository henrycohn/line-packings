module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1578

private def images : List Nat := [
  0x888bbd5569e3303eb2202281198b3400295c8d7d1494c6b3202ea119cdbc2ae011225326714006bd48b4cd8f12804b4cd14d5cd4c676202aa119cd5088075590ba667010c285dd26aea900880755905a667abef2202281198b010c275590bae698bef4202681198b01046add0b6be51bd66e011225322701048bd4cd5cdd100806acc8b4c58f02671202aa119cd00804a4cd14adcd9a6f1202aa119cd01048bd4cf6ae1301046b55135b60f0566e0112253227001312026a119cd010469dd0bab60f8ceef202a81198b20048bcccdaadd1010469d50b6de0f01046b4d115d5cd120806514e9de27011028564e5dda7abed22020c3090b1200495ccf8d18b7c6f42024c3090b10104a3e513b6eb03eb22020c3090b010468dd0b9d1cd856f2201e81198b53ef301049ab0d00115230997821d512254301d151196551f7010499b0d00115230995821d6332d4101d25111012212301d4511961221620153719949a9f701049ab0d06008a309d49221761006aba6885d6385aad348057a04a84aed350057a04a1008c81a49abaeb4095430216611d37aad301049ab0d062880b52261224fa2ad1010499b0ce8b080bd12233a6b73277010d1a28488b0809d92233aaba8804822ec549e78a880b51e61224d95102b29e601191a2880b49e61220da2880bc9e61220d99996101d4511109008a30995821d6038c2ada6a441a5041029daac339657caf5120055c0cc7aa97010499b0d07a040acaec3416555237120056c8ce1008c81a49bb974b38c0ac26a121a5029f5010499b0d07de4aac0e0121a501194128cfbc910a29f7010499b0d06c0c09daaa23923ab8c08da6a231235323701049ab8d2b38c08d26a23123aaa57010498b0ce599d610214611126891230214511d66008a309d7922156891430216511d361002a2ad0449e761002a2af0449e76a040952ee22a27308049220f552ed819d610113611541180483a4965aab82040952ec229e770910302d251194b1994101d25111080912301d45119670912302d451191419d61021461152719961021451112100ce51113b329180914301d651193100cc411d792a15100ce51111a325701994101d25111000910301d251194532d301049ab8d0732b3010d1b2848552f1010499b0ce8a880bd1e61224d62880bd2261224fb89102015371994732d3010d1a284855257010498b0ce54a97120056c0ce92a97010498b0ce54ab7010498b0ce82040bcaac229e79091020155719965008c40a5671a15509102029671993838c09daaa231235091220197819d50388c11955b4112509102025671994008ce5119582257009102015371994,
  0x9808cbd0495b8d015a6b302904118f8d1f62024c3090b8808cadc495b8d231002a5d927c549a09126dc055c0ce7d2f2202281198bb008c9d4495b8d04da71202aa119cd11006b4d554c58f3080495e147b50bacece011225322711804b56134adcd5008c9d849ab8d0008ceadc8b6c1129deae01122532270008c9d4495b8d08d2ef202681198bbcaaf202281198b008cc9d88bab9107caf42020c3090bacad0201e81198b056f01196463a69012ce11a6aa3229122ef202928198b902f01196463aa998acc01aa883965b8a8c01a688396500a8c01a6883965a0acc01a6883965012f130aaa921cd202d0122ac929e7012ae11af253229012ef40aaa61a1312ace01268a3227101f75122833293a9af01024e611493540295c8d7c54969af2102907114934c0285c8dabd4915c80755905a66714c06a5c8b4c58fb9a4a00aae821a514c04b54d14adcd99a8a00aee821a501aad1025071149a9ad01024e6114998a363028e4114d882f430a6a221cd58a75302d04118f98aab302d04118f582b330aec2220f00a6b302904118f982f130aaa221cd88af43024e4114d50a71202d4419cd012b330aec5220f1228c012f0929e70127130ad4521cd012b0122ec549e7012f011aaa63a69202b0122ec549e71208075d905d667b45f42024c3090bada6e011225322798184b453479c6bb0184a453279c6b00184a453279c6b045f42024c3090b7d6f2202281198b8d933202aa119cd7caf4202281198b010c295e147b56904533202aa119cd8cdf62028c3090b010c285dd26d569b42b2201e81198b338028588dac949120806594eace270110295e905b5e70110285e4eaada793ef4202281198b7180295c8dac549908c075e0caa565128048dcc99d5cd8a6f32028e3094d12004a5ccf8cd8bade6e0112253227018029548d7c549000c293614795691200495ccfac58b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 3, 0, 4, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0xe4a1b08149b0d92540c3bfd0c3bf20b92740916950a924609169602130708149c07a7440616ed05c80e043d3d0216850216a703bc000216890188ae0000d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 6, 3, 0, 4, 1, 0, 3, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xf1340081710)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 6, 3, 0, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x134bc21292b314bc170616f0134bc1043d3c119d771292b2119d730616ee10bd94043d3a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 6, 3, 0, 4, 1, 0, 3, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 8, 6, 3, 0, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 8, 6, 3, 0, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 6, 3, 0, 4, 1, 0, 3, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (54, 0x2b0db0293bc42924db0b92af2c923e2b0dcf2abbc42924ee28bb3a1b084a27a50a253b1a253b0d0b925927a4fb253b041b085127a50227a4fc253b05253b1526a4e8253aee1d9472199c981b0a721f05f6242e7c1e9457234ae622aacd0b925a1b0a440913cd21174a0913ce2092091f05f51e99121e945805c80c1d92631c45b11b0a671a310f05c80d199a1505c80b05c80a1806c717467b0275a916004b1580cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1, 0, 3, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x39997939997f2924e239995c28bb573a18ee3999802924f828bb4739997b399978319a702ee6233199e502759e2ee5b738f6183765bb3199e72ee61b36b2d335759e34813933f58d32465f30d33d3199e630d33130d33030d33230d32d2fc58c2ec01e2dc5872dc588)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 8, 8, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 8, 6, 3, 0, 4, 1, 0, 3, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x39997a3e06643d12073c12e22c923b1f05fa1e92713b9302)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 8, 6, 3, 0, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x48a37048a37e4f251d28bb584999dc4f253928bb484f252928bb3b1b084b134bad234ad6234c914792b74e68a81c453b1b0852134bab4e68a94ae311234ad44dd8724ce0391d9473199c991b0a45134baf234ae44baaf51a4d071d92641c45b21b0a681a310e1a4e6a199a16234ae54ae36d48bb354999db4999bf48bb4328bb391b08494549aa234ad5234c904792b646494e1c453a1b08504549a7444b2a444b28234ad3444cff444cf9464956454a86444b4a444d261d9471199c9743149d43149e1b0a43119c17429c8e119c134129371d92624129381b0a6641293941293b199a1441293a41293c4094773f9478)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 8, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 8, 6, 3, 0, 4, 1, 0, 3, 1] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x509a71509a72)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 8, 6, 3, 0, 4, 1, 0, 3, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x589a74530615529232589a73530616571230569560559a7609121153061954122753061452923051133a51133951140e51130c51133b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 3, 0, 4, 1, 0, 3, 1] 10 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 4, 1, 0, 3, 1] 9 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 3, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 3, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 1, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x87c39683ca0b86c5906b46b985e37885e42785e37985e4288487a783cb8c79aa2e83ca717a2a9c83ca738281a168839d68839e810334720ab0720ab3720ab1720aaf720ab280866e7f8c007e005a784b437da46e7c4bb77849f07bd1447bd1457a32b077389177386979a8f67850037738c0760baa75030e7406fd73064f720c1a718ef371ad1d6989176f14956b517d6b517c6b51286b512770cb5070cb4f6b49856b49846f092a6e02486d03d36d03c36c82386b4fcd6b505a6b4fcc6b50596a0ee86a2d176994876883ab6883aa67002e668738650d4b650d4e650d49650d4c650d47650d4a650d4d650d48640737638d895f91af6285bf610c1f610bd1608c375f91b05f91b15d985f5d98605e86715d985e5c0c0e5b80c55a859e59059d),
      (23, 0x8d9e6d7617a68c0c6e8bb9908b91308a8cfb890709784bf9784bfa88baba784b0f784b1088a11279cb20784b4488bab783ca127849f27849f387c41b87c41a87c41f83ca0a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (90, 0x8d9e7b7da14e923d047da14d83c98a83c98b9230d27407015f91f05d98ae8f167f9c376c8a9c9c9b98cc7846e79ac9869ac9879ac9579507029ac988784b1183ca137849f47a32ae99c81a98c74e79a86183ca0d83ca0c6b45f785e4a385e40085e4a479aa5a83ca727a2a9b83ca7468839f978372720ab4720c1c5d92c75d92c55d92c6909a93909a94909a959099505f91f15d98b05d98b25d98b15d98ab5d98ad5d98ac5d98af96812e95062d7846e67bd1487bd149944b4593070a7bd14a7da47a7c4bb87849f17bd1467bd1477a32af784e88784cb279a8a87850047850819210779103c87406fe720c1b5d92d95d92da5d92db909aa0909aa1909aa2909aa3909aa49099538f0abd8e059e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x9e8b259f1afb9e97119d0c47)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0x9e8e29a220eba21711ba864eb99afbb8d0b1b775d2b43bbbb43bb9b611f4b43badb5a11bb43bb3b43bb7b43bb5b39e69b237a0b12715b0bba3b0bba2afa7ceaebbe4aebbe2ad032aac11efa18c09a98e24a98df2ab8640a98df0a98da1a98e20a98e19a98de1aa05cba98defa70de3a88deca88deda88deba70e29a70e1ba70e22a6809ea5064ea485a9a350b2a350b1a20e29a20b25a18c46a00636)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 4, 1, 0, 3, 1] 4 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (23, 0xc38636c20c46c20c09b98c47bd0ddabd0ddbbd0ddcc18e2dbd0dc8bd0dc9bd0dcabd0dcbc18e2cbd0dc2c00e2bc00e2abf0db7bd0dc1bf0dbbbe009ebd0dccbc064ebb0bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 4, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 4, 1, 0, 3, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0xdaa715d98dc2d7b79ad7b790d898d1d7b791d6a1e3d3a7e5d53d93d53d0dd40708d3a7ddd24b42d128f5cdcbd4cdaa2dd02468cdcb1fcfcb41ceb13ecda8a7cda860cc892acbc985cbc984ca8248c90aaec806fcc785bec691e5c691e6c5059cc48de3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1578
