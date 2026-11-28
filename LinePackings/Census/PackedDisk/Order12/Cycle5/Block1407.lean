module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1407

private def images : List Nat := [
  0x30044839155b65730044751135b6160184c2290fbd613100c4821d76aeb35100c120cfbd61310086521977c6939a6a3bc564019cd0100a120cdacdd1100c4741955a67710086549957a63761140b3a8919e3210086441556be57159480188dacdd10288c11915bbe5170086b418b1a6740184c229117de55118085508f8cd96118104488d7d1563004e8590b2b6541100a448cf6d61650082a498f3a63603a0430a546aee951016120cf6d6130100a120cf6d613800867498b1a6b6100ca44a0f2b6b622ac063a8919e3250082651d13a676bca9079d434b08000946239934c697000825498f3a634100c8849cd2aeb6008c4651d14ae7612004950cf6ae162015411913bb60f01048650d19add602563acda401a0f008065208f8cd950008a11913ab60f30048231538be970114263a9349e37100ce229978a6751008a339959a637008065488f8a59403080a394919e3200046229117b65540a54010d1badcd4d563bcda401a0f50804450d17b65665880a394919e329d523bc564019cd73080b414919e7401046551117b656010c2732134aeb7acd23bc564019cd01046531138be9700004120cf6ae130104a33913ab617000806394919e3201882741955a67710146239934c69700886441556be570104c551113be562028a11913bb60f1200a950cf2b6160104a650d14cdd60118271ad55a6713008e121576c6933004e231534c697011c262ad13a675100c8229977c69310088339935c6970114063a8919e3200046231514be5500144119156be51040067488b1a59450916010d3ab60f5090c010d5bbe5123a0062ab338d375080c450d12be5601844839155b657201cc120d1bae5501844751135b6162018a120cfbd61301a04129137b69700886521977c693010cc129117de55008c4821d76aeb30090481a555b6ef2014c11915bbe51011c062a7138d350104c339135d61700044339135b6150104642a177b6b3000805324919df001048331d78ae753004443a135b6b71180c22155bbe51100c463a935a6375008264a8f3a6361100a321d56ced1100c8742cd2ae74008c464a8f4ae3611008339935c69700886522556bef1008c4722d56ae711008861a935c6ef201cc30a12baea923140b3a8919e320184443a135b6b701046532514bef5231c0b2a7138d350104a331d14ced500044331d14ae75000035a5a401a0f000002314919df00184463a935a6371008642a177b6b320046522556bef1008c4732d14ae75008c443a135b6b710088331d78ae7501844722d56ae713080e412548b6eb1100861a935c6ef0104662a977a633010c242a177b6b3408045425569df7,
  0x1046659498be9201048551878cece9de27aa5e40094d50914010d3bb60f5008c120cfbd6130008a120cdacdd17008c3404bbc914a2880b324919df003563aa5e401a514b563bd5e401a51010c2651d14ae7663880b414919e7403804854c35b648011427419549e772014263a9349e3701046552497b6f001048629c79d6d053080b3a8919e32100ce2214dbc6934dd63acda401a0f1008a321cdaced101802849c55a6ac0008c1190babe51009480188dacdd11008a341cdaa676100883398b9c6d400046231498be9255080b324919df0bb563aa5e401a51040c2712d34aead50048231c79d6d000048229878ce8e50804452477b6f062880b3a8919e3202880a324919df0010c2732d14ae7501046532898bef2001639a5a401a0f0104a33a09ab6f2008868590b6be5420154120cdbcdd12018e3404bbc91412ac80188dacdd10114c11915bbe5100906231538be979d9d548d878a88001186121577c6936100eb4d433c688259c062a7138d350008a120cf6d6130100e64d433c6888008e3484b6d1160184475a095b6b271010655433cec800944341156be570008e3404b6c914100c85508f8cd9610088848cd5d5d610088858cd5cdd40118e1190bbc6936d257795078a8400094c010c9abe5103142241d549e7701882849cd5a6b6008865218f8ced50104e659493c69220182341d55a6777120062ab338d37509880188fbd6130104c758c95d61220186121577c693000c4129117b6550090433a135b6b70098a0188faa613001422399349e359d99589d457a040008c4531138be97611c0b2a7138d3501882742cd5a67440a920188bbc58f2300ab51c71a67010106231538be97008864424b6bef42018e1190bbc693bca8f4344b818041008a3220f6d6d3300901214d7ced50184483a495b6f4100ca231d14ced5100c82298f8ced5000462398b4c6920100a651c71a670008c444a0f6aeb610088341cd5ced4000c2231d14ae7500082341cd5a674041c430a546aee90004a231c74ce906004a23a074d6d210106512938beed008c4822cf6aeb30090481ad35b6af001c430a126aea90104c33a095d6d20004433a095b6b251014120cdbcdd1]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56280 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56281 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x28634010635008bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56282 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56283 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56284 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xa12510992510886350792500698df051250040dfa0318df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56285 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xb0635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56286 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xd788b0c7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56287 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x17924d0f96890f96a716124f1518de144dc2134e1312c5c21145c210cdc20f8ad60e805e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56288 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x1f92271e86191d06331cc67b1b468108876e1a0d941985a0180741)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56289 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x22133e20930c22076e21000b208746)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56290 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56291 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x2abbe929472729472b28199e27999d144dc7134d93134dc326cf2f10cdc42583ca24c6bd23836b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56292 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56293 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x444af226b2ad26b2c32ae403269db0269dbd41198f4364024298e141199b41198943691542934b4119974097a33f40253f402e268d5e3e996f3e99753e99633e996c10cd8739f5bd3d64ee3cc7283cc6062fcb4c10cdb73b45f63ae4ef3992393812383605593992093813073703c73603613404073583363404062e114a10cd782c0d0833dfe632e2932c0d5831dd623072452c1d9e2fd3e12c1da42b53ea2e39a32c1c852dc5eb2c1ca82b6980)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56294 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56295 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x483d3e26bd3f5d96f24830ec481d6a4b16f15e37535d8b11268d525c9af0506ef94c39a0506cc14c39a15b052d5301435a845959808e5845e257507c5692b15512ad54840053014252008d4f5f9f4c39a24f5f9c4c39a4480d5151b76b506faf4f5f984e1aec4d376b4c39a34b0b0f4accc6493a84144dc1484e4f47000246c6fa45002a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56296 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56297 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x6bc6ab735f90728d466dbc067163b16fd3dd700aac6e8df86dbc076dbc046bc6e16fd39c6e8df76dbc056c505c6bc6fa64d4d167698164d4e96a5d67600f5766538f694f466802e16803d46769805f878266538b654e1464d4bc63f59162538b61836b600e1c5f8da2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56298 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x800b127f9a007fa9067fbc117d061a7e92557d05f5751ca17c27f47b31e6751c7c7aa7067b4e93751cab751c897acaa9792fad752fac78007a78008f770b0f76c5eb751ca8751c85748782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56299 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56300 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56301 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x863c02294a70294a7f85199684996d144dc426cd93134f2f26cdc310cdc78303ca82cb138183ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56302 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56303 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x9b4aa926afac9a2fad99ce93269c89269cab98191297948696b9a410cd929575d43d64e131dd679454e993e98192ce4f10cdc191e91b3ae4ec90a76c8c27448e83d28f048d8e83d48d14868c2d428c0f1f3703ce8b84d48a03ad87f245895d6288849c87f243)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56304 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56305 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x863c1a9ccd94295040279a79144dc5134ee110cdc52583cb2963eb3703d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56306 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56307 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0xaa5adb26b24626b252a9f209269d9f269da5a864f1436405981971a3e3eba864ec43691b98276ca74b134097a5a6dd61a56290268d59a4e4e6a3d040a4e4e1a3ca7f10cd8f90f63b3d64e693d54193d3eb134e9c10cdbf91e4053ae4f19099718c3bf1a20570909912a1a7443703d28b848da0055135833e9f049c2e114b10cd7e2c0d0b33df9432e2902c0d5931dd639e77b62c1d9f9d72092c1da52b53eb2e39a42c1c89134e932c1cab2b6981)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56308 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56309 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56310 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xae914badf7b6895d63ac8551ab7245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56311 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0xba4d86bf5b85ba4d7ebf5f94be8d0bba4d8fbd763bba4d94ba4d92bc75d4bbca70ba4dbfba4dc5ba4dc1ba4dc710cd8633db85b45d61b6dd6331dd65b9cd2d9e77a3b6dd65b45d6392dadb2b5541b8033eb703cbb6dd62b5caa9b45d67b3d4e9b283cab1bc1ab1bc02b01a79af196d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56312 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56313 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0x99ce9c2c32462c325299cee1aa4e4f2c2fac51afad99cf2f2c4d932c4dc3c29996c117a5c0cdc5c0cdc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56314 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56315 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0xc53c11c52906c51a00da1268d80d52ce0b11d9b753d80d50505f20c80d3c90c6b45059cfd789bdd65f90c80d46d546abd40459c7008ed38143d2052dcf013d575050d14be7c80d3ed00926cf0244c80d5cce0b77c810e3cd6104ccd98fcbc02ec80d5ecbc025ca813bc94028c80d5dc70090c6c94949115e144db7c54b4cc40030c3cb4e210001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56316 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x4ad99526b1f6269d9adfc94c4097a4de11485d8aeb268d54de1147505f284c11435059e94c11465b045c5300ae5750574c1144cf03b4dd845135833bdd8452505f272e11494c11494e0c455059e52c0d012c0d574c114b2c1da3dc5f9f2e39a24c114a2c1ca14ad12949117d144dbf26ce9cc40031db505c450002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56317 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56318 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (55, 0x519044ce09d4c10b782c10d62c324ce927f4e9199ec11773e89a79ce0b12e8999dd65f93c80ceed65b84e208ddbe8ceebf5f93e7f214d65fe5c80cedd65d3fe6d9e5c80d01505af25059cd4d1044e53d2ad65f94e3cd7ec80d0bd65b85e3cd86e4011bdc5f9cd65fe6e3cd78c80d08b3d4d1c7007ac80d54e20aebae9148c80d53c80d57ce0b78c810d6cd6105ccd990e06290c80d59895d61e1046ee06293c80d58c7008f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56319 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1407
