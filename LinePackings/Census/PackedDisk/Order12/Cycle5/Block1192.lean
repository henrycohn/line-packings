module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1192

private def images : List Nat := [
  0x15140311934ba3601a0473053bd14800984740cbada48040c0111d34b17505228789523008c1214021a576c1f420156a31c34ce06742cc49013a2846b3a6c49011a2846b3a8c4901192846742ac49013b28469bacc49011a2846a3acc490119284620182419d55c27620282419935ba360090021a135b9b501282321576c1f220142322556c1f720182321577ca3400900311538b1f44cc778d560339a58cc777d52033165001527a0456c0c022816652433be085d4734dda0341e5018825220f6cab6201ca608d7a22502281465e433be080104e3598b4ce344d4738dd60339a530202428979d18e10106838959d98a50980219177ca34010d0939834d6ca2018ab08cfa22500104aa31c74ced0010ce859834ce8a0104a951874c6ce100c8a28919d98e01142419959ba36aac734dda0341e512900311959ba369a4778d560339a502844732893c6f200940219156c1f2024738d560339a5041d55c8c56a0400008a608d17a2920008aa08cf6a25001182321577ca34ac1d75c8c56a040b41d55c8c56a040008c4629117da9261016751433c64800904530d3ad9d002c734d5a0341e50100c751433c648000c2428919d18e1214021a556c1f701142419cdac276011c68094d92296941d75d0c56a0401018ab20c57d25074004532c71a6b2050823224b6c1f60388241a0d5cab6001d0a98456c90a03804532871a6702280c75a833c648010468398b4ced415100311538b1f6800d6938834d58a00944638c9ada1210148a48c56de0e2380c54ec71a6b0008867410b6de54029948a0457c8c0000d0938834d58a20142419959ba3620142419cdac27601142322556c1f7b51527a0456c0c06101672a833c648008c45220f6cab600082419cd5c274051527a0456c0c0028823228d7ca361490021a155b9b7b29948a0457c8c0b2a8c890099b8c202a8c890099b8c20524a790098b0c20088663ac95ceb00024a790098b0c2610148a84fbc90610090b19899ba8a30808941cbad9840184e9b091bd1480100c8a84fac906100c45220dbcaae6008683ac34ce8a008caa11c99b2d0610169b8cbac10210090b21477ca8c0100c9b8cbac10211810aa14fbc9843004cb3a055d6480104673151bd2480104892991bd1c62300aa59c34ce062018aa08d79220e008867410dada4a2018e99855b410a011868094f922966100e9d9478d1020008e9984dac10a008c46290fbd25010088940cbad9cc20182419cbac276201868094f9229600082419cbac26c0000a790098b0c230810ab8899d98a0184cb110fa2a5000082429878d26e008c4531c99dab00104cb29077d2500104aa30c99d9d0,
  0x104c352498ddea0088663a0bada480104a44a877de2c95ded2a286009514081035a456d5eab5270599c81008c1008a6490fada0600944638d3ada08034b55c9e01222705270599c81008c0008e640cbac902100d28214fbd184008c462a4fbd2081008854a0dad9c603806142655d52cb2802322857ca2cb4eb0599c81008c856f2599c81008c55840311899ba34018825220dbcaae01046441cbada6c0114241a0dbcaae01844532c98d26e0104643a8b9da2c1201034a856ddea1280834a857de2c01882521cdac276010c24298f8d2761201035a456d5ea008866390bada121200a252477ddb00104a431c79dab00104a451878de6e1008a620cfbd2500008a608cfa22508380614aa55dd2c03082419cbac27602802322857ca2c01844531c99dab0010464398b9da348180e25a435d5a80104a432c78d26e000824198b9ba34acc695de20231e701046839899da8a0006b6cd2023a2720142419d7ac26c000695ce20231e71200462a477d2f001048929878d2ce01802522056caae0008aa08cd9220e01046731498da9200804629077d2500104882a877cacc00804522076caae01048849477de8c6100683ac34ce8a0118e99855b410a1008a9410dad9c600806741056d64a0008c9b8cbac10230048941cbad984100d0aa14fbc9840080663a055d6489504021a095b9b62300242ac78d26e12006742456de8a0180463a035d64812806822857cacc50804732878da480184aa11c99b2d001046732898da4a201948a84fbc90601050359cb4d66c5b4754dde034a25018825224f6d2f0201cc9a851bd106008867424b6de882028c8a84fbc90655804732833c648201969b8cbac102010cc75a834c64a0118e99855bc10abc4f34d1e0129a5bac699d5a0341e56ac754dde034a2512240311578b1f4008c4731538da884ac759dda0341e570096ac0cb6c902044f34d1e0129a502c699d5a0341e500090748cb6d1020008eac0cb6c90251016652433be0801142419d7ac26c100d2ba14f8d18401182322977ca2a9baac49011b2846008c462a917da4800904531d3ada065101465e433be0803a6c49011a28460100a652433be0803a8c49011928462500a65a433be08001c462851ac90602804732833c6482020eab1479d90295e060516f2b469011d0a984dbc90a012ce9984dac10ab3804532871a670231c0309578a274201cc9d9478d1025524240097819cc012069094fa22cc2280e832c33ce8834a00209177a9b4858c0111d34b175a59420222d2bcf312980219177ca3495d7469a081008ea5a28789523008c010c2429919daae0184463a095d6f201046941cb4d6cc]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47680 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47681 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47682 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47683 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 1, 3, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47684 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 1, 3, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47685 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 3, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47686 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 3, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47687 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 3, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47688 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 3, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47689 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 3, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47690 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 1, 1, 3, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47691 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 1, 1, 3, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47692 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 1, 1, 3, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47693 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 1, 3, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47694 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 3, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47695 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 3, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47696 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 3, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47697 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 3, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47698 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47699 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47700 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x53be9040de50383a9028de401199d00999e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47701 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x6f889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47702 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x12cdc7114a70114a7f10996d0fcb130ecd930d4f2f0c83ad0b3c020a1996094dc408cdc30703ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47703 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x2146ae2146bd2019991f3c051e0da21d036b1c0df71b4a6d1abc0319c72b19c72718999817837016bbe7158df914196c139997)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47704 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47705 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47706 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47707 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47708 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (32, 0x3108e2310aec3031e726be9626be942e297c2d1c682e29702f89be2e297b2d1c5c2c09b42b00a72a025c26bde926bde726bdc026bd6329bd3626bd622743ca2743cc28b71c2743e926bd3426be2325833925833724810623876b228009228007)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47709 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5ce9e95b68cd5b63b35ac6b145d9925816b959dcb458143b5767a4552d6c4deb21553756565ad44e8ede4ceb1a5537554b4f044deb2229bd6954643a4ceb1528b71d5383fe5185025202e05185035004724f043a4deb204a1af84deb234ead104e9aeb4deb144b1dab4ceb194a1af64b3278499d724a1afb499c074804c246846847029d46843a45d9da45daf7443dae43cd7d275b89275b81275bb043cd77275b8c275b88275b8b28907b28b13542f27941725b40d5d4275b293b4d8c275b51275ade29bdb9275add3f9798275bf83e1139275bf93e399528b71e275c0b35cd273b4dbd33045e33045f3d845a3c8371275a19275a69275a333b4d1d275a833a4afa3853db39295f3853da37e62537c02f36402735cd2934cb55330453320410),
      (22, 0x6814ad5fe0fa6229736767d06653b0622fc262297165599b1149c6114a093b2faa114a046414236364cf62297261d3d6603c0f34a9105ff3855e71fb5cd4e45d6cd0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47710 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 3 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x720ee831092a722d177107373114952e4b502f89172e4b4f70823855517d6a0d4c4e8ef36f873855517c6a0d476b4fcd6a0d4b6b49856a0d4e6b505a6a0d495203d36e94876b51286dad1d6b51272a03ab6c02482a03aa6b4fcc6a0d4a6b49846a0d4d6b50596a0d485203c369002e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47711 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (71, 0x85f382925de384f82540d5d391782290dadf90dae08fcaa88ec73f8df6968c4f278377108c4f2a83770f8b76d07adba67adc017ac3df8add8284f823895e1b886cd440d5d284f82287f0f686f70f28907a28b13485f39384f82440d5d783771181f55782f1f93b4e8081eed1805ae07f67ce3929605464b97e75507df1bf40d5cf35cd2c3b4e9a7c851d7b057375561b7556177ac4ce75561375560d75560f7855ca7855cd7855d07855d37855d77855d279cedd79cf2a7855cf77480d77480a77480873473b73473c76473f7550cf74480573473d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47712 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (91, 0xb254dfb254e1a6449bb254e4b646adb646b16416b2b572393b3dbcb47389b35a593b31f33b3d6b566f35b269e6b269e83b3129b269e96416e89c48573b3d389c4856b1bd3d3b30e9b0467faf3e945b53c0aec6fbaec6fcad45df575301abf0fda00942aa5b8caccaf9accafa575300abf0fc9908caaa5b8ba960f4990ae47adb459f3dcca65ddf4a0f4028907928b13357531f550f5aa65ad74a0f58a8371b566f6da76629a65c9ca5d4b739295ea5d4b857531e4a0c47550f594803f8a4853e4700b3a3045fa28470a184107556159f32379f4ed47855cba00a239f4d777855d49ec0277448049909c19d9c699c48549b1a159b29359ab751990b0598038898038697008696037195179a9403e9930337)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47713 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47714 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0xb254e2b646afb646bebcad6aaec6fec79491c675f7c5caf3c475bcc383aec2836fc1539e9f4e03c0bbe6bf808cb954ee90dadcbeba30b954d4bad4edbdf5f8bc8f56bb84e1bad4bf7855d6b954c079ce09b8d39d79ce36b70786)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47715 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x114a1b0fcb12d4ba32d34cbcd2803ad14e2fd08028cb149bcf0f52cf2d66ceccc7c78916cd04decc03a3c38237bad4d3275b83ca03b3cb0925ca024369002f69002dc98785c80089690026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47716 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47717 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47718 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (54, 0xe799f7e6e4bbe545d665599c1149cae4c6f8e3990761d3d5e29266e13d47e0dada5d6cd2dfa7a8dfcaf145d98b5816f7de6fa45383fc518500dd04504deb134e9ae70b16e0499b0e51850146840f45d9c345dae9443d2b43cd85275b87275b86288fdfd7d7d8dc5605275b1c275bebdb0d0233045dda8338275a0ed9c6b3d846acd7d7d737c026320450310b13d6a70326be95d5007b26bde82743bd258338228008)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47719 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (82, 0xb254deb254e0b646ace39969e6e4e3ec4a69e6e43bb269e5b269e7ff18da9c4855fe96edb0467ee13bfbaec6f8fd924b85f379fc76ccc5caf1fbf5e5faf6caf9637f7adb1e9f3e14288fdd85f38c566fe9a8371ad9c97ff8e385f70560f6856ef5840f7556149f32a19f4f23755608f4c0269c48539d9c5df31263f21abf980387980385f10385d7d45adc560eeef70890dadaf0be95d7d4588c4f23eff6ccd7d3d87adb777adbed7ac3bfdc560ceef707ed5b87288fded7deb5dc5609ec75f6d9cfc7eb54e0d7deb4dc56087c850075561a755616ea44a075561275560c75560975560e79cd8575560577480ce9c5b1e8467e7550ce)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1192
