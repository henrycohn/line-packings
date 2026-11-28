module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0214

private def images : List Nat := [
  0x3008e121578d26c2004a331d3ada08610165504f922062004c33a0bada48118104494fbd18402894120d79ba2c30808849cbad9841180e8550dbc944008c8229919daae30082821cbada6c100864414fbca8c100c45310fbcab00118a120d7ac26e0090081a456d5ea0094041a457d62c000c41290dac26e0100e53051a22460100c5504f92206000861214f8d26c300447320bada48100c442a0dada6e9090081a856ddea0008261a498d5ea018101214f9d18400044331cb9d20860086742c34ce8a0308e119178d26a008ca231c99dab06101674ccbac102019c2229899dab001182321cb9da3415248010d75b9b00100c74ccbac10230810755899d9440184e23151bd24850082922877de2c1100a44a0dad9c6b469372cc81008c00082522477d62c0104663951bd2480104854991bd1c61008a440d3b3a8c0008a120d59ba2c50acc010d57ca28008045310faca060004a010d36c1e8010465324fada081200492a0dad9c601802821cb9d1840008c119157ca2a000462314faca089da9172cc81008c0080442a0d9d1c60025172cc81008c2300ab51c34ce06008868390dbca8a20154120d79ba2c2018e340579228a12ac8018959ba2c0114c119177ca34009062314fbcab0011861214f8d2766100eb4d478d10271010655479d902018447320bada480008a120cdac26e0100e64d478d10210088848cbabacc0118e119178d26a01882821cbada6c0104e659478d24820182321cb9da345098801897ac26e0104c758cbac248201861214f8d2761214091a857de2c008c45310fbcab0018827228b9de2c101062314fbcab02018e119178d26a300901214f9daac100ca231c99dab0008c442a0dada6e00904331cb9dab00100a651c34ce06000c2229898d26e00082321cb9d22c040c0712435d5a8300447310bac2f20184c22917ac26e0100a120d59ba2c0288c119177ca341180854891a32ce0184c2290fbcab0118104488fa2acc3004e859056ca8a50082a21878da6e008c4629c99dab0100ca44a056d6ce51016120cdac26e00082521878d26e100c8849c55d6cc010465310fbcab000004120cb9ba2c018827218b9da34301c2229899dab0008864394dac2f20104c551077cad00104a730c9ac2f22014c119177ca340104a650c99bad00114261a898ddf23008e1214d8d2763004e231498d2f201182522878de6e008c4429cd9da34100883398b8d2f2000823218b8d1f201142719899da341298041a858de6e018447310bac2f22018a120d7ac26e019c41290dbcab02014261a898ddf220182522878de6e008c462a898de6e0104a331c99dab000000119056c1ea,
  0x81880732435de887188065a035d648128c0442457de8c01880732035d6482028a120d79ba2c201cc340579228a008c8231517d2f2800c2758899b28a801c43484da22ca02563ab66023a270180283a4b2b688a2880b49834c5c6008ce229176cab003080a29c34ce06011cc119178d26ab3080a29c34ce06aa563bb66023a27acd23bae20231e702848239933c6f4010c2741899da8a010c2759898d24abb563abd2024267bce27abd202316303563abd202426700048231513beb201048639533c6f401046551914cece00948010d56c1f2001639b52023a2755080b49834c5c6201cc119178d26a0114273209ada4601142651c99da062004a341d54cecc101443220dada6e00888331d35d6f000046229914ceae02880a49834c5c66a563bbea024267ba563ab66023a27010c263a898de4a63880b2a034d6460380481aab1a66c1280444a8f3c6cc0104654a8f4c6cc0088a33a156de4853080b51c34ce0601048532913bef20104662ad14ceae00080629c34ce0600080549834c5c6120c083a456de8a120c075a056d64a1208092a076deae01102549878d2ce1208054a076d6ce71840b41854ce8a0118a119177ca3412914018979ba2c10106550919b2ce010cc121577ca34009862290fbcab010144448cdac2ce708c0859056ca8a41840849c55d6cc130045228f3c6767d2f289d49610020388c30a175d53301840821c55d66c008c0441457ca8c3200283a4b2b6f40088a339156c2f201840741854ce8a00144120cdac26e01840441c55ce8c008c0839056ca8a008c0751056c24a12254018978b1ea6580471a6b1a634009c6231498d2f2011023398b8d2f2bcab079d49610020388c120d75cab050880951076c2ce6188075a035d648028c2239898d2f2009843390bac2f20300471a6b1a634128044424d3bef434002732a92aef200880531077cab000880549076c28e50acc018954c26e20154119176c1f22018a119177ca3495eb079d49610020088a41a136d5f7000462298f4c674008045218f3c6740008a119156c1f2008044414d3beb22018e120d75cab050ac8010d56c1f22014c120d7ac26e120049414d3bef4010465498f4c6f4018028390b2b6b20008c120d55c26e01048532513beb601046629d14ceb60004a018934ba2c0027079d496100233040b3a854c64a10144321cd9da34008c043a056d64a101043398b8d2f20184063a854c64a00944331c99dab00088042a076d66e5088044a076d6ce03846229914ceb62284064a874c6ce120045424d3bef433840642c54ce8a0104662a8f4c6761208082ac76d66e010c2532497deb01224081a856ddea,
  0x128a120d79ba2c408c083a456de8a011cc340579228a858d2008954b16e2014295d898d1c6b300471a6b1a634101845510fbca06a327689d4f40804710c0b41834ce8ab018474ccbac10212154010d76c1f281ad2010557a9a8010c0741834ce8a0188e129176cab00018474ccbac102610c0b3a834c64a30102849cbad984010ce121578d26c408c075a056d64a009c623151bd24830102855cb9d9840104a341d54cecc1014444a0dad9c622802932e93beb041840742c55ce8c3200283aab2b6f20088054a076d5c8012ca120cdac26e61880b51c35ce080508a119176c1f204848231513bef401880651c35ce087300481aab1a676202ca651c34ce0601942231c99dab071880b32035d648]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8560 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8561 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8562 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8563 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8564 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x142de8065a1403158600f889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8565 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x5d17c8253b5e129dbc0a0cc685b17d42b23fe14199909e01404a3574233318119998080cc603f18141c8bea0d998d0608ff82c4800140aa40940280306ae823c90c0c3b5e07c5f2030ede0151814083330039999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8566 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x4f24d026061b12804807f2f9c491a7c20bc010fe59808f4e3844151e218df9105e0187f2d383d12241d538d0e27a286e08d437075a1a0de50c8b4384a354032158a180001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8567 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8568 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (17, 0x3245eb094e4284a72a062241230b9a3080cb18bfa6005dd22a0d99891689a58b24c1c57078e2a83611481b58a210180832d8039997)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8569 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0xe94f84253b3c129da41cb27785b17d86224723846bd1bb14984a35606dc9dc35c72b080cb78bf4fa85dc8040d998f168c708b248e0550ab234c02e0306af023c9140c3b60336403030ede81518180832ea03999b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8570 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8571 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0xe92d300c655a0632c324e6e1927364c0c9e5e48999e238bd191b371c829af0455fe6224684105361c86eb7a42c72720a6db905371069804a405d621fe5790151ca07c066c3d03ca199df48f06674772294288407)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8572 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8573 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0xc21c6470b772c13f616066588e2ee457996d22aff291233b4aceb8c55011c1dc8a39538410a60934129d990946a981835700c3b7652803028892a9406bc09e08004e8142268067933d6289602624a803f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8574 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8575 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0xb924ca664a702e493a99929fccb22885d4ae7325df398f2984c58d706146ae3048af0b3d6ec37065a5f83a92e49569749e74bc1bee5d3c052e492b16c65b0b5eb1e5980d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8576 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0x202645420321c7fc6001649011fa49581b4fde0dcb1306d3d59f529b4f94fda7c99973decc79e860acd94f52793c023c46f21aa6be8d692987793583b34aa11275b086261675c9493a348b9cc76b4e5027671849c3801b19bc1148dc074e6d8370364b789745b88d640fc6b0da2354d7c9a404c4d1080c6780d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8577 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8578 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8579 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8580 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8581 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8582 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x10deba28598df4206fd20e49410431be811250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8583 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0x11e0c32811227410986221d6a51c8cf68d80cb460363a2c012d102d4e8816894544572240365102d0a87bc00)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8584 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x10b31bc83924f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8585 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0x1254fd8a19dbb514bb928d84114321c6a28b7750c6ae283d6293feb8c9e80cf4ec24d27204713702629a11474ceff2a6033b5301aa6981d994bcd7825a49552b0800940142498cb6a4a665922006090803f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8586 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8587 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x16422bcb14a6158235c2bdd6ed5deb1e87cae743d3ceab049d55824caac12565688a22b04ab55794feabca70551df3aa71ab9500752a7996c5346fba1ef0154a065aa400d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8588 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0x19928b0cc99124782fab2e4825942938c9a744640983b15673d7e8d68c709bd63469e3157c8189a998c3f5c161054bae74ff95deb18bf4648604b71b025b85812dc4c1505760a83e3024ac57e8bc499dd3f5f7270af7d751789b24bb03b45b0167ad80f4975091aa799635ce9ce21ef011718dc2b7008d5b01e3ad40d8569027ab380cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8589 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8590 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0xcfa7f450ce50b8a2c49c1bf38e1b9a2706fcfb7f415dbfa0b8dfd0506f25a736374fdbaa9a2db83b46e449336e0911b5011eda807a6d4048346354db1bfcad18ced6b48a3b678a4da31ab0d8dfe65e26bc3463421ad2294d7494c6b48a23541149a31aa0d4c02868c6aeb4e49a1a597ced18d3e680cceb3e66799d0004cd8001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8591 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (25, 0xa1b24c50ced1a8a5dcdd5c20aa190d65145bc286355dd5c208e972146dc09eba211b9390236e7013b4d08a42677e4d3019dc980d544c0ecd398dd4dcb3400e4852d4a00a1b4069e5c70062e38030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8592 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8593 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (75, 0x260c7d9309d38e5a90672e5a638a2badc511ba470aeb714588bec5e91f59b7efacdb777ece6bbf6bc9642088c68d0177ecf2bbf67a5dfb39ef946b47c2cc8092f4a9f0b31ed8db847beeb0b636e15789b0cf6845c5b019dbb50095718d56f5845968c86b3d22de1dd2088f489d468c871bd22ddde6137af280ae6d4047346355d8ab3cad18d0178c8a4bbf7c9de1188ad6914977ef9435a450ddd22fad18d5c77ef9034634f1dd22bcd18d546c6fc9b4633b9ad2290d9e29068c6acb637e51789afcd18d0b6b48a5bb16655ad228cd5045168c6a93b500b9a31abce5bc116c6fc83463519d8a252eb4949)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8594 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8595 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8596 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (18, 0x1647508b14a6081ad4340b3d1a03a71f02cf4580e9c6c031801ffa7d4fec60555e395aaf1c9dfb77ceb14a6d7e41b829e66614d1bf287bc03)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8597 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x16422fab14a6281ad413f7dbb990eb7687caeb43d3d0c1f178e0d2f130519155688a32b4e68557a080bc4d947eddf62c529b9500758a799755346fc21ef01df90809048363)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8598 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x2107d30ffd5417f63944031805ffa7d6fec606)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8599 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (70, 0x233b3d323178890e6c7c8bd8ee33d98321cd8788fadec83c8523feb8d1e49c98eb27347593b98ab3d2f1914362af94471de7236ede7104ae85cea6641fd7050f95d087a79e8d64e4c1a5e214f321d19df285688a1c67bbe55a73411872145f72732fdd8ed789b1ea803a68b82b829e65bd73a7ba87bc068b31d8ad415662b074d1583a762b660bc6e6818addf31354cc8a3ae0c409e7a20780d1353dd8971d8c2b4fde23eb0b103c0187a9c74392cc21a321d0d196f868cc6431d7197dc9dd0b75bd5e26c3aa00e9d1b0ab2a7998c8569c721ef005a59661090552)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0214
