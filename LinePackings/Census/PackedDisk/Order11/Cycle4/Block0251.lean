module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0251

private def images : List Nat := [
  0xe3494400a086d5609d1c6111106ac53ab8c041191582b371844441a002e6e30888836209d1861110e580535b8c04119188ab261808229e2880cc9552f512628d1860208a780519b0c04114f1228c3009253e3092880122ad3bcd0510024564d7c2ac200ce92c6912a6e300946452a1468c2010674d429c584020ceac2a4009126bcea8a404652635b8c6649020128a8bc04ace061290f68093a38c25220d012b37184a441a6641020124a7d62f01153a9da8145e022a553b502012717184a436a2449860120a7d4049c5861290ea89126180472a15012346184a43a62a45860110a93c48a30803397388095920467416d1228c200d072e60256081198e9ac48a2880339938890c200ceaae711214401993a45e2545c40190dacd23935758388031011a299372467201f2a2a2c48cf33a9f1a3124008ce8204023152aca0a20048a34ef201358398a99c640266e6515138dd59a5840184a89009941cc554e3201307328a99c6c3204022a748bd938d144018487998a20048742b2940801228d79d4cac66a200c243c4a9c080321edacd20232913bd4212a6e200c8836b27b0f1a2902010489b8c022994889516100643ab36523351006121e024d861220eaae54200487b4f155620232691adc6a440474d235b4cca204022a713bc4aac0c0231c99890c200ceacd710526c22a2f38d20938c24428d2ac14408ce9c5656c660232a91adc603a6a232b048ce66204022a748bcd020048936af528536100683aa913944019934c682a2880332297c8d020048935f45094e3008c8a6753340254aaf8a480988d0ab5657a24c4080455227799881008a9c5f460aae200d282d2c9808eaa46b818ce9284023131a81558184893cad95480121ed3c54688804551ed92012200487b4f150a86011517a66c3340244aaf8a8808808c9a46b7184861804551f19894e3008ca453334144009126be948808c9a46b718ce9204023151a8a0c200ceaad3314c80332297d142430c022a547c4cc408045468f90a04019d55cd2c33944009109368272880332b34c448ab8c022991981881008a9c4ef012b0309127b560255c6122506ac55200ce9ad316320400912abceaa01b2408ce82cb414d8401a0e5a4d31008aa45ed45053710068356900a6e200d06ad22a180464e295b8029b080341cb48aa4019934c5ea12c06756698b08291804551f14b01020048935e750a0601152abd2c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10040 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (30, 0x1e13191c111f1c11261c1128174d2d1a3fba123ef8143f30143f31143f32123a1f143f4a143f4b19350c143f59174d99143f58122c52061b091049340e04a20d1b3b0a04360a043c08125b061b080619da050d54030349010a23)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10041 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10042 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (62, 0x5e0dd15c0a355b2c2a5939e01a5fcc1a3fbc123f01145f77145f780d3f59123a24575668554ac6523171145f915044234e77aa145f90372c58305f91355f904d77aa122c582319e04a5668484ac6473171061b104428ec43031d410bd6061b0f3f4b1a3d061c0d1b443b125d395fcc393fbc231b0e373f01373a24303f59355f78355f770a0618324b1a301b44231b0f0a061c2e0b9608125d061b0e0619e0050dd12d0b962a2c2a2839e02728ec240bd6231b1020031d010a35)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10043 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10044 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (51, 0x503366355f8e6060584a5667355f83355f824731727b3409795f7b355f7e395e9f373efd355f76355f75795f6c355f6f776932776933324b1977693160606c6060762a2c257431457371292728e47058f460606f395a7d355f8f355f84304387301d112411756040a76f322e60409c6c2b906b393b6967f4661eb96060a46041036060916040e46060a06040f56431986335216060a36040f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10045 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] 6 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (6, 0x3b15c62d0fb47c0aec7c0af0606080606081)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10046 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10047 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (57, 0xac68a4aa7ba9235813a84cfc473170a629ec9f78b29d62a58a7aa688850b805965a57f1b235965a227e4805957a580df235a9ba22729a133cb9f78b19d62a38671ce9b8505997a4b97672e8671d0888239805963888238235a9c32292e94319093318493319091281b8f36fd8d308e8671d18d308f8059648d340a8d340f322af48a7aa58885038671c28885028671c48882368671c57f3084805954847f9683599a8059557f31797f317b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10048 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (11, 0xa81ca42338311e2e75b01b01a239171c2bac1c2bb4323995ae0b0c1c2bb6703a05)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10049 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] 8 190 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (23, 0xba171cba261bb9432ab91cadb211e6b21031b96299b943a1b91d30b643bdb61d50b210b5b2124c8f36feb61d59b21102b50e93b51131b51132b51133b51243b20ef1b20f1a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10050 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 3, 3, 3, 1, 1, 0] 7 6 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (2, 0xbd0b6fbd0b86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10051 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 3, 3, 3, 1, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10052 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 4, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10053 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 1, 4, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10054 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 1, 4, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10055 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 4, 0, 3, 3, 3, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10056 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 0, 3, 3, 3, 1, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10057 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10058 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 3, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10059 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 5, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (3, 0xc10a70c10a73be0a87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10060 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (6, 0xc50f55c50f56c50f5ac20b93c20b94be0a7c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10061 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 5, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10062 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 5, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (1, 0xc60cdc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10063 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 5, 0, 3, 3, 3, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (10, 0xcc2717ca2c41c82910c82917c82227c8222bc821f0c820b7c820c1c82074)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10064 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 0, 3, 3, 3, 1, 1, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10065 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 5, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10066 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 2, 0, 5, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10067 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 0, 5, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10068 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 5, 0, 3, 3, 3, 1, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10069 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 0, 3, 3, 3, 1, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (5, 0xd21345ce126dce126ed00fa1ce1272)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10070 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 0, 3, 3, 3, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (22, 0xd42dc6e530a1d75fa5d75fa6d75fa3da669bda66a2d42e9d743169dc5a5fe32f11e05f2fd75fa2df6075dc5a74d75fa4da66ccd93502d75847d75845d42935d42afc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10071 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 3, 3, 3, 1, 1, 0] 4 2 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (2, 0xe7159bc20b99)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10072 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 5, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10073 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 5, 0, 3, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10074 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 0, 3, 3, 3, 1, 1, 0] 4 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10075 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 5, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10076 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 5, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10077 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 0, 3, 3, 3, 1, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10078 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 0, 3, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10079 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 6, 5, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (34, 0xc50997c50ed6c50ed7c50edcfd251cc82d97c82266c820e9f91b74f91b11f91a95f91b63f91b54f91b08f20af9f91a9ff20afafa1a8ef91b0ef91b1ff91b32f20afbec0aa1f61a4bf40157f20a41f10164f10168eb0ba1ef0aa0ec090beb0af1e9003c010a24)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0251
