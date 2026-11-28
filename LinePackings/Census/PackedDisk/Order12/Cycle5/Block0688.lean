module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0688

private def images : List Nat := [
  0x855237de476a880bc880542a663d23121d4200d15b2569288085aa663d2301152408d57b237a3d239c6c76a88093d238de876a88083d23a5e476a880a288084ae663d231221651014719920115282054619d60115482056619d33d5ed8de455a0408008a408d27b2971d5e985a455b0c03204084a84559ed90910200d76b9759008a408d47b237130c075a8454a29130c08da84549e931002a314884aefa3d2395e076a8808bd23a5e476a880abd2395a076a88082880ada4663d235c523acec77b08082880bca8663d235c5239de877b08003d238d6476a880100cc82094929f753080952c6745239c5235d6c77b0809288085a8663d230288084a8663d230308054a86745233004873092a2ad1adde76ce034a8800008a408d47b233110068214ca4aef100cc7209492a1711804b398a9522930804b390a942ad100cc82096a2a4fa890e200d15b2575008c408d68ba75331d4100934aa376dde7856434a880619d4200535a2166d5e785a434a88050910200d56ba7730048b3092a29f13004873094b2a33619d6200535a2158008a408d47b2d350910200d76bab38090e200d35b2976008a7185492217a19d6200515a1b3819d640814611521d1e985e455b0c032040bc244551ed1d2297de455b0c03204074244552ed5091261016819d5320409d9c4542ad130c09bac45522932040aba0454aeda808a82052619d69008a82054619d61ba69bd18b818046d1e785e434a880859c65ce80231235091261016819d47891251016819947808a9205661a15b808a82054619d3628808da82449e79008a82056619d55008c9205671a15909105101671994]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27520 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (89, 0x58c370c17a218307c5461c0991c40515f60a25103877a8287980010e2001b3c003ae000aca00156c2291641449e018eb01148c20a24f83877a00079f0010c4001b2c0043a800acd001572267a903873400086f001590227e3038717089f9b0e1cce00218014593028a2505171a1830783060e80075f0b18ae163158243c0860bd00c179e001b4c2c6ab058cf60b1aaa1633d0245748488d20728800a2c9c1457e02894505171c0a28980c788048ae80911a00a1e64243bf8008720010e0001b400036700075d001596001d6c00564800ab700156a06b4641ca2982893d031dd60a287c0c76403943f05127e0a28800c7890007a0000f3c00218c004308006cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27521 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27522 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27523 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (53, 0xb8ae51711962e1de8004398006d1000ebc002b300055c14858c2638f02e2b805c463018ef01715c22e231c5c3bb8b8778000f42002190943360006cd000eb44a19b400557000ac722380e2e2b905c465100f59170ef20021780036480075900158c002ab468c878d144b1715c42e2320807900e86ed1e2412346448742fa8d145817160c2e2c085c5818b8b05190e942e2c105c5718b88c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27524 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27525 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 5, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (63, 0x7e46bcd42dfa38d89300b569016310c8d29f91a1350b8078363cc02d39716552e2cba5a7990a8fca1f9e72471b1c6016cd04f35238d87300b548246bcfcf35238d91300b648860e4b8b01219e8d4123427e7a0cf06cc9d94ea2e2bf6227e20e4e6d171601113f2a227e1c44fca089f93350ba86a174cd42eb03962237234a6e7a341cb011a85c1321b2c6a1754c86d01805a8300b4c0e57b4b8b30971619072cdc0e58781cb3003965d2d3cca0e584ca8fca839601)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27526 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 5, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (61, 0x3905b3720b64c43639a82ea310d916a0bace416adc82d53a058c621b12d416fd886c3b505d3720b4ae41699c82d43905a7700b12d83655b82dab60da06c1b2cd41755a82e0b40d8f6a0b80d0366598023310e265e0c82c81aad8870f300dea5e0c84bc1745700242d009d2e2cc0547e1d64b0b171613573ccaae79901caf417166e072c320e59841cb2a951f88072bf6aa0121483aaa805974c244c5c59a01cb170396684f0eaa9e18cd30913a50619)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27527 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27528 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 5, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x431839850b6a643654c02d2c185892e2bd04c585a00e6d3e86427d0ba2fc37a91c70f1715ed2229d4fa19051c7133d86ab77244cf2165ddc9138e8619)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27529 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x290633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27530 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27531 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (28, 0x700b392e167a682c5b8058b980b3d2e167dc02c54c059f980c612e18ba602da4c062e970c612818ea482d64905ad900b1d161c9e2c39f4705d28c0d85181cea382df4587428c0d83181ce62c3a6448b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27532 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27533 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 0, 3, 4, 3, 1, 0] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x13c1676782c6ce059d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27534 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 4, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27535 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27536 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27537 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27538 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27539 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27540 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27541 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27542 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27543 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27544 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27545 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27546 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27547 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27548 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27549 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27550 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27551 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27552 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27553 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27554 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27555 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27556 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27557 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27558 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27559 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0688
