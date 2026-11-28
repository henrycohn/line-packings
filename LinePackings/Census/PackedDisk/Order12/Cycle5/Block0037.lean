module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0037

private def images : List Nat := [
  0x1dd337c68c3008aa01847184885a6b13016819d49a4ab981847184885eab701848184895eabb0184718488566b00184718488566ba9db07de481008a9021722a8f38d2c756066100255a6981aae1008c4ceca5b46985eb37100681af2200486be8a40a92200d06aeee83a466100255aa93021250914695f6010469d9d0ab56950acc91804826af01046aba12bb56900886bca0eaa56d2280c8d2ce9a467201cc4095699e3471aac1008a9c6c879db28de881008a010d0abad26ac6958db79a6b03008e010d2742d46ac6989df44ceca1008c20154732d138d3358db54ced03008e010d063ad2aac69639428100695ea9651427100685a691011271a1769575010ce9d990aac69010d0ab1d2bac69010ce9b2d0aac697ac69936f5810066ac6985eb37100689db2b3e881008a88d779a6ae3008c79db0a5e481008a78d3195e8c3008abac69756716100648d778ceae3008c48d758cece3008c88d337de8c3008ab8d317d64c3008a05e44618487522b00d758a66e3008c1228a3008c8cece3008e942d548d6d33ab0200486de4a12250200ce5d6cc552426100675a299a471652ef51006aac6975a716100675a066100255269100d0a2257595af3008ea4a1748d6d009146115679e33032847184885e6b9ac69756f161006039848184895eab91a14200486beca9a47165eaf510064ac73756f1610069a471656ef5100602c6975671610060090ab388c89e75b100c8aa8e9a4671228a8180474eedaac69836f3710060398491848a46eb6ac6993ef5810060118e408d0aaef2018449d9cca452baa47372ef161006008c4bd14c9a62f01844ac1ccb4d2b5100c8d2ce9a4676100e9aad0aa467bac69836b3710060008e91a1548d6db9db28be881008aa8d778a66e3008ca8db74ae703008e2500c8aace9a46779db49c6c81008a502967119138d330404a71194bcce97027511a17595a81aef04d5c60119333a6c1008a8de8879d33a46cc2004a58d336d6ce200d003ab711a0b2b648052ef22a271a66c33aac1008a9c6c81d6ce5a60401a4d731428100695ea9b3142710068566903af52326919e2a122ca3008c8ceae651427100685e69]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0xd9c70067d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (9, 0x6344f0ae9e611ce28239c5821da206cf7a08c928033e70067cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (10, 0x668a50b215d15c9602b92bc4a9d08953b61168662279883ce1a879d95)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (12, 0x2238d650877888e3413a97c2238d44b9d5888e348dc85420843c3ef58c779af8dc856)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 7, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (65, 0x310bc86948d2c42f2982821b32e70648b1ac42f25828212fe3ec5d38f2603160c062d2ddcfd3018aab2a4d12862f2a4fb74a18c294317d58399aa4fb8521dcc94318945c74a70d5f4ca2429945d532895a50c604807b0603570c06af23c02e301a78817c80c06a3165f902e2286817ca0b88a3180d57301a025c452510622a1d9e540be4e7c4524c06ac980d0b2e2296597e50f31481dcd7e3992926c4578ce8949b117d301aa468f044cecca980d543019dc5c4520b2fc9958451)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0x1b577535d99b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (58, 0x1ea8130b215e7aa04af54091827fb304ff711686822798c3ce1a079d940c68a10d8a3e12fa1425f7b043b41097d741192435d4b76bbe2d046341ea81f40ce257e23c82c857df439e08beac7aa07af540f182803310c176948d4c43065e67a7333132648b1cc43061de698bbce90779974ea1d69d4563b9873a700b3ac1401db5453a50d4a549f98943535286a5ab0737549f9aa43ba1286a72651284ca2fa4f2d41286a63783ab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (18, 0x291a26903ecaa275a3414f6e7ed6f4e61209ae1fd323d325e9624a53d692e713219eee2a9f24445ff8e9d0719181a2a9f5c44601)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 9 510 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (60, 0xa835e748d14481a3a9034732068e944877e890ee5121dda835f135ac8131bab4d6b219ad645506bd2f36e92637429adbb935b775dd8703bb1e1995ac498db52ff1f94be76aa835d779ac5131b8ddd6f6dbade6a98da617f1f6c867c1a8367b506cdae557a541b3fa836756db30ea0d9a541b0ab5de8898dc42cf66647312da83b775076b6c348bd41dbda83b6161900ea0ed1d41d9cafe70d507696a0ecfd67209ab3ad550766aa0eb7536ccf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 9 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x446fff08f59e09f1b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x640c3bce0e299030eb2061e6886cace0e2d9030f73838ae68c08ca157b9031031838e640c3eca159d942af3283b0640c41c8187f8c1c771838be2005c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0037
