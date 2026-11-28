module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2526

private def images : List Nat := [
  0x61011552c233a69652d15101371848200d440950732d39204f552e0341a501191a28567191261011a2ac233a691009571a0c52257200537199042a97359cb942a0231233080fa2150232d33da747c5434b0803c6747d9434b0803da327d1434b08030055b3892429911180da4a0a23ae90289165a82449e73080f92150232973005583892429963080d8490e22a971180d44a0a23ad51180d9220a23ad501853b31c4442ab30053b3890429941180bac1c8232d33080dac10e22a5750092408d663a1533a0810096ab15334a04009175d1af34a04009175b68f100d7a289283989018577424a451a5342e4009155c9af342e4009155b64f5205165a80349e5142e4019d26d569142e4019d26aea903ac811a0c9d56533262011554c6cf5204fb5240341a5a0092408ca63a17351a0122cb2be3305a8c22a2893ce304a861220a7dda5349a01228b2bef1052c61224a8bda505a2233aac4cd6533ac810090ab15334ae4009105d1af30055b4088531d384ae201a8e4ada5ac1cbbc8cc2004834ae4009105b68f1d6775a5c78b080059ca23266855235090c200d4941d71da354cd877a880b56602393138d6d03a16511869552381009ab98612ad381a4c20056a214f011558398245a67100d64289283995028923090e65a91848cb75a80121a5008cc22910952cf0114e30916a4a0d3005794088531d58da6d2bd07aa840041c811a44656eb51013b31c2342a95090e200d6a4a0d50094408cc74257ade6b1a5c78b080b41cbac8cc20048100d7a28888399351011a598233a690285371186452d1bca8b6c0cf4080400957819046524fb204f55240341a5b090c200d4941cb0204f55240341a5b9011a298233a6905ea2341b34acaf04ea46453758cef15a20232af3cd2b05e44552286bce305ea234173495afa1011b298233a69b8092408ca63a1501011a298233a69008d45110c74257100d79209073154341cb95aa023123819c8100969b1541180d942ca23aa9b328971012508d06008e3091454a1771a04009155b6570288fa4ae2441a73005361150452cf02891652e2449e79b2d151015718481180d442ca23a93300516114e44a9760090309165524f0185363ac4442ab01851a32c443a6b100d24114e65a9110090419ca652d3100d25118875a9151011a32c233a69a594f9204c200d0b2a9161012408cea4aef6a04b81804a32d15101371848a204f54ae0341a5b80903090c5524fb90115328233a698aad361014408cea1011532c233a69b00903090c5524f010115328233a6902a9161012408ce1416033aed2a6b38b2d451013718480329151013718481009371988552d1,
  0x1468c300967215201150408d4b31d38204dada60339658204da4ae0339658204d95aa0339655100f952c233229]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 5 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x130a68130a66130a6912c67f1145b2104d070fbe940e29380e29370d30250ca1860ca1850bad2a0bad290a2fc1092cde082abf0731be062f7f0731bd062f8005029504025c03115c02a4ae02a4970181ac008787008785008784)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (48, 0x1b9a0a1e13f722bebb1b9a081e13f50e297f21213921219c1c85d41c85d31ba9361b9a16161c6a1a89bf20daab1f67560e29111b9a14161c681a89be0e29700e297c1b9a071e13f919ae571da2c41c85e619a1c71b9a13161c6b1a89c219a1e619a1de179264161c5e18d355179262161c5c0e297b179261161c5f0ca18f1509b61509b41509b51405f71405f61405f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x248df8248df9230df6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (93, 0x425d9d415da6406d003fdd8f3655cb3655ca3655cd3655cc425d9e415da7406d063fdd8e3e0a203e0a233e0a263df25b344d7d38dde33cf8243bd6133a5d82395dfa395d2038c4a13655d4344d773655d33655d73655d03655d23655d53655d138c4a332ed3b344d7f38dde432ed3c3bd5e53a5d83395dfb395d2138c4a2248a73248a75248a74344e333553a0344e0633d4c13777af3154c1344e2f35539e344e0333d4bf3655d63154c0344e34355399344e0733d4be32ed393154be30aefe30aefd2f2eab30aea62f2eac2733fc2f2f092733fa2f2f0a2e82b02e82af2890462733fb2f2f0b2e82b12d4d272cbd3426cd2f2b47072ab6a3274f4b26cd2c274f4929c8052503cb2503ca289045274f4a26cd2b2503cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x59afd959afc459afc3529f0957becc58ce1f274e20274e2356b2be569db6274e2257c21f569db3274e1e531db655170a54bad2274e21274e1f5332be529f11513ebc38dced45e68d3a6d473a5ced4a1d93494e9e494d3e4931f8492f8d50b6784d55e34d55e64d55e54d55e44a1d69494e9f494d3f4931f9492f8e4ff1bf344f2738dd824ef8244656133a5de3344ed838de6145ed483a5e6144ed0043dda6395e49395d683944cf4d5608344f234d560c4d56094d56124d560e344ed44d560d4d56134d560f4d560a4d56104d560b4d56113944d04cb57438dcee45e6684b6d3e3a5cee4a1c33494ea8494d49493205482ef747ed3a344f2838dd8347ed3c4655e53a5de4344ed938de6245ed473a5e6244ed0643dda7395e4a395d693944d1),
      (92, 0x4932b14932af4932b0653eba59cd3e59ce9e59cee449325564b67b59cd3d59ce9d59cee349325662581c5edd205eddfa5edcd65edd685ede49615d8f5eddbe3944764d56144d561a4d56164d56154d561b4d56174d56184d561939447863b60859cd4959cea859ceed49326162581b5edd215eddfb5edcd75edd695ede4a615d8e5eddc139447a59b2af59b2ae59adab59b1f859b25560a68459b1f759b2543432a63a44a134323d5ec4cf5ec4763432a13a44a03432375ec4ce5ec47559b2b15fa5ed59b20559b2613432a73a44a234323e5ec4d15ec47a5a181159af8d5d2cb45c2ef75b9d935b9b275b9c3359afcd492fc459afce59afd4492fc3569cc959afd259afd3569cbd59afd1531cc95514dc5a29dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (69, 0x77bebc22beba492dab77beb022beaf492dac72c02f66cd7d76725b66ced871dd9d395cd6708a2066b23d72c02666cd854d560566cedd4d56064d5607708a1f66b24275b57474b60873a5ed72c02d66cd7f47ed3b66ced971dd9e395cd7708a2666b23e6d402f66cf276f71bf6cd81c66b2a66ec02766cf2a3655cf3655ce66b2aa6d402d66cf2832ed3a6cd81b66b2a7673beb66ce066bd3a069bbe666ce096bd39d673bee66ce076bd3996a0a736a0a726a0a746a0df8673bec6a0df769bbe7688df6673bf066ce3366ce3666ce34)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (92, 0x828b2e828b2f828b308187ab8187ac828b29828b2a828b2b8187a58187a68187a78386717c8fe27c8fe37c8fe47c907e7c907f7c9080800a9d8009da7f0ed97f0ec27c8fdd7c8fde7c8fdf7c90797c907a7c907b800a988009d57f0ed77f0ec07f0ee880092a828b42828b43828b448187c88187c97c8fef7c8ff07c8ff17c908b7c908c7c908d800a9e8009db7f0ed87f0ec17cb1387cb1397cb13a7f2d097f2cfc7cb1337cb1347cb1357f2d077f2cfb7f2d177cb14f7cb1507cb1517f2d087e98437d4e3a7bc6fe7d4e397cae757cae76792a747cae717cae727927f37cae947cae95792a737bd0407a4d947a4dc5791a797bc72b7bc7277a4dc479199d7bd0aa7a4d957a4dc6791a78789975789998789974)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 8 254 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x8187aa8187a4800a367f0ecc800a1e7f0ec78187c7800a3a7f0eca848a36848a6a848a3a83872a8387008386ff83867283867080078d800789800b188008e8800af2800b138008e2800aec83869d80078e800b198008e9800af3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x85859d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 7 110 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2526
