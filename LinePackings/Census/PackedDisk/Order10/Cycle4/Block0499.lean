module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0499

private def images : List Nat := [
  0x7100c826671ad84049c989c6b3498e009055445252006795b1700869410d58c507200451d931008854a0d79c0e3300458d31800867490d58c0e6180241551000867410d58c5043806695733081072e4d2a4061388c9ad310205022a4d3bc440290f944ed10088541d369c002198e44163700866411258c8a9018e341230094623a0d9a4041199372d310104853e4d3c5424400461dd30008a121e76c5c0230d048d7282880930ce48d2d58e703b880010c26494f8a48054046625d303d238b0ea2000958e2e3b08064880838cb48df269e291ac807c5239b0ea201cc3400458d3320142638d09a40048dec3a880120069360b2bc041195164d2f40a0e019a55cd4c2024e341234c5639b8ec200403388882db34cd638b8ec201f369e291ac800090e019a55c40f69e291ac8001142638d09a440228d043db31008833a0d5cc001188c72d3154080930ce48e2d79e691ac800004822a0d3bd401208c93cf162880938d048c0a2020c33923010c2731528a62f48e6c3a8807c5a79a46b2000069de91ac800104a339914cc002014c339232300a9450f38c0221a137256d20150121e76cc80638d048d7212a48019e56c40453046726133326e00905544046184882e4f6100e9a60b19c937018a1222771a0c011634cc024280461dd10100e6260b19e00238d248d6d619d3011634c5c40418992c67031c02284889c4032152695f110088849e76ac402221379dab1220e019a55cccc201d044963041c430953434067300458d3103142240cf9a4405188e836690104e64e0b49cc08088c53e6910106231cb9c480608d043e6b2020a1198974d4262006895f32014c119c984c04131d389d2b201861220b93c04609c644a0b300901224b6bdc66400241553100ca2324f8a4047098a44a27100883424f6ac403208a935f100904339919ac003088c53e290198e009055440252006795b100142238cd8a5424480461dd123a006284899c803304a9a62f5090c011c784c806284889df301a04129899bd027400451d9300944341c99b4404194474d91611c09a84889c024120664dcb201cc309514488c5024e34123231c09a84889c047018a12227010cc12a698bc045018e34123,
  0xc0111cc8a66b0184c22a297cc040284879db10288c119c984c4602152695f10184c22a698bc4604112595af500829220d79c023118a93e2951012122277b4040284889ded100c88494f694041194c9a62f00004121e76ac06209c89360b301c222a4d8a4404188c9ae2f0104c549c989c4802a1261de50104a649e78a4045098684dc93008e1220b934c01388c82e69011825221379c403208a8364f1008833a0d9ac003104a8a5ed12140819d36944a6010684de501844732299ac067104a9a62d2014261a13724806094884de7008c462a137a404128cc93e2900002019a55a404119919ad2f0104853e6d3c4045091074da7300446464f4ac403111093dab50082441d369c062091093dab010c254a0d7a402219d38a56d0114233a0d9a402311528a5ed0008233a0d5a40001daa2a040000034acad300000080451d893004e84d89594002091072da7008c454a0d7a480508ce8366910088619d35c48a8024c339232004a3324f4c404619d04496361013545233bc0460952441e72004c33a514acc20220d93cab1180e82e692b406139935953181140930ce48db179e691ac80339900090554c024188c72e7193da78a46b200046284889df3121d00114764d8e34c0458d3100906511d36452b68e703b880100c48490f6ac4021952435f11008644a0b6bc4e44c06695718a5639b8ec200c01120e64d2b3004474d914ac023208a935f110086629127c4402194884daf30082741126ae2f69e691ac8001140830ce48c02020cd83cab100c4741126ac4021952441af61140938d048c402191074d6d02890121e76cc0c238d048d72349cc011634c580219d044963100ca449917958404dc989c6b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19960 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (10, 0x20a4e83dd34013c060d30d014e9c021b7f03ba7005cca005500803335)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19961 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19962 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (58, 0x6ab5b8fcfb71f9f7240b31c7e59c0fcb3e2554a64ca8948c6218eea012554aa49aeb88c86f911c5721928c355b58812e90fc2e71ed49c3b780c7b5258edc8003ba661cbcd0715270de4031bc7dc355a300ee9b0cea2518d4a62d310c5ca5709347e16980e2b43a40199a0a743413e53824c94445a120543a303ba1a180b684303606e5d20c05ce1f91d839820060b380dd98e182cf82d1f70547ce0a8f7a086df02a3df84eb75)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19963 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19964 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19965 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x1583a32a60805291d8a194e13ad0e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19966 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x1cd67e39acfa6e7434ed0361d42da373a6671bcd0dce9a1b9d6439dd447171f0dce9b1b9d38373ace6e7598c4b3f18967d352dac6591d83f2401b5b662a6066659200c123b1a96b70b480669c944cd994196475312cd8609238271cd97f2ff2ea93a5d5220b461a160bd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19967 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19968 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 7 94 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0xd4b46060fb70c1f727f6dfcd4b398547af0a8f627f6e1030dbb861b783e97c27a2518f2e9c1e5d37)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19969 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19970 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (45, 0x2cd496570f60ae1ef9604efab02e94b0222ae1f35581742aa0644705b6a559e54ab3baa41665340d68e0b7d4ab3c09f28a4661e8a2c5e94394ca631e44f3c909c71811c16e2682924c64848e0bb12c08b2385654aad9c955b5d229ba2382f048a6d893c675229b7a382ed4661ec8b71a9101d6029d3543ad1a85c2d106e2f203094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19971 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0xd56a61f9f683f2cc18ee3310c945440744c504407e170a203a45540ccba0e9d4ab3a2e83a850e522c2c4793cf222e83a950e52427ca6849927b0337f5540ca150e85741d0af80eb5eacec180b5c301722e83a30c1674aa81b42a3e62e83a50a8f78b85b29101d7029d3643ad1885c2cd6cf23ad3095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19972 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19973 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (55, 0x150e792c0869e81150c0ac8183ee02a3d7350c3d3d1282d330d12c08934cc3c39ad1c8e0b517ab3e32810c3a85a8bd5a397ab47a9a0734705a6bd5a18c4b3b2382d75eacfebd59ed741cf34529a5340d8cd74351c16d2f567d5eacfccec6ccc4b3529a07466ba188e0b617ab43a330f34705c2ca0440ac1d12382e04705c89604551c2b22556cd312d34c897491c173a556d6286536c8975d1c172a330f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19974 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19975 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19976 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x740fa4e440adcc291b91481730a4ce451f5c6448b80bda7017c6da68edb4d4f37ef066e6624da68e9b0dc335a3e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19977 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0x740750e4700a04a584094aa80b97aff93a202e5f361b857fca68fd70fdf6b4b3e12a27b3462f50eb9ea3ebbba3ee774806f3be25e19503ba3ed6c370ed68f99db9513ab31b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19978 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19979 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x2144a1c25d34823537065a5208f01c11a9f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19980 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xa1127f0a252290a1bd2149d871f752352968e29ed1053ca11291415b961c598438fb48cad4d212bfa1c597c84abd9fad930e2cba32b5b438fb23a965d195b2678669cb6b8887165b2b463e32b654ed69d9c1663195aea1c7d9cdc7bb8716750e3ee268b4ec38b3199286f30b31e1c59f438b388cad6f0e3ee61c7dbc5b1b350e536c0c9454394e2872a09706f32d8f121c59e438b33958b9400c8d981927a8729a50e53ea1ca880191aa872a187167f0e3eee503d9c9929b92a9aee42849c8509b90eb7908a9f232bcdc875b48453771918ee3231a1c5a2c38fbf8fd75f0e2d023a819c6aa1d8716930e2d1232b5c438fc2871f7d16c6d14394eb0325050e53d14c99224156c45a4587168d0e2d061a14e803238),
      (2, 0x24c94d4ed69a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19981 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19982 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 5, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0xaa128354251aa84a1a95694aa128b5425094ab4aa992a252ad2c9a277534566d5888eaa128f542512a64c6872b9ca854034d6aea9ce60539cbea6b56d4b422a965f352cbe4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19983 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19984 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19985 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19986 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 3, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x57d47faee22b5b031ab0157d60af5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19987 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 2, 0, 1, 0, 0, 0, 3, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x58708c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19988 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x2c984758f08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19989 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0xb8345c7f6deeded175b49cc3cbacb6a2be0dceb2da09c82c17db580afab0583d9b115)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19990 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x5e42bebc854b790abeee4e451c542b363a174031ae657c5ccb07b5054b5dc741c8a3fdccaf5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19991 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x2f84e65ecbed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19992 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 2, 0, 1, 0, 0, 0, 3, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19993 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19994 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 2, 0, 1, 0, 0, 0, 3, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19995 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19996 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0xc1814d812bd702157dfb08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19997 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x1a869147e5a08fcb46d117bda7691f484ca688be4d026de3f0bb73e5eee7cbe3ce17bb9b68eb30d23e5cbdeca932992265721a3863d36f0c05db8db434305a0e2da450c168d8868eb0c5f1e14be4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19998 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x38a4eff08097e061edb771837e16e57d47cdbb8bbbd8f7f7413dee4526afa8fbb7717b6a14ec0a3e1d9370db0c8e36199beb8537d615e63f0ba358156eab094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19999 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0499
