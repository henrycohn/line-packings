module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1757

private def images : List Nat := [
  0x809c602ea8232d398af0436a0229e75440462057ab8d255004620579b8d07188014d904515695848810155b8ccbbd52a80876c1027190205a0c22a557020612ea444aed601c614ec4442ab7098604ec822a917098605a8822a51898801598e4495499902059cc22a155544881013b38cc53c4891015b40ccb50489100d5c0ce55048910176c0ce6ca8813ec601151120803595075593755840266612ad15440462055bb8d2a3c48910175c0cc3384025e0c5511255004620569b8d055184046c233a69120c025e0a64dd574cd0b90156a04a5580462053ab8d095c48810155b8cc64d44046c61228f0122a9d9f548ced8a80462055bb8d27d048910175c0ccb280462053ab8d0009c6856f269569a4848810175b8cc00a8893ef0595a7bc848810155b8cc83804648d5b2848854d2b900d7a04a626d3880877d14272595980878d9429b1c4026a2342eb058d27a84d2c5148a98404ee233aa905617688cb2be488a98404ec233aa95484881017ab8ccb39840266612a9174184026a612ad3a2984046e233a69a2a4813ee0341a5a2984046c233a690304672895bc1120304672896ac1120280462053ab8d004848810155b8cca3144046e61224f9368813ec601151bb64813e86011515440462055b38d2a3c489100bbc0cc120c025e4c7560b48dd7855923008a2026a8d98f38d3548dd5859923008a2018a8da6f38d355480462054b38d09aece346820118974195480879d94293e8a146c601189010c2459cd92e15120c02524c75e0b010c2431d492e17bc8488100bab8cc950488100bbb8cca5d91480877c9429280462054b38d09284881015b38cca48488100bbb8cc1020672257595b40280462053a38d065a91480877c9421020674915595b775993480878d1420104a938d7ab510b2e8e346420118915c803490e651515300472055bc0d2754d0b900d9204a64dd5480835de065484881015b38cca280462053b38d0550489100dbc0ce34002459d2a288c1200684955b388c646d3480835d5c65500462053b38d05300472055b40d2ab6d032e62011c90104a940d4bbd0d0304672895b4112010c245dd49360b95c488100bab8cc048488100bab8cc]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70280 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x51564a9f08813517a8abb04498a749314ed2629e20c3fd4b4e129315886898c0abaff0f93388d7dc055d8287cb2844c6221f2f743e56aa12b224187fc1ea8e03d3c18abb030f964e179d203e5ee1f330f0f546e045654f0ad09d18093a3010684bd07e7191916532c8bb4514eb8a29da1c45c13425e064594868a469ba7243425c63450a0dd3918fce351950ec344f9cdd3649ba7273425e26459446543d06dab80bce9e62cd406543c8952ab0bce980e2418bc1171645d32c8baa569514a29d7934655258a661f2f248861e910c3c11c9be43b3107792c8fcda31f9b6c2393b47792d0d139d1950021b6a9c59e7a0abb2612a3f223932c3e4fb87c99e0db32c179ae02f35f0451f807116c08c91c08ad2800114),
      (13, 0x7cb470f51f897250c6898b8abb010f933a8d7dc83e56b2ac2230f4f08a70fd83d3c10abb02)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70281 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70282 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x165b77acb6bb563a4cac74ad58e982b1d32)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70283 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70284 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (67, 0x7856aa3d4d4c515048c6565145cc0c8c08c49b4e862707013191fae39bf5c741f9a6ef9bf6a1366f3e6fd983ad4af0db01d1b65ba36c7746d8a3f34f2026c8bf5d667cdfacf783f1e1b543a36b077b59ee8c1d5c8b32b91627722bd6e44f1c654078ca80d722774436ed1ade6e90c3906b79bc2547ddc743290db536fe77e1147fdadebbb626f56b7aead6f5d9a137db3893065117ac60931800728d13a219501cb88fa859e7b2e23f65f448ab88fd5711fbad226607117600045894f348d167c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70285 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (4, 0x943bd7206eba4dbe5c81bb3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70286 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70287 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70288 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (43, 0x158b12698de24dcbbda3942d36a826609c687ca03a96f7b4c6f2558ea154b7bba63784ac7502914c24dcb9cabd1ef40a5da814a5502984045f7340a42a6d420cc1391a452152ebe89717dcae2fb8022b7152e0c6a5c0d531bc5a6378748687a8e53c51ca4ea0971d3f369e763bb4da9fa9b53c7304e32609c5cb9c9c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70289 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 6 23 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (29, 0x2b1d3c596d53686b3008ada1918121679ea3459e64dbf3481baf936fd5206ed298de55a1ace9b507d64f8de609c5451731022b9e645ffc08ae71917fe21873760f37459e79d735d91a2cf43459e23d4e0c31384)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70290 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70291 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70292 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 5, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (5, 0x5b12e602298a1e9cd43d36d011665)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70293 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 6, 5, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (58, 0x32d475481bc6cb344136a0b6c9f1d6413828a2e6596a5e6189c701165e323049a63cc300487df87efb435b3686b3408b359918231679f03459eed89728114c40f4e681e9b6740345011666022cc8646084c8c1165a8e89037799edb0298ddfda1aafcf6d51686b4ad0d65659a1ecd4deb60f5df2d4bb4da851b27c77904e2628b9ae30749c60e91886408689998d16a31a27b9843a1b0045edf87f5bd0d1b7649deec93b5c1202)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70294 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70295 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 5, 2, 0, 0, 4, 1] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70296 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70297 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 3, 6, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70298 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 3, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70299 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 3, 6, 5, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70300 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 6, 5, 2, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70301 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 6, 5, 2, 0, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70302 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 6, 5, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70303 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 6, 5, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70304 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 2, 3, 6, 5, 2, 0, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70305 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 3, 6, 5, 2, 0, 0, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70306 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 3, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70307 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 3, 6, 5, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70308 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 3, 6, 5, 2, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70309 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 3, 6, 5, 2, 0, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70310 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 6, 5, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70311 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 6, 5, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70312 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 6, 5, 2, 0, 0, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70313 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 6, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70314 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 6, 5, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70315 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 5, 2, 0, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70316 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 5, 6, 5, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70317 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 5, 6, 5, 2, 0, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70318 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 5, 6, 5, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70319 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 6, 5, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1757
