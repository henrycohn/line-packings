module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1268

private def images : List Nat := [
  0x35da20526e2293114d66052e8231f1030968a66f38d758be8404ae61216d30054b918f8a933bd5c024d2a644e3018526c2ef2ad357de440522233169100d6991498b1f44ce24056e2339ab10096a9a095b9b24ce2405aa2339ab0262404ea2339ab8dde405262331697de44042a61216d05e023556c74d2501196a890b71a12b4544051e61224d12215b00937198a01194b090b71a1212217a80937198a65a334900bab8c25100245a346bcf35100245a2da3cf37556999011b3046129f7a80c961212655338900fb28469b08015e28551e71008a8a2877d9b240804551f3b44edab08015e6853e27bbe48155a03416500914891879aace00916891879aaae65a299900bab8c24cdc4056e2341ab33ab3b00516114864d31b900fa284612a97980c9611d0a284025e2e64d278d944051e61224d7d14404ae61220d51002451f095da74c58404ea233aeba5df19a849610069a58405a2612a8fbbd4404aa61220d7c544052e61224d5522fb900d92046bc544051e61224d95dafa2051510069204025dec55227bbd440522233269bc5840526233969552ef890099b0c201152b08d5821cc341b5b00537114801152a88d76a20ebc54404aa6121af8cd44052e6121afa204025e2c54cef12217900d45118e8be8812ac601193559f199009ab0c240806836b3595f71008cb29078be92a284024e36624efb284024e35624ef9204025df4544ed01152b88d5821cca204025df3544ed00954991c74b2d065a698900fa2846bbd420527023127129f7a00c961212341b7a805371148bc9420522e2312701a15991834baca00956991c74b2b06100255a747c4e933af5980516114801154b88cd9220e12a57a00c9611d0121b7a00d3511d001154b88cf6a25000914b91878aa6e12257a00d15118ea288015df0449a7a288015e32435e755a717900da204600912b91878aa8ebc902051ec22a27]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 7, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 8, 8, 7, 5, 2, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0xe6a0a28921882df981a18103308c2862947b17a88bc5120b804399e506f23c073f6b23e2b4417000938ac12715923e1ea1cd43c5124e105c070d43941a620c50c610f63230b25ac2d2ff8733c98de47c0b3190278c8c5a5fe0cef4a19de96278bd42cc398595631698061ab8c834dbe0a193713c65022f1181dfb483bf68077ed822fda81dfb583bf5e077eba0efd801dfaf87350e00317600631800c620698820031820063202c9658498c009317e12630c2cc608498c209314812628c24c530498a50b30de1262c424c5905954c09326a1264cc24c9c85993609326e00650000ca403b50c076a1a0835081da8803b50e076a1e0ed4101069783b507076a0a0ed41800c34001872041a8206611400c37801873),
      (70, 0x45e1e905b1f2693025391d039fb011f15920b63a4d25e8dfb6491f0f30e6a0e5847d051ddd8a249614316428eecc51243905b2303430406611c50c531a6f4b11789c416d18c323d1864790e7ed86191e082da219647232c8e86591cc39a880a249d20b6961a872c34c420a18c330c8f8164b4ca8c429518862a3108546208a8c419718442e30905c611cb8c231718452c2458164a882cac48599480b2aba546e00a8dc1151b7e143272546df045e20105bee269f925391cc39faf9270f520b7d84d3f0c9387991f0f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x46b578d92b7445fb6304b70609480bb9575772af0735144e10c4b6473564c452c9888553104164b35ba5663649a40b3186dd2b2db24d62ee5626bc7e01661c538438b04a435dcb12b64d9d64dc42c9b850b3272ca54ad9ce81304b8c6094e6d18de5a31bc05986c4e1594c129d1a32003295a1673a56a062bd40c593295dd63329022f0dd1ad582b09cb0e7ec4c12d59584de2fd46c5dcab61cd425383cfad91c75930feac272954c3c28185e53181ca0618140c2fa818634e156c22ef9045e1fa3598c4b30548d662d2cb702627154448b286846d0d08d20b4414b30529047bc45e28235993393cb88d6648e4ed5a2246143425482d120e4f2d8592d53e6884727968f9a2a9c9da73d238816557ce9a451c9e59),
      (96, 0x896c6422f10482df7934fca20b7da4d3f1c51248105bf47768c022f14882e018dedd820b8030dd55c51254905c087568da164b5c5a5ff8dedfd1697fa33bd602cab20b4c047e73e422f11c82de641519f117ed6416f2e0a8d13df20785e3f81cd45851254105bcf7568d82863202c9660b4c0d82a2b81663085a60641515f81c7fed78fc42cc3840e4a481c8001655345a6083f39c40b326ef874c1f0e9588bc3620b78208351039fb1905bc0041a68bf7b21ef7a407350a144922416f10106a18a18a91178848d6ba89a35b235ae9268d66f23ac051246a0beb97768be22f14d1ad7c39e3a046b5eee169a53077a0a24a4417d8cead1ac2c96c374ab573c73edd2ad1c2d35260ef50b2ace74d5cce9ab908bc48),
      (24, 0x11787c416c809a4c1105b1e2692fe28eedc51249105b247768c222f13c82da3c6e64820b68b1b98a451255105b4c7568dc164b50f9f5e9f3ebe8b6cf916d9fc2caaf44b613)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 7, 8, 8, 7, 5, 2, 0, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 8, 8, 7, 5, 2, 0, 4, 2, 0, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 8, 7, 5, 2, 0, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 7, 5, 2, 0, 4, 2, 0, 1] 8 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (18, 0x238a4bc714c28e297d2e9dba48a4549147b953bcd245036389b04716cb8e2935229cf238a4b151b7f8e2983229c8638a5e849938)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 5, 2, 0, 4, 2, 0, 1] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 4, 2, 0, 1] 9 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 4, 2, 0, 1] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (26, 0x248a43db3be2b51b775b42a6ce3c75898b7af42b95b429eb6854553e9da80e774ca18282747d04cb9a49e9b4134c28d898d050b2a0a00d41420e781d54e0ac69c188d3646ee647114c8e29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 1, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 1, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 1, 0, 0, 0, 1, 4, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 1, 0, 0, 0, 1, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 1, 4, 2, 0, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 4, 2, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 4, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 4, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 1, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 0, 1, 4, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 1, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1268
