module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0472

private def images : List Nat := [
  0x1466c30288229f1229f59012c309e4542b20258610a8e200d3835691518401a7072d22a3080345cb9a4d250804ab1317d040229e83b650491948cc0b71852200487a9a78d2a01224f21e2a6194400914849af128803322eacd22ab8c024d4c8a6401229123cea6248e8cea05b4c2a080453d113b64923233a816e30a4400914535e78b233510143090f34902012ac545ef22a35901a8119e454ab0035023024811a0daacaf1308033a755a6347c648134065952464e3403d4230102342ad9acaf7c68a202623313200954890e963a714b080a184a7b1337101511a0ba262c202623396a9c58405446726917a880988cc4c9f451011119899be2a20286121b17d144048c24368a200487c24d382481008f62a27040c2436af2ae7123269a816e30a401228f21e2a618801228a6be333204022a938bdaf8d18404c465a5338b880a88cd5808e8a6605b4c2045ec2026232d327d184044465a44e3008cac669589c601193a452b991898d00f508d2a2840245cc49c061224d83cabaa63461013119cb011898c80f508c2200ccaa9338bc4601194746695d08c8a6605b8c2611d34d40b8184600952a91f14b2481008a7d227688c02326e8a5758a66c202a23396000912790f153040232933256e8013161013119cb1008ea4cc95b6099c5840544672c046453302dc613eb1510123090d1008ca44c99adc23008aa31f14cc0f8a880918486ceb05100f119891308033a8b4ce2251006652698be24551f2035023088033a6c5a634110067558b4ce22200cc9aaa98be64545f4035023180244aa47c54c100ceacc898b14c22a71a01e811a481008aa44ef6984022a887b6508d5ea202623312fac944044466244c3008aabe334898601153a3e2995102011ec544f59204023d8a89c117a880988cc488803326a4c68f130c022a6fa452022a2f901a81184c3008a8ca8f48a8a200d37313179192ac4095985222a8f8812c30a44651f102566108803322a9a5f4a114f8cc096184a23233a812e30a88945ed1156603eb26101111969791548cc096184f232919812b30a54408048b1477d1440090f934f1100cc9d4917a9020115499a296380463e3302566108803322a4be921100664d498be8fac944040c243446011516267570986011537c5350114f8cc0961842618045468f4cc403323523e4a40a6c30095429f18914facc096185322a157812c309e454ab10258610a2c3009542a4f,
  0x355aa1026e226267b542056044cd94408048cd477c9440090fab4f104674511e2434ef00912a90f1530d56a0409388a89a6a20055821afa80489448f3a98692880156086bcd251002ab91069ab0408126114f14d6e30288232205cdc61548883411a30c29910e5cc8a7c6804b0c29918f8d409598409c5c6154886ae2463eb3025661027161855221cb]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18880 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 6, 6, 6, 3, 1, 0, 1] 5 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18881 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 6, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18882 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 5, 6, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18883 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 6, 6, 6, 3, 1, 0, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18884 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 6, 6, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18885 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x1428b80a1456050a1600849d00c2a280216ea010a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18886 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x121410070fc80489048243e280e139c0709bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18887 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0x1a86ec8d436d46a1ab03316dc1805e68bc4f1c5e2706223abc1789e30b47a405437a22825da1389d809c4edc4e26da25177e129373088e9944474cc21309810984d084c264426142223a6410985103c03641e01a21b01130f07c50743f503604ca0d0bcc0685e68602ee82c253c151ffb0a8ffc82829f42a3f30130bd908894203c03681a17940a0a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18888 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18889 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18890 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x186cf80c360c061a000713a20389ce01c4d38701f94380fd51c07e98e03f50701fbe030da00186c200c3404061b3c030d8201867f80c36040619fc3716d81b92ed00c25d4061b3a030964)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18891 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 5 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x611f00308f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18892 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18893 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 4 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18894 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18895 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (54, 0xc453b4661c373206e6988a724c453a06229bb300dac0c02f28b461b05a30d92d186b17879a8b825084633612d186b918cd788c66c84c0d9d2c9579964e840a8611056402a291b7c150c21ca46df2502bfa1e014f8f00a347805184c08f62704df9302590962bbe49129924894e1244a788c5be2442dbb2216e3118b7b8885b883c02e71e01730f007943a1fbe4200da1d85dc0ec2ee830176c40100d0a93c30fc40347805e43b0bb6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18896 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 1, 3, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (69, 0x895e8a301feb164f03512bd1287776e409fab13033f90aaae84c0cff4118b4a08c598981a00815f8e3f31a09f98d08981a0259292d2c9cca1d16134ac80527458733a2c321ecfeb8b27bcc7d02fe3983071e015c49811f04e09ce2604ba9d17f88ac80507463ec3a31549ecfe3cf6bf4c74653f3a32fe1cc1834e60c147806602707e40743f548401a25658522b1c559d18fb4e8c55477494f3a334d9d19500e8cbfa7305710f05041384d382c25321527000a937f9c4a474e2523471291b38948e1bc9634d605cc6d0dcd3581461302a28141274680a16)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18897 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 3, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (41, 0x5e681a2f237d164ef292d068894834f4926cc13036050aaad04c0d82482d2fa4166a0981b067e60583f31a49f98d28981b085640273d9fc41ed7e8ce8ca9a7466094704089e01834f00cc81d0fca21006c958e2a4ee929c7466a23a32a71d19828f00c1c4e139c460aef8549c0ce2523c6f258b358173a2c70dcd6051a680a2b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18898 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 3, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (41, 0xa92d34572527980e8dcc036b4300bcc302fed980ff64b2781289651843bceaa04fd78502db0ad66a65599aeaa501a54c979aa4177e2b300c95900c144d384a2699e3d9fc71ed7e9544d3baa269f23983321cc1981420d301e12090e87e9a78044d3236b49c16dc0c05dc0584a702a431e15218d4d8f351ac07953236b00a0b75)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18899 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 3, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18900 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 5 18 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (75, 0x2accd995ac0b0ce5f8e68a6cc338fd599c7ebccd1bd15599b22b58d315666caad634a56b1a4a9910715ac684ad6341532034b184db5368df4993fd64c9fecae84e0d32746eb80d585b986b2d4a6ed950a1aab30d93f31a61f99a998c2760c94a4f5c06daadcc3656a53a04630d92319b3118cd948c66ba4c0da06309dbad4a768d0145c9b681a5f2f452657f6d74278ec5834f61c1a2301ddb97cbd12c079d55f328c2f07a4174278ca62d345c06ecadcc3615666bcb730d75a94e4918c068981b3cb32f11599787930367c8c5d90442e9722174e918bb1c885d38b002fe2709d11c4a5e0de4b106b029f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18901 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18902 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18903 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x6eb34dbd97e8decbf4cf65fa56f1850bacb719d65d2ef8494e7c24a7bd8fe21ec7f1ef63f8e6f184cbd8feb9d65b76db36f97a12c43d0962de84b1aab301a792ab43c955d1e05e1eef59a87698b33acba71565d8edd660a6eb2a737597f5baca80d63bca6b1e06b58f025c67578dd66096eb2a6b7597f1baca7ee169f270b4eeb78c289c674c8d63de65599b0bacb711565bdce92bfa559764394e2a5ca7156e5402772a01439500c1c674cce540295596f8b9500a9ac7328d63a106a14bc350a479a85234d2270369137fb488635a43ff2e60bd96913c33956149babfc4e56019719d32b756135b26110dd63ed6eb1553758fb1bac552e169c270b4cf378c261bc6134dd58736eac3236cdbe1b2610ed6292d6b1579b50a475a85236d4291c691380348863da43ff6d21f98),
      (5, 0xf02f1177ad2fbb4c5a5d65d3add66a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18904 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 5 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x10a7d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18905 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 6, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18906 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 0, 5, 6, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18907 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 6, 0, 5, 6, 6, 6, 3, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (70, 0x24cadc12656df922bdcb78c29e3a5b73223a6290984fc84c2a23e20171d2dba8810d445492da2a495f153dcb8a9ee0464fb85bc612f153dc5881398c409ce6349613154b008ca5bc45ce91a2a960f1027ea8813f744c9f6e20504d13202c89902744c8126264fd51327d76a1133b5083aa20502b0f1b46878d6cc306d6e00179d0f1af17f85d1bfc2bd61e35eeff0b18878da4c3c6b7a1836b9000bcf8505913fc2eaa12273b09134f838bc4c103395fe128afd0d8a7e86bd3f433c9fa1af2fd0cf1818b7f4002f11fa12deff0ba27e84aabec28c1f61458fb0a17)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18908 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 6, 0, 5, 6, 6, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18909 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 0, 5, 6, 6, 6, 3, 1, 0, 1] 8 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18910 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 6, 6, 3, 1, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18911 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 6, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18912 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 6, 6, 6, 6, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18913 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 6, 6, 6, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18914 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 6, 6, 6, 3, 1, 0, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18915 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 6, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18916 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 6, 3, 1, 0, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18917 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 3, 1, 0, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18918 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 1, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18919 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1] 7 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0472
