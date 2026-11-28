module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0436

private def images : List Nat := [
  0x4094f3024c2418400a4a43cf1890029290d3be4400a0a434ef820409bc8a3b40400a0a434ef0204083c8a3b4440190a645f230048611d054980228c293d1011804439935c046011cc54533118049314f4c5c60124c48d703004a71229649020120a61df3819cb1026c221c20120851db36c9427c40449c024488a79e2c41a0d1026e22802548c8795b000804721476c440339444c59253040944893bdaa10271224ef7004a612274cdaa10251224ef8090d3024a2384a84c047a586619d300970410403310493d50100ce5122964a0a1026f224ed7008a30a4d441067b4409c08a8284093c893b406644025b904019d10096d4100a1020f224ed0008a30a0d43802534c08a48e310026290f9440c309f34157102046839656ca2e9b4483a880038c264d055c5c6648408a88889992101ea2204401a0a625f3320407408a9344c301d22262b11006531c98c8440190a63e50320409b88a83640231028acce138c05cc8c8a4c400a2c4494f310029311053c0e30973441a5130c08c88a7a5e2448805c0cc300489ba0a23046012507256d0388c11a6b82050934065a5c4945426bc0449dd16197301123110068219253c02331449b910308049b9504360c9386b30089110068a9d2624460122e5498911006929c9644061224e69571638804ccd058e42440805b8cc308049c14f435cc2013312a27118049418972d8a20232121e78090e2026b33006121d02ae4c71a13201a81280454dcc38d30041d3119656a0c012a4e8a48c64a29010ef50940239029b4d073269010f150802549c6695109b0804c44a79dd0409b2011478a8807c84869db0409f2011478a8807cc4869c0a201f0121a7310029b10f54540231029b8d0509102026e331e0231029acd08aa4f010ed40980239029acd0789102026b330c4009cc4495111006929914bc4c2025132d2f310029314f4c60243c809accc308049394d440c20120863d5211804839895cc4a448047c5868008c40a6b3384e440065cd8432213009af5104e84c065a5845090f20270330c012a0e9a48c6cd427c40449c02339449b5100008c40a2b338c4009cc5453311006429d16494023102938d01100672192540023314493910,
  0x40804929878bdc01218489d53019cb1022c221ab1a670200cf01a0d120af9284a93c044c5863004c712295cd44744409b4c812a4f0122961a066ac409b8887b5428cc0449c0672c026c10401a0b009af4100d509f10112799971101ec220734ba2c3008a819b31012e2280233a08595b21ce2c4b88032c0474d4c48cf101191929233be4c201313396371a0b009b2411066cc408b88a740804cccd58c001298479d31719731022c2200e409b001147030804c4ce58c065c4407b0888b0804ccce58e6e409b0011470008a309ed440460126c53e2911804731519a4440190a6464f11804731528a4460122c549e902046941656bc4401a4a6262f11006531c99c4c0121847c553409523022c23806121d069573300486124f5460674c404b08a118049b9898ae02448c07a88c11804839899ae66644407a888110068b1cb9a4c20120853e4d80952301e9230046444a3be48818049b9235b52c20232129e780804921477b5c2440c09288c419d31022c228c0129c48a5938b8804cccd58c40331048bd521008c41a6b74040229c68a59300048611e754402440c07a88c00950301e9231c664c408a88801991101ea22180228c27c9106895230229238c400a6a435f19808a309ed440c40098a43e33310029290d7c620228c29350e689103024a239a2448c08a88e040c29b50f2ac4401a4c72d31320406c88a8bcc810270229ed320408488a7b4c40098a449f1138c09c48c4ae2674c025b50430048611f1548c20110a645f23004a611f14ce46644025b9043004a6124f4c5a810251228ef8204093c8a3b440231c68a5736008a30a5043a2664c025b904308048214f6ccc01218483d52]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17440 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 5, 4, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x48b5104aeb4122d3c4eb7b82575b1211d0053964245ae848b580916ac056770245aa08863f02b3a020a3d80acea07c812029cae122d18245a0848b3c0d8f84122ccc363e0074af309165e1b1f04304ef85dc660a1432122cb422b6703aea706822c0bc5ec12b91818e4a02b3ac0101e004008004077)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17441 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 5, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17442 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 4, 2, 0, 0, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0xe4db719032a320668640cd8d485818a4e83b3548726d38d88c31a90942e23fc5c47d814d831903303149c45c47e8b4d22169a742a1804543010a07f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17443 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 0, 2, 0, 5, 4, 2, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0xd8a521b149c5866c49a9630d8a4a0d8fd836290c363f595db0a2ab33c4d4b549b0639360ca29c2da4d4b081a0931458022734964d82f0951fb12193405e30a11606c8f47b03412b05e31440181c8034190c668220bd2401c708632290071d200f2a3f18fc1a0920f714b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17444 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 2, 0, 5, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17445 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 2, 0, 5, 4, 2, 0, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17446 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 2, 0, 5, 4, 2, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (61, 0xe5cd01ca17a6a6c08c85509a9b311cb98c6a3df072856815c621b14ea6a6cc80ae2516886802a0ec3629c46c53415db0432159639436c72e658e50b5311ff63971e0951fa9a0cfc311ff83972eccd5d18e5cc42fa2043942a480472900d011b14c65d3fc8ba7fa974ffc2e9ff05d3fe8ba7f9988b961cb8e83971b8c351615daf432153e642a78c45cb8e5cb81cb96861a900bee7d0e50a11ca1365d2e440ae1c174b932e972e5d2e54b4433968866)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17447 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 5, 4, 2, 0, 0, 4, 1] 4 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (20, 0x1cb9903942c0f2c6781507d1cb98e4421a8ec1109d82233a815e010288e44c69c569638ad2a715a50884481b9a3122111e442244da09c1b413b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17448 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 5, 4, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (39, 0x56774245a80159d102b3aa2423a40a72c048b5f0916b6122d5c1cbcb848b55418f2a0e60641cc0d83981a40a51e053958245a4848b4409167c1b1efc2459c06c7bd09167e122cc0363df1fd496072d4c7c535c245970396cd072d9c0d0454178bd1e58fb029cb47a5bd8ec080804076)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17449 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 5, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17450 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 5, 4, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (30, 0x726db210c9a1c9b363936986c4610b88f8029b0439367c0a6bd0a8638150c723936c50864c0e4d901c9b463622ec5c47b814d811c9b384421ad0864fa10c9c1c9b2e39364c5c47d0b88f91c9b1c3936285c479110892)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17451 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 5, 4, 2, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17452 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17453 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 5, 4, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (36, 0x421946352145086538d485a18a4e63b36646a4258b89001711f8843298629380b88fe1a909e35215c6a42423480c458fc43b3088c85512447e83215dc3b3091224010c52881da144922235223ee1688702d10d28f133d1e26ba1c01b4693ba8b267d1028621c0a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17454 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 5, 4, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17455 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 4, 2, 0, 0, 4, 1] 7 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0xd4849)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17456 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 2, 0, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17457 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 5, 4, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17458 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 5, 4, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17459 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 5, 4, 2, 0, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17460 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 5, 4, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17461 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 5, 4, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17462 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 5, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17463 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 5, 4, 2, 0, 0, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17464 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 5, 4, 2, 0, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17465 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 5, 4, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x2aca06540bd8a70eed4a003270076510e5a9613bd343e1a800954d0fe09e02093c0052700774d0fe69917d12c278a500d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17466 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 0, 4, 5, 4, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (86, 0x18ea333785316838b4c75195ad1f030c29c665d7ad68ff5cac6eb708b15d28d2ba3f5dbc29838e9b7665d7ce0a531b84592e94686b479cba3f59ad1c730c29a618530c7519db8459ae946c5d1fb2de14bd8010185da4a0bb424dc22617ccfe36aea56cbc72ba51adad1e435232f5ae1deb3c3f1a58cbabb1bb56e5b8c71e858627bb419d9638f40b89781860f5b318526430a6cc618196beaae87a45d0f0ac313d99d70c3318546630b4cb5f59743d1ae25dc5d0f08c86155860f530c1e8638f44c52645743d3ae87876189e8c0015d78b992f17380a136abe66ed78b98af17375d0f4cb897696cb9a2d70eb59e1f0b0cad95d8b62b72a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17467 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 4, 5, 4, 2, 0, 0, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (87, 0x10625edbc29c41897a888146ec2e0dd87f5c189756f0a67172c2a0c4ba35a3cc61853711029e0c4bbb7853280925b0625d9ad1e3b0c296809d010124b9d85c107d0248a5755061b118627ac4d769830d86b8976d860f4c44079830d8cc313ce1eb824186c55c4bb2c307997c71043d7057e9abd0c4e11860f3bd88ec7b11d70a246a123fdbd88ef7b11dd0618e20c31bc186398091b50625b20c4b5b5a04b61836f0503920a071c089f78091b6ec2de9d85bc3b0fe7761fcc1f6fe9ff46a3f52f67d912efd4bddf644b3e48777b11baf921e1ec46e2cf0f77ae32ef2c68de015430009e600044ef217dd85bcbb0b7775b480e906d15d8a8b9c077)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17468 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 5, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17469 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 4, 5, 4, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (54, 0x2705dcce103e992129294fae6ec1d4dd83898a9643205f0640be8c81789a95d332303e529be4c510d98a9690626420a05b4140b58281691904c232097c6412e9793ef2c26c6569723b0b9b8f1a591e33ea529f44994541902f526514a529bcc994538281671904c63671046ce1e8d9c4322579c640bb490eb4912bd11904b640740478e8a8e954b1d3b0e3674e4140ad8c8252281fec503fc0a07fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17470 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 5, 4, 2, 0, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17471 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 5, 4, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17472 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 5, 4, 2, 0, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17473 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 3, 0, 4, 5, 4, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (61, 0x5449759e01b0d07172a24ba539a159e04b8d0423da0e2fd568f9a7349958788aaf356d48dcea892fb5124da7806bd566fcaad1f955a3fea46e854497ca734175124d69ccf8cf025b9e04b44a78ec94f1e5369c5a55283480a1a8ed582f99f323d1ef41c6c27f95651416da1e3f943c6a6838d14ff2b8200c104319dc8034210c66a9e01acc008188632610c662218cbc401c7c8632590c661200e40401c78863254eb0ec9d61c43dc5447b8a60f7152)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17474 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 3, 0, 4, 5, 4, 2, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (82, 0x2ca5fdd94a9abb88b37405bae80d9594910b90b0551269ac005b580028ba0369512252a2437dc8595a893513c036ae2648d449a7a734153c0992c005c570d2fb89929652ff2ca54dda1c35b7d3b56b2a42705fcdbe998b61f34683a397c74cdaca93b1a0d440239a7806cdaca94a8934a40340a78131af8e9cb5952b51224cba7ff175000b1b6c3652a4eca54956d6fdadadf9686b7ab854f579a4330d44f6767d6bcd20986a3bb1b5195c2a82ca48659490badae855b5d06c6ef4d8dc299e04ab600392c0071d8002eb0005b3c040ebcd20174b772e96f35c2a96a2436d4486cadade25d2decba5be974b99)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17475 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 4, 5, 4, 2, 0, 0, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x2fe1b56042b2c085697f0dae780816042a8bf86e17c077e900723000a3bd83a77b077ef2065de40d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17476 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 3, 0, 4, 5, 4, 2, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x2019ee4327fe0c358900cf6830c4c4327e72e2ba65c5732025c84326c48097290c9b2a88d898e0f29a0cec5446c3ca40ff8e0fb9a072e3419dba54181948232b0f10d2a0c365afa7511b26a2353e383c9c94b754a83069506132d7d4a88d919481f2a2353652088c707db8e0fc094f22929e46c94b974a835690034d2a0945f33714a824e838b44ff2908487a191cb0f2395ad071609fe5304018248638690068a200d1b8e0f218002a90c6d1218dd8431ba08039410c6d0218dd7511b1c8039390c6cfc4624b88c4807b8b663315c1ee2db867232ab4f5619c8dc3391d3fca371598b62b3139fe52a432dbc864f290c9e12193c988c47c7b8dd8f71bca4005cc000721eb78e19a402210c184217f058ad2bb14c),
      (65, 0x5446bdc7078b135d8ea235de5207bc707cfa60ede26bde44d765b28e0fa511df4505a19a22287adf7381c18cd1a5db1b52d092aebe386e1eb7ed446bcc707884033d6a235d100cf4c707ccbe387880971e19c8fc338358e0f88aa8da619e11c33bb85553f30cd58619aafc33505092072123fd619a44c334864327ec864fd10c9f8848ff04326c0864d7c18631830c5f0618ca1eba0619aa79c0dee668d433c24ce19a7f3347119c4f621ebbbe6890187aef398684e1eba1619a41)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17477 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 3, 0, 4, 5, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17478 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 4, 5, 4, 2, 0, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17479 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 3, 0, 4, 5, 4, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (86, 0x18ea34b7854b6838b6c751a1ad1f2e5c5cbdcde10d68ffaaefb9f04ee263a8e0ba3f89bc2a55369bc095e29c2b38f8277231d46e6b47aaba3f81ad1cce5c5c9cb8b8ec751ab665e7b1d46f5d1fc6de1525801023696a0d72dcf524c59b4b4e36969fd72dccc751b5b4b4db6969ed6e283bec4f2878d1abb1bcd46546c71e93602f43419da638f46b897872e2d0ef2c52ddc7ffb9bc1596bec31c7ab5d0f1db0179f6f71704aeffdadebccb5f658e3d4ae25de5d0f18b897972e2d065c59e638f4bb32f398e3d52e878fd80bccc00161b4b52eb96e93e2944da5a89b4b526b96e8638f50da5a85b4b51eb713dd5e287a8ca915d8b6ea32a5)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0436
