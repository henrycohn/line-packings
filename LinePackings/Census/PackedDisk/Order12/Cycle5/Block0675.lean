module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0675

private def images : List Nat := [
  0x201964094e9d227038c2b308892a9103882b40caa224d1424871814511961490a81816611d5859c0ac8c45090d101548190cb49e541a54200576a9f1848c0ad9c25118980a56200d46b9690088e920ccb42ab01a12200555a1af2280ea598684d2390a90200d66b969500547118895a271011271a0aa5da5000d0611c895563008947198a95a29010ce40950bb2b34d4736aee78b8809dc715a6a77b080010cc4094eada7104ce97c6835b080acce97c6c35b08012900bd186811d3011c2b314692291201ca8184ca22572018a7185492217019c48204ca2a570090a81814611d3001847184a922152014e408cc9c2b79d4715a6e77b0800014261008819d3100c49214eb32910088871a0aa4aed008869220cb3aab01882bd1ca9220d0104ea298685a6920182b38ca922155098881016a1a4f50ac87101491a0d2018ea205681a4b0104c819caa5a69101069288eb329120186a284e822570100a9b9824522700082a38ca9220d30090b284e9228d100cab388893291008c4b410ca2a4f00904b38ca93291000c2a308882a4f12140bd24471a0d71010b29869552301844b41caa3269008c49214eb329101882b3a0aa224d20154718569220d040c0ac9c2511890008a8184ca224f2300ea2ac684d232300a9bac2452270100ea298684d232018e408d69c2ab7100a81856a224db100a718549220d30044821caa32d30184c82096a2a4f0100a718549220d059d511a134acad98082b31468228f05e8f22a3269c6905e551220f3b4abb0082a31468224f05a932322e5a4670288c9205671a151180861150acaef0184c9208eb2a91118105110eacaed3004e9220465aab50082b32868224f008c4b398892a91100caac10464aef510168184ca224f00082a31468224f100c8aba0454aed754048184ab224db4c047184aa220da5c047184a9220d012571220f3b57504c047184aa220dab8048184ab224d9d8047184aa220db38048184aa224db50047184a9220d758048184aa224d038048184aa224d050047184a9220d010469214eb3291000047184a9220db01d511a134acadb0eb25b60f41804b828f22a3269c69b02551220f3b4abb0a5501a0f2b569b82932322e5a46701882b31ca92215301c2b308892a91008868290ca3ad30104c92146752f10104a819c8a32d32014c9205671a150104a71988952f101142bd188819d33008ea284c822573004ea2888832d301182bd1468224f008c4b390c92a1510088a30ca83ad300082a30ca821d301142b31c891a1512980bd10481a4f01844821caa32d32018a81856a224f019c49204cb2a9120142bd188819d320182bd1468224f,
  0x2014c408d68ba752280c952c67452371ad0200535a1b540a50200d76b97512a8861012819d61225051016719949ac696d6c78b880100d05110eacaed1008a8190ca4aef9a4715d6c77b080819d2200555a1b741a12200556a9f780916200d26b9759a4715dea77b080019d0200535a1b5024715d6677b08002c696d6678b88000910200d26b97530050611c895aab100c861150acaef6100ea2ac684d231008871a0aa4aed0100c92a867452300046611c8942ab10090619c895aab1225051016719951011261150bd1e7008cea2890b3269]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27000 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27001 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27002 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27003 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27004 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27005 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27006 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27007 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27008 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27009 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27010 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27011 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x1445f20f9daf0f9dbc11198d13c5f51291ff11199910c0280f8d5d0e998c0e99980d198c0cc6050b45f50a998d0911ff081200070552064028030d5d05f243031daf04c5f2031dbc024605011998009999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27012 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27013 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27014 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27015 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27016 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27017 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x1a9b1019eda1189b1017166f166da115166f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27018 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27019 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27020 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x280d77280d761f0ce9270b72280d7b270b76280d7a270b751f0ceb2608ac230d75230d74250b751e009a2400942400931d0077230d79220b74230d78220b73210cea2008ad1f0cec1e009b1d00781c16870f8d501c0ac51b0001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27021 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27022 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x3e0d5a3d0b083e0d5b3d0b0a3c92683b061b3a0090399b15399b1738aa2b38cbd1379b0f379b1136167136167035a70735caaa3416763416772ecbe7338d3e2fbc012ecb3032d38e310a8f308df92fbc032ecb4e2d89122c538d2b4f452a82352a83ad290de5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27023 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 5 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27024 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27025 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (64, 0x55b9a35a45eb0f9c850f9ca85312094653e10f9d9e0f9da45964ef13c5f65312395846bd424d78576293565fe655914a0f8d080f8d58424d8754e4ee5375bd52c72752c72b4484060d19634fe9804ee9150a99894d134b4c93075183c74b836150036b0d196f4fd3ea4ee4020a998f4d18e14c92384b85594ac0254ac02e030d5e495d6205f2450332ad48caf2476403031db00332c3031dbd024728024606424db7464b4c4517a3448407430336424dc441cd9341cdc34003ca3fcdc7034f2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27026 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x1196c00999701197500999b5d3be95c199d5b999e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27027 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27028 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27029 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27030 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x4653e00f9b390f9b3e59644213c5f453124e5846be6d5cfe0f8c596c6fd26b36996a4e1252c6fe0d196e4fd3e34ee4010a998e4d18e04c92376984ff4ac02c640b10640b2068ecf2653d3167720b66c02b6530e66416f34764ac64170c6345db62841161008160ce365f3a3001197400999a54ccc75e002f5e0026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27031 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27032 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27033 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27034 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27035 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x820c5d81d00177d456804fef734e0380539e7f75f771e9ee7ecfc87d54e271d4f07bdbf07c8fe87954317bc3c277deb17954c071d4bf7a55d671d4ed7954ee76304078ecb376304277d3d4762a1075d43b748267734e2f723a3271d4d3700f526f04de6e8785)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27036 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27037 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27038 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27039 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0x9a16559a15fb999f889a16619a16199b966e9a15e8999f85982e7d922e6f9750af960bc788c953922e7395677888cfb6948c14948a7588cab0922e71922e749353f8922e7291a64b8e334591aacb91aaca91aacc90e8718f28628e33478d81f48d81f58d818a8c02af8c02528b04c98a0255896923871c7d88a711871ca28627f38500fb84049e830b0c)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0675
