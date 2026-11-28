module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2297

private def images : List Nat := [
  0x201964094674e91038c2b30904495403882b40cc551121424871817a288c1490a81814b308e859c0ac8cc22848101548190465a4f41a5420050bb54f848c0ad9c81288c80a56200c8a35cb0088e920ca65a1501a122004eaad0d2280ea59823426990a90200c8b35cb500547118644ad11011271a04552ed000d0611c244aab008947198854ad1010ce4095285d954505262ac0341e59585052280339a5010cc40950756d3048c8742a0129a5a48c8742e0129a512900bd1923408e011c2b315034914201ca81856651122018a71856a4910019c482056651520090a81812a308e0018471854549102014e408d664e1595050522c0339a50014261012440ce100c492150759940088871a0c55257008869220a659d501882bd1cc549100104ea2988342d320182b38d454910509888100eb50d250ac87100ca48d02018ea204ab40d20104c819c8552d310106928907599420186a2856741120100a9b9861229100082a38cc5491030090b284c74914100cab389044994008c4b410e6515200904b38d054994000c2a308e4415212140bd24c238d071010b298234aa901844b41c855193008c4921507599401882b3a0c55112201547184cb4910040c0ac9c81288c0008a8184e651122300ea2ac2342692300a9bac6122910100ea2982342692018e408cab4e157100a8184cb5112b100a7184ca491030044821d2551960184c8208eb51520100a7184ca4910059d511a0c9a56598082b314e3411405e8f22a28934e305e551220a79da5b0082a314e3411205a932322672d230288c92054b38d0118086114e856570184c9209075954118105110c756573004e9220a232d550082b328e34112008c4b399044954100caac10e23257510168184e6511200082a314e34112100c8aba0c22a57754048184c55912b4c047184c55110a5c047184c54910012571221479dab04c047184c55110ab8048184c559129d8047184c55110b38048184c55112b50047184c54910758048184c55112038048184c55112050047184c54910010469215075994000047184c54910b01d511a0c9a565b0eb25b6057a0c0b828f22a28934e3b02551220a79da5b0a5501a08795abb82932322672d2301882b31d454910301c2b3090449540088682912651d60104c9215033a970104a819d2451962014c92054b38d00104a7199044a9701142bd192440ce3008ea2856641123004ea28924419601182bd14e34112008c4b39146495010088a30d2541d600082a30d25410e01142b31d4448d012980bd10e240d201844821d2551962018a8184eb5112019c4920506595420142bd192440ce20182bd14e34112,
  0x33a1220056aad0d12216200d2ab5cb12250200d4bb5cb75a06610159204a008ce51188856d334a0e40815b308a02890408cc7565712912200d6a3e0d800d223ac2436ab55a8261012440ce15a08718159288c1424830096a354f50acc30088a45d371a1610092aad8950a963008893d91b0154309046464f0408a9184e65914bae501a5d43008cb466a2bd07ab0402380a9b2c612291532c271014448d0801d611a44626ab0088e41a0a64ed503a06610159204ab51409204c238d02014c408d4b45d32280c952c233a2971ad0200549ad0d40a50200d4bb5cb12a8861017940ce1225051015b38cc92848652e0341e5100d05110c756571008a8190e6525792050552e0339a5819d220056aad0d41a1220056ab54f80916200d4935cb9205055a80339a5019d0200549ad0d0205055240339a50284865240341e500910200d4935cb30050611ca44ad5100c86114e856576100ea2ac2342691008871a0c552570100c92a8233a2900046611ca44a1510090619ca44ad51225051014b38cc101126114685e8f008cea288885993]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91880 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91881 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91882 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91883 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91884 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91885 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91886 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91887 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91888 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91889 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x1445f20f9daf0f9dbc11198d13c5f51291ff11199910c0280f8d5d0e998c0e99980d198c0cc6050b45f50a998d0911ff081200070552064028030d5d05f243031daf04c5f2031dbc024605011998009999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91890 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91891 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91892 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91893 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91894 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91895 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x1a9b1019eda1189b1017166f166da115166f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91896 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91897 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91898 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x280d77280d761f0ce9270b72280d7b270b76280d7a270b751f0ceb2608ac230d75230d74250b751e009a2400942400931d0077230d79220b74230d78220b73210cea2008ad1f0cec1e009b1d00781c16870f8d501c0ac51b0001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91899 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91900 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x3e0d5a3d0b083e0d5b3d0b0a3c92683b061b3a0090399b15399b1738aa2b38cbd1379b0f379b1136167136167035a70735caaa3416763416772ecbe7338d3e2fbc012ecb3032d38e310a8f308df92fbc032ecb4e2d89122c538d2b4f452a82352a83ad290de5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91901 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 5 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91902 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91903 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (64, 0x55b9a35a45eb0f9c850f9ca85312094653e10f9d9e0f9da45964ef13c5f65312395846bd424d78576293565fe655914a0f8d080f8d58424d8754e4ee5375bd52c72752c72b4484060d19634fe9804ee9150a99894d134b4c93075183c74b836150036b0d196f4fd3ea4ee4020a998f4d18e14c92384b85594ac0254ac02e030d5e495d6205f2450332ad48caf2476403031db00332c3031dbd024728024606424db7464b4c4517a3448407430336424dc441cd9341cdc34003ca3fcdc7034f2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91904 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x1196c00999701197500999b5d3be95c199d5b999e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91905 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91906 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91907 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91908 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x4653e00f9b390f9b3e59644213c5f453124e5846be6d5cfe0f8c596cefd26bb6996a4e1252c6fe0d196e4fd3e34ee4010a998e4d18e04c92376904ff4ac02c640b10640b20686cf2653d3167720b66c02b6530e66416f34764ac64170c6345db62841161008160ce365fba3001197400999a54ccc75e002f5e0026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91909 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91910 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91911 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91912 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91913 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x820c5d81d00177d456804fef734e0380539e7f75f771e9ee7ecfc87d54e271d4f07bdbf07c8fe87954317bc3c277deb17954c071d4bf7a55d671d4ed7954ee76304078ecb376304277d3d4762a1075d43b748267734e2f723a3271d4d3700f526f04de6e8785)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91914 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91915 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91916 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91917 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0x9a16559a15fb999f889a16619a16199b966e9a15e8999f85982e7d92ae6f9750af960bc788c95392ae7395e77888cfb6948c14948a7588cab092ae7192ae749353f892ae7291a64b8eb34591aacb91aaca91aacc90e8718f28628eb3478d81f48d81f58d818a8c82af8c82528b84c98a0255896923871c7d88a711871ca28627f38500fb84049e830b0c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91918 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91919 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (63, 0xb4bc25b4bc29b30db97a55d17a55d5ad5b7bad5bf2b20febb1eb17b04fcbab2937ab2938af3c25af3c29af41f8aec4a3ac5457ac5eb0ad43c4ab4be9ab4b32ac5eafab2a44aa8db9a98d49820d49a6cbe9a6cb3277deaf734d777a55d4a8db8ca6aa44a76b177ecfcb7d54e4a6a937a6a938a53e949fd5d17bdb7b9fd5d57bdbf27c8feb77d457a444a37bc3c477deb07a55d27a55d07a55d37a55d79fd5d2a3f822a2f8229fd5d39fd5d7a1cd77a05b8c9fd5d49ed4e49d85039cbe94)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2297
