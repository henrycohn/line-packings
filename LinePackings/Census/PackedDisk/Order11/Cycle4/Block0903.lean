module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0903

private def images : List Nat := [
  0x67494400a9043404ac1023298e989145100683993012ae408d2532224494401a8e644049b9023414ca09157b080940cb012af9204a61a12a20402299179d3101193a8cef54244009145b5e740a75718105119402e6e30984442a28cd8603904540555b4c09208e81aad4081371142430c022a547c4486180454254789146180474152149c401a08a35628308033912aaccc92840252297891461006941cb33102011538d1e2551c601212624486100674a15589d46100684d6913a4a200d0a31344808c8cce35b84e51006642b349a0a200489d5af042ae3090a934a2a308033a135a4545100663a71482936115143ce30510233a6c8acb1351440098e4480f119949a62b299945080474d3103a6a232a682472a900243d6d3c654200487ada78c5202327538d6e61a8a2004e822514808ea4ce35b5c04ce8c2184a8c053ab8c04288c8a40474ea71adb035648101cc228d220048a2daf8b4d5928408388901a6d5081071120938c244154694d52004892daf88a8e3008c9452b832481008ea28e6a204022a717b6604c68c2184a7b24a20048855e7881f592886121a082880121d369c51200cca2d2f9016233a93495b0154c022a4d7c522930c022a157a6626d62e4180450051a308a3224f640801224babcf335144009d0434543008c9be29580d2510027410d12c06756654c58291804551af8a4069c1020398450aa4019d36ad31150c023a6c8a56d356481020e228d31008aa262f680d36a0408388a14c803328b4c5e0588ce9d5256c0523008ca29f148a4601194541e9121860115593e22430c022ab093c48930c0251ca8199040804a494f61a4a20054722117808a9d4676a1c6ac10204d84531c34c69301965701758184c222501556e30248230506100674aab4b853ab0c08208a981757184c2221514d6e30208232209d1c6128886891261804a414f71a4a20054821b17808a954676a1609d1c61308882c53ab8c08208c582b37184c2220002e6e30984442209d18612888700535b8c08208c88ab26180e41142880cc954a97aa628d18603904500519b0c07208a140c022a4dabd22451860121253c049c586151487424a20048755a7651020114e9c4e682880121d593615610067224b18953718044519150a3461012419ca14e2c2028833a152004892daf3c5202329338d6e332481008ea2a20256703098a43c049d1c613148800959b8c262910]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36120 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 0, 4, 5, 5, 5, 2, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36121 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 5, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36122 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 2, 0, 5, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36123 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 0, 5, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36124 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 5, 0, 4, 5, 5, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36125 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 0, 4, 5, 5, 5, 2, 1] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (5, 0x4134500126d00126e020fa1001272)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36126 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 0, 4, 5, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (22, 0x62dc61930a1095fa5095fa6095fa30c669b0c66a2062e9d1631690e5a5f152f11125f2f095fa21160750e5a74095fa40c66cc0b3502095847095845062935062afc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36127 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 4, 5, 5, 5, 2, 1] 4 2 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (2, 0x1d159b1a0b99)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36128 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 5, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36129 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 5, 0, 4, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36130 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 0, 4, 5, 5, 5, 2, 1] 4 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36131 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 5, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36132 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 5, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36133 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 0, 4, 5, 5, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36134 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 0, 4, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36135 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (34, 0x390997390ed6390ed7390edc37251c342d973422663420e9311b74311b11311a95311b63311b54311b082a0af9311a9f2a0afa321a8e311b0e311b1f311b322a0afb240aa12e1a4b2c01572a0a41290164290168230ba1270aa024090b230af121003c1f0a24)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36136 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (21, 0x3119fa3119e23119fb3119e33119b23119f73119f33119da3a0ca23119e03119e43119e53119eb3a0ca029014c23094223094427090b23092f23092d2708e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36137 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (54, 0x3429543429534f21d33429573429563429553429133429123429113429193429183725214f27e25027123429524f27d24c2c4034290f34290e34290d34291634291534291434222634222534222434222a3422293422283421ef3421ee3421ed4823264a281a3420b63420b53420b43420c03420bf3420be3420733420723420714822f1461ca4461cba451de4421d12411155311b223e1b8c3e1b8d3d1b00230b0b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36138 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 5 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (8, 0x571560550f85481f98410bd9530a52530a53481fb0481fa7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36139 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36140 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36141 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36142 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36143 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36144 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (58, 0x1d09fa1d10ac1d10ae1d10c31158571138b811609e1140f211609f1140f31160a11140f70965130965017965220b350d6449d0684031753efb753ef9753efa753ef8623a22753f04753f0377350a753f016449db753f00622c556e1a967524cc71022b731b387104137104155e12116e1a956e19b26d0d536a026c1f0a21644b0c6838ac6224cc644b13644b156749346223c5644b1a644b0e644b176222396004c75e0a0e5d1a4b5b16c259168b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36145 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (42, 0x9b2d3a683a43985677684034623f04985682985686733f4a623a259856689b406c98565c985665622c59960557820b7e5e12126e1a9f6d0db1941b0d1f0a31932afd9139ae68601b6840358e350a8e35098e350b8e350c870d468931718c2ae58b59a7893159870d4a850292820b805e1213811a8e7f0d9c7d0b027a08c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36146 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (96, 0x502715a95b14a72ea1d05a4d095a4ccd588ed05a5ea568d0cd58d95027d09f68e1a72ea9a72eafce2c31163176163165cd58d75027fbca59599c2eff9c2f00c825d6c816d4c60cfdc60d80c60d9bc55a67c55a62424389421d14c21179c12960be277650390dbc1a5cba0b04a73eb9b9322ba73dd7942b8e9c2acb644b2db7275eb528ecb528eb6220d15b25c5b31f3bb0551fb055b1a966a3a965a1a722abae1ebbad314fad314eab33f8ab33f90965140965e10965120965e0a72eb3a73df3062dc2063c17a9669ca9659aa72ea5a73ded0965020965dc0965000965dba569cba365eba569caa365ed062e9b063dea9f69f99f69e3a72eaba73df19c2ef89c2acc16316d16315ba582b9a365c0152f12152ae3a15e189f82cb9c2f019c2ad0),
      (10, 0xd2545ea95b17a722a7ad3176ad3175ab3406095a5e095a5dcd57c5a72eb1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36147 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 5 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (14, 0xdd1664db1248d90acdd90ae0062933063999d653fc9f69e2a72ead062afa153a0fd43f0a9f82ca9c2f0d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36148 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36149 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (96, 0x62dbea960474f27d419309e095e6a095e6ba96044095e67a9603f373dbf374affa5690c9f696ba5690b9f696a373dc4374b06062e999f69684f27da4a281b16316ae9361cea8187e758dd4a27374a27ec152f10e758dc4a2824095e69115855a96054de251d095e66a9603ede4afa11606b9f696cde4b0111606de758f24a27dc095e84a96056095e68a96043a5690f9f696d0b3501e935b509582b0958290629319f69664f27df062af8e758f54a282d461cbd461cbb461cbc461cbe451de5451de1451de2451dff451e00451e04411135411136411156461cbf451de3451e01411137451e0a41117be41a4d3d1b013d1aeb3d1afe230b0ce30b63de251ee11f02de4afb451b84de4b02451b874a27dd410bc34f27e1451b884a282e410bda),
      (13, 0xb0551ca960594f21d6ad313cab33fc4f2046095e85a96057095e83a960553724ae3725234f27e4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36150 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 0, 4, 5, 5, 5, 2, 1] 5 2 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (24, 0x1d1543311b23230b0d311b10311b342a0b13230b0e270a5a311b75311b12311a96311b64311b55311b092a0b0f311b0f311b20311b332a0b102901655e0a06270aa1230af2270a54)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36151 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36152 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 5, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (5, 0xf026aeef3280ef32e4ef32e6ec2946)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36153 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 8, 7, 5, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (32, 0xfd20b6fd2226fd290ffd2913fd2957043db6042e93fb1a51d01adcd01af3d01afbfd23b8fd397dfd39810b3510002a38002d0c002d0d022a94fb3a3cfb1b60f80af7f80b49f70bbff70a4bf70b66f70b67f70b68f40a7df40a56f40a60f30a87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36154 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 7, 5, 0, 4, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36155 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 0, 4, 5, 5, 5, 2, 1] 9 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36156 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 4, 5, 5, 5, 2, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36157 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 5, 5, 2, 1] 6 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36158 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36159 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 5, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0903
