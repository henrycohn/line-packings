module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2198

private def images : List Nat := [
  0x12217200cbacdcc9d6cc1a620229e7addcc1a66022a27920407d6ec22a2733af5408138b08a12215718179288c65a69011c35d60633ab7408138b08aa5e29011835cdc68b0804cee233aab12257718158a88c928807d6c61220da5e2f011476c90265a71011477d102342b72004d7c90a33a77200556c10a01154818577b512bc9026bea03416501194408d79add0b41026d6603396533a752004dbc10a01196408d3aadd00115271857ab510121d4200d3bc58a9b2a9011c35de0640954818179b08e530809c6c233aa9530808d2c233a69a99d6408138b08a999d640811a308a3004873094b45536d6065cec2011c930048b3092a3d51710029d988552271aef0aa5d23008c41a17508159b88c5d5c68cec20118912a97300919a58e41a1550813b388c7c9428de86011894095281817a308e7008a918568d10d90910200cbad9cc100cea28969a591619d620053ac10a4b0808cec612a8f819d640813a308a8b0804cec233aab7a8808de82332697a880ade461220d8a8807de861224d928807de8233229928807d2c2332296c102bd6460114fba8807ca82332298008c408d2a59cb9008c408d1a59cb7a8808d2c2332696c102ada460114f90914718178a88c8da69011835d5c6a30804c6c233a6b8a8807da861224d0288cbd23348cef0288ca5a3348cef8090e200d3b518a952ef121478b080308049214e646976008a818567d112bcaaf011476c102100ce928968a594b4aaf0090d3c544638804cec2342ab819d6408159b08aada6b341c34b08001848b3a12695753004873092a455630048b309093d546c9027de8601151331d410093bc5486008a71856a49108d9c65cea0121a5619d420053b410a5d1c68de420118950910200d5b4dcc8008a408d2a598e8008a408d79518e30048b308fa4553532d3011c34d606b19d32004dac10aa99d340811b308a3004873097a45537de8a3c66023123819d540813b308a30048a309693d516008a71857a4910acecc1a620229e7ad9cc1a66022a27bd5cc1a66022a2771a152004dbc90a610028d952451e76a0408d2ce22a671a6aeb4d903008a332b310091bbd48619d320055b410a920407de8c22a27920407d2cc22a278091271817a288cba0407ca8c22a27999d52004dbc10a756cc1a66022a279de8c1a620229e75008c92057a38d09008a82057a30cea808a82057930ce5008c92056ab8d0a49026bee0341655091261017ac0ce9091051017ab8cc941026dea033965628808da861224f5008c92054b38d08ddc65cea0121a55091261015b40ce9008a82054b30ce9091051015b38ccb808a82052a30ce85c04408d25518e,
  0x552f1011834cdc6121d5200d3bc58a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87920 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 3, 0, 0, 6, 4, 1] 8 190 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x85fb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87921 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 3, 0, 0, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87922 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 6, 3, 0, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87923 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 6, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87924 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 3, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87925 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 7, 6, 3, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (66, 0xcaddf0cade10cade2090aa00909dc0209c9042ce4040ea302091d06ac66068e3c03884b03884c03884f03884903884e03884d0186ba0186b90209c70cb0750cb0760b9bad0a2cee0a0eb60909570893920a0ea609092306ac72068e46089393068e4707a25d040ea002091307a253068e44051ed5040e920208af020ad7038b28038a5b038a45038a51038a53038a47038a49038a4d038a5c038a55038a57038a4b038a56038a59038a43038a4f038a4e038a5802076a02076802076b018787018784018786)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87926 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 6, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87927 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 3, 0, 0, 6, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x42d11040edf0208b3042cf8040ebb042d14040ee40209c402091c042ce3040ea202091b1093dd0f8e300e87e80e87e50e87e40e87e60e87ea0e87e90d86860d86870209c60e8b0b0e8b0c0e8b0e0e8b0d0d87410d86c7020746)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87928 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 5, 7, 6, 3, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87929 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 5, 7, 6, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87930 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 7, 6, 3, 0, 0, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87931 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 7, 6, 3, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87932 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 5, 7, 6, 3, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87933 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 5, 7, 6, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87934 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 5, 7, 6, 3, 0, 0, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87935 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 7, 6, 3, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87936 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 6, 3, 0, 0, 6, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87937 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 3, 0, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87938 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 3, 0, 0, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87939 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 7, 7, 6, 3, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (63, 0x12970e1f94e91d9cd91296cb119b48201560179349222076289b9b20155a27d9f22015682693411c9b33222d4922274d25206b14a0b01c9b2f249b8b20154f234c2622274b2020a821936e2015431f97511f94e71e9c371d9e4f1d9e501d9cd81bb5471a3ee81cad1c1bb5451a3edb19ab42181a73151de01792ff161b81151de9161b7d151de7151de8151de6161b8b151dfe151dfd161b8f151dff14a29814a294131bf1131bf5131c00131bdc131bf0131bff129360119b4c119b47)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87940 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 7, 7, 6, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87941 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 7, 6, 3, 0, 0, 6, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x298633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87942 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 7, 7, 6, 3, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x3293b73b1b713daa343293b83b1b723c67323293b93b1b730b9bdd3422823422990b9bdc3a130d391ed1389ac9339bdd2f1610376732362a3414a0b30893b90893b60893b80893b70893b53293bf2f16093566e00893c00893bd0893bf34228e0893be339bdc2f161131229931228214a0b43293be2f160a31228e312278301ac92f16122e1ed12d930d2c9ebc2b0d9b2a86152a86172a8616)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87943 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 7, 7, 6, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x4023143f24410b9c4b2f20320894032f20333e05ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87944 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 7, 6, 3, 0, 0, 6, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x58632758632658632a5863291cad1a22276e5acc2659674722276d5867ef57e69114a29714a29314a29214a29514a29a14a299489e82479eb31cacd025206d403ae355202256422255202154475e44b55437598737598854223a31257931258231257831256c5392e152e49a52e49c1cacef512721504ad7504ad251271f504c93504c8f19ab6419b49c50512350512219b5ae4f07d04608384608394249464249444e92114a121545120e4d993431193b4d993a31193c3119313119384d954f41964d41964c4d954941964b4c05d94b061d4b061c14a2ad14a2af14a2b214a2b114a2ae460a194a121d31194531194d4196114905e8489e7f479eac479eab460a1d45121a31193e37599142494a44ab2743d12542494d31258641963d14a01b),
      (46, 0x3b2b0b3b2b0c3b2b0d2f203a2f203b2f203c67dca566ea566536d73b2e0d3b2e0e3b2e0f5fade05fade15fade236317e6426e514a0a063207b3122b762206a2f204855202a2f2057619dfe2f164d60e74722274c14a0af5f97212f164557e6de34231e5447c014a57a57e6d61cad185eee725c67e71cad1b5ded0a5c67a219ab43181a745bc59c179300)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87945 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 7, 6, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87946 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 6, 3, 0, 0, 6, 4, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87947 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 6, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87948 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 8, 7, 6, 3, 0, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (49, 0x719dbd71b2c36b970c6a8dec691f88719da571b2526b96c9691f95719b3f7b2d6e6b935d7a9e8d719d9a71b1f677c94c79d9956f2adb6b96aa691f94719b34782d4477c94b76512175a1666b933f7491a171ad1d76512776512875a1127491af721d6a7230ec7316f1723d3e71bd3f7096f26f2ac86f2ac96e9ad06a8e2b6d8db7691f866c92fc6b96866a8dee691f876805ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87949 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 8, 7, 6, 3, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87950 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 8, 7, 6, 3, 0, 0, 6, 4, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x719dbb81a7ec80064e6b97116ba0eb7f0e296b970d6a8ded7e94ea719da371b24c6b96ca7d9cda719b3d7b2d6d6b935f7c1839)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87951 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 7, 6, 3, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87952 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 6, 3, 0, 0, 6, 4, 1] 8 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87953 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 3, 0, 0, 6, 4, 1] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87954 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 0, 6, 4, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87955 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87956 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87957 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87958 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87959 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 6, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2198
