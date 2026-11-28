module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0583

private def images : List Nat := [
  0xa7d448202703304aa98107248c90910302ae5119354aa022051619c65cc40ab98444048918107288caaa1501102930ce3328204dca22200228c2a320874d4fa808814d86828809c1f5121a7122040494e3329333040ab94444006155cb9a20d298026123442a4f4ce2ca00877a84f92a15010ed40a3462a4021de8146af548043b502638d0a004b92091a3d52010ed409527c2a021da812aaf84c043b50264950a80877a050abd52120ec202127aa8241d840524f540043b502955ea800876a04683a550096d410d47426012da821840921d022a8d34a08a004d7a88c750d0202481298021854729109b44830250511d53081043a84549a23024c750898ae20218536290eaccce00a8c8208a880861518a43a6f54848202b0331eaa008814d8683d5201102a30d09c52ca00877a84201944ac9898bcd4732420454443448302b0511d392a024101571993754d0201a812a50a890402dc6634d01024871154599c20560c2224c2024a8d04879de814951a008c3cc0430aae5220d63aa6810124094a854482026e3320a90088151867080471a144b26b54aa24100d819d25500440a2c339cca809034d42408048191263aab64532a80877a84e120c09d14464506708158308a938cc102b051112100ca2490e652303384092184551d34b28021e2a1080441ab263a0b100ca2468e64d2ea4cd0201a812a02418157288c9ba15348806a04a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23320 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 8, 6, 2, 0, 4, 2, 0, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (73, 0x2e17e92e1aac1a6027394a51306a9c3e5a2e3c20742e17f33a17971a6028394a46306aa0275f47394a402328072327f7275f5a2427fe23283e3627f8355e0b306bce32282c1d28a72e17ce1a6026306a96306bcb1d28a62e17be1a6025306a932e17cc2d3c4f2a50f62a50f72427fc23283d284034283f6a232861275eda24283c242806232844055d63055d620a65c20c62ce2120b81e4b9e1d28b01011a51a60390c5ffb19410f15283b100be31659de15283a1258f81011ac0e452b0e642d032faa0c5ffc0a7249095a4906597c055d49032fa8016743016744)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23321 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 8, 6, 2, 0, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (12, 0x3e5a63394a4f432f11412ed9442eea3e5a62412ed43e59ab432f0f412ed80c62c00c62bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23322 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 8, 6, 2, 0, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23323 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 8, 6, 2, 0, 4, 2, 0, 2, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (67, 0x432f70432fbd7c0bde03287c765f84412ed6412eeb7a16cd792860032eee765f2d032ee8432f73432fc37408c572197e6c0db66c0db5700d9f412ee4412ee56f09c8514b7a514c32412f85412eda442eec432f6e6c0db0412ee3412ed51d287a6a0c9d680c8166178f6519a463197e6319b46319b5600c805e0c784d1f955d13615b0d0a2e1abb5826f0524b26523e0a5767f32e1ac5524b222e1ac4514b7c555f3e523e07514c354e25e62329032328642328404d1fb82e1ad44a287c2e1ad3462857491ad5462849)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23324 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 6, 2, 0, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23325 : ∃ w, groupOk (mkPar 11 4) tab11 300 [9, 6, 2, 0, 4, 2, 0, 2, 1] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (25, 0x832f54912144812139942ed39354ed832f1a832f89832f5191277681275d8f284d8c16a28421c5842021811f968c16a88b21e28b220f892836811fb9860b3584280f832f6a8127997e2a9d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23326 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 0, 4, 2, 0, 2, 1] 10 206 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23327 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 2, 0, 2, 1] 7 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23328 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23329 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 3, 4, 2, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23330 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 3, 4, 2, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23331 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23332 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 4, 2, 0, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23333 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 3, 4, 2, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23334 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 3, 4, 2, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23335 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23336 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23337 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 2, 0, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23338 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 4, 2, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23339 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 2, 0, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23340 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 4, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23341 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 4, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23342 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 4, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23343 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 4, 2, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23344 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 4, 4, 2, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23345 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 4, 4, 2, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23346 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 4, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23347 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 4, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23348 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 4, 2, 0, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23349 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 4, 2, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23350 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 2, 0, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23351 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 4, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23352 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 4, 4, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23353 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 4, 4, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23354 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 1, 4, 4, 2, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23355 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 1, 4, 4, 2, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23356 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 4, 4, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23357 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 4, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23358 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 4, 4, 2, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23359 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 4, 2, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0583
