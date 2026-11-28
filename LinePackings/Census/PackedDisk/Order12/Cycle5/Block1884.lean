module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1884

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75360 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] 6 62 w = true :=
  ⟨unpackHints 5 15 76 [
      (22, 0x64c041594e81914f25483a46a2ee0121a55a91726d3600878d14256874d4806466612acfcdb28d8806266233aab65007d080546c2332691a6764c041594e81914f257754806266612ad1ca78aa671600877d9424db29d9541100f6a0d0709c8a902a3ee0349a5bffe726b3600878d9425c4c9b080726a2342eb72548a902a3ee0349a5c00cb3080a262612a4fc5dfb38806266612a91d3c0b3080a262612a4fc5deb38806266612a91d3be92880a3ee233229124ba290293ee0341a5bbfb92880a3ee233229124ca290293ee0341a5bbfa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75361 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 7, 3, 0, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75362 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75363 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 3, 0, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (8, 0x202ccac66233969135c7300434256509146121888806514833ad363eb888806514833ad3646e99880659c812a91c6bd730043561650912472b7300435616509125040b300434dd45091045e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75364 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 3, 0, 7, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackHints 5 15 76 [
      (36, 0x8d14c11017920ce6401101c6ac2e464d2b9e558b0041515671912e2ee6455411017920ce62ea74d4c11017a20d070ea74d4c11017a20d070e964d54110177a0d070c434dd6600898d14246bd6455411017920ce64ef355d0600899d9424dc7142885008f9598697a36455411017920ce64e36455411017920ce64dc7300435a145091253d50300433a145091204068b0041515671912e4de75a15310136a04ad3518b0041515671912e4e0651d6310138204ac5e765a0e310159204ad3cc8b0041515671912e4f18b0041515671912e4f08b0041515671912e4ef142d5700cb4cd841d5cb300434dd45091045d675a15310136a04ad34a7300435616509124727301847560255a69cd9410144a410665a4f1789730043561650912460573004356165091246062315604dd4408d04f450104a359cc92215538d73004356165091247281280445612619d6f5bb0300434dd4509100363)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75365 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 7, 3, 0, 3, 0, 4, 1] 4 14 w = true :=
  ⟨unpackHints 5 15 76 [
      (5, 0x8d14c11017920ce64028b0041515671912e4dd9d9cc310158204ac5f514554600899d9c6e3eb6455411017920ce64f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75366 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75367 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 3, 0, 7, 3, 0, 3, 0, 4, 1] 11 2047 w = true :=
  ⟨unpackHints 5 15 76 [
      (19, 0x2024aabee2441a793306580434dd45091045de2028ab4582449e7a7b7338404424c22a974e8464c04359d45091045fd6540433a165091253e33384082eac222570df9010c274d8a442d53c033384082eac222570df800984748c855a15b9a1010c274d8a442d53c07010c274d8a442d527a18cc041315671914e51e64c04359d4509104600b4c04331d45091046056540433a165091253ea1208053e503329719981208053e503329719750110293d4c342979915)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75368 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 3, 0, 3, 0, 4, 1] 9 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75369 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 3, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75370 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 7, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75371 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 7, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75372 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 5, 7, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75373 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 5, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75374 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 7, 3, 0, 3, 0, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75375 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 5, 7, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75376 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75377 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 3, 0, 3, 0, 4, 1] 5 20 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75378 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 7, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75379 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 7, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75380 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75381 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 7, 3, 0, 3, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75382 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 3, 0, 3, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75383 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 7, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75384 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75385 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75386 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75387 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75388 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75389 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75390 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75391 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75392 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75393 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75394 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75395 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75396 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75397 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 6, 7, 3, 0, 3, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75398 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 6, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75399 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 6, 7, 3, 0, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1884
