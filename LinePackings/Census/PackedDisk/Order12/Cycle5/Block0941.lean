module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0941

private def images : List Nat := [
  0x611d355811a2046301d6120958494c20194128d79410e00194118937410a010487199584eca2015412197940ce2019411956741120010a848456b8c00015201051638c80020e448c56a840010465218f946961011033893b518a522cc950457c0c0512d4730099c0c251194758099c0c2bc0ce1024c22914a299601053740c80114273207aa6f2b41d5010d362848008ce941056de8a84ace450c56a8400184a922056d6ce1280661289746d220196128cfa4910a48483020a231d701142b51878a66e01142659c79a6b0950d01010e2315684a8e458c56a840100d274089ad98a008d0449457de8c201d63404dac90a1215401256638d0818027124962ef4858ce1024c2291412254019578388c14a17019157308a50046b2091a4d8e0224a854456b8c010104950cdbae0e0104861953746d41280441a8d83e5600888628d3b55d010144450cfbb650008065111163e920004652091a4d8e0424e450c56a8400115412197940ce1008e530d7a4910011941195674112008ce23117a49501008c428d79560e00910228d79518e0228a848456b8c0008048190b736540428e448c56a8400008c128d59410e1491401216530ce61154758099c0c20588a12195940ce1495401116638d09228a85c456b8c06128a758099c0c2a124a658098b8c215112019578388c42acc950457c0c012257019558388c031d6118958490a70206b54834cd8a019d023053b5148019d623051a494884848302ca231d5038d0120979514c7500430acd42e1242a8c95c457c0c051292658098b8c285cce1024c229140118a750099c0c201152650098b8c20124a650098b8c2128049190d83e96010487198b84ed48024675c834d58a3400440a4f53696010469214d83e960088ca29077de50140064124f53696120065125163e960388c128d7a4910942ce450c56a840a2acc448457c0c095c483020a231d562ace450458c8c0010c27418baa676048483020a231d50088e531078de924504a3024c23a170088a730c9ade12b2a8c448457c0c002a8c448457c0c0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37640 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 1, 3, 1, 0, 0, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37641 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 3, 1, 0, 0, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37642 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 3, 1, 0, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37643 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37644 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37645 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37646 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37647 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37648 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37649 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37650 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37651 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 3, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37652 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37653 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37654 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 1, 3, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37655 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 1, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37656 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 4, 1, 0, 1, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37657 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 1, 0, 1, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37658 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 3, 1, 0, 0, 1] 8 191 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37659 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 3, 1, 0, 0, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37660 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 1, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37661 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37662 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 3, 1, 0, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37663 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 3, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37664 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37665 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37666 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37667 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37668 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37669 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37670 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37671 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37672 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37673 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37674 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37675 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x3eb3445ca8512c76a261084311520983fa130841a60fe73115f26224892c773258ebe4c210a622c84c44e7260fe93115b26222d12c770188af831123c963b952c75e988ac431164062273124399a25bcd46a86a8d53c912e02225bc246a9e0896fc112da4215abb411efe823df4cad5e9f59a032b3b8656be4cad589959c532b5d6794498ea4a29caadb32b57c6f50d8d107f195ab23115d4622360c458817304b2e608e5a02b0ac04094805c27b79a4f0e8883653920ed4245a082bc7104aa7a11622d20ddb225535c168d202b7880ec24c3e52ac70cf98c495a1a18be313ee0578e18954f3169fe22bc7084aa6b00040c00081022d4603b0a201555d0c9b001609ac0020904402c07ddb40b00f40aaad000411),
      (96, 0xa5c45b3fced672f58cd53189fe7672b2866564f1516996a17a952768c67f9da4e57d49acf3f31a3465dc754aca7a9594ad2769fe4382647f3ce07dffb1900ae2f905c4e4ac4b35b898dc8a1db8c259ad04b35b6966b4d54698996f544f9f8c65bd6a1767a9caac907d26f04a8452d6822631404c627e96b4592d67d263141394c9296b4552d67c8aeca746a9e22bb2a602d68bf0f8170b37efb74f0576541e4cb1395590e16b95e811c9480d37a0474f03f3cb414c13dbc27615202bbb65d6a6bb98d3b18a0a4e17c6c574dbb702cc6e079e160bcdb4232b584e2533940d06c019b48b262e7b652d1cc44c25824a42f93225c04a85603f8ac082ad82545909aaac0d8954698298d005018109f3ff93e7e2a7cfc4),
      (45, 0xc0f63312884625260c4a081894323129243e2500607908c2d43b3997c6258b8c4b34581226762cd15d0e8aba1f15743c2ad7ba55af86aadeadd5bdb1ab7a5c625afcc4b811896ca312e1a625aa8c4b47d5bd61ab7b6a625ae0c4b64989686ab7a62625bccc4b8654304dab63db56c39aa1b50d3d435a7a8654f50c66a97cd3d40e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37676 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (7, 0x178313ef0d97328ad8bb2d53700092dc015da8039)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37677 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (12, 0xc69c278b170ac0927e145c2539b84ca5a2588c6f2f924dc100bd7d37099456b5d96a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37678 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37679 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0941
