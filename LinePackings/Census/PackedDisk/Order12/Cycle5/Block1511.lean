module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1511

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60440 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (8, 0x658c40522812a4fc5dfb398021a145091246fb758c40326812a91d3c0658c40522812a4fc5deb3280219d25091045deb398021a145091253be758c40326812a91d008758c40326812a91d3be)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60441 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x64c4403aa8342eb7254)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60442 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (3, 0xbc8755ba074b080709c8d8440326833aab650064dc02095781914f254)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60443 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (4, 0x64c4403aa8342eb70afb4deaa08056a0d0709c9b1c02095781914f0afa34775c2474b8807523)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60444 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60445 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] 8 255 w = true :=
  ⟨unpackHints 5 15 76 [
      (4, 0xb38c40326812a91c6fc65a80219d25091045df7598021a145091253c0b38c40326812a91c6fb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60446 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 2, 0, 1, 0, 3, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60447 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (11, 0x6126eb015581848c8076126eb015581848c809b398021a145091246e275886042aa1224d76f174c0c2592255227c9d0201ccb08d3a291173747540c24d2255a27cbb6010525518885de7c549b398021a14509124ff8201d0b184bac90df0fa7540c24d2255a27cbb5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60448 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (10, 0x2398ab0214408d2578f7558021a165091247208d0f69b1434b880d89a8d0f69b1434b880d8be7558021a165091250328d0f69b1434b880d8e98d0f69b1434b880d8c2b4d80219d45091045d243c4604aec242abf8007540c24d2255a27cb88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60449 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (9, 0x5440c2566675d23404ba44f69b1434b880d8eaa44f69b1434b880d87cb45802095571912e4f6ab80c24d2255a27cb7d64dc02095781914f2507400c2552255a67da94855b2b98057a04ad493855b2b98057a04adef4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60450 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 5, 2, 0, 1, 0, 3, 1] 3 6 w = true :=
  ⟨unpackHints 5 15 76 [
      (6, 0x9c4f6ab1434b880e1f67d80a24e26655231a8bb4deaa08056a0d0709b7540c24d2255a27ca5b8a80c2566675d2340848a80c2566675d23407e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60451 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60452 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 3, 0, 5, 2, 0, 1, 0, 3, 1] 7 127 w = true :=
  ⟨unpackHints 5 15 76 [
      (14, 0x9d9eaa08056a0d0709ab45802095571912e4f764dc02095781914f251855b2b98057a04ad489855b2b98057a04adeea9d980219d45091045d46100a1522644aeff6e42328eb015381848c73e7598021a145091246e3b308603a6a1221575be011ccb08d3a291173717598021a145091253a87598021a14509124ff9011d0b184bac90df0f7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60453 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 5, 2, 0, 1, 0, 3, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60454 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60455 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 5, 2, 0, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60456 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 3, 0, 5, 2, 0, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60457 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 3, 0, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60458 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 5, 2, 0, 1, 0, 3, 1] 10 766 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x61015b4e2672d23276f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60459 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 1, 0, 3, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60460 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 3, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60461 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 5, 2, 0, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60462 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 1, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60463 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60464 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60465 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60466 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60467 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60468 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60469 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60470 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60471 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60472 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60473 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60474 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60475 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60476 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60477 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60478 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60479 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1511
