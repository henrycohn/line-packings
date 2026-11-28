module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0212

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 6, 3, 0, 3, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 3, 0, 3, 2, 1, 1, 0, 0] 9 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 2, 1, 1, 0, 0] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 2, 1, 1, 0, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 1, 1, 0, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackHints 5 15 76 [
      (3, 0x1046549898d2ce8634010c25490dac2ce063540804859477ca8c8bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 1 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x624877a8407888)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (8, 0x300447590dac24a92501180e44891a2acc8dfa100c4759898d24a0635010465490dac2ce125101048650cb9bad098df008864414fbca8c9251008c4441cb9da8c12501008833991bd24a18df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x8c4651cb9da088635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (6, 0x33840855899d9440dfa010c26514fbca0812501208054a0dad9c618df5104095d898d1c6f5d112004859477ca8c98df01046549898d2ce9250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (6, 0x31002651cb9da089251138c08550dbc9448de9100ce44a055d6cc0de930804759898d24a1251118047590dac24a863411006441cb9da8c0634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 6 w = true :=
  ⟨unpackHints 5 15 76 [
      (3, 0x10464414fbca8c8635010c26514fbca0806341208054a0dad9c60bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackHints 5 15 76 [
      (3, 0x104662a8f4c6768634010c242a0f6d6760635408045424d3bef48bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (8, 0x1008642a0f6d6761251200465224d7de349251008c4732c95ceb08635008c443a0b6d6f2925010088331d15ceb698df01844722cd5ce3412503080e412516dd750dfa1100861a8b8ddf218df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x184463a8b4c6f20635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (2, 0x35a5a0341e5788b00000231433be087889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (12, 0x8865224d7de34924d0104a331c99dab096890104a331c99dab096a7008c4722cd5ce34124f1008861a8b8ddf218de201cc30a175d5334dc223140b3a833c6484e130184443a0b6d6f2c5c201046532497deb045c2231c0b2a671a6b0cdc20104a331c99dab08ad600044331c95ceb0805e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (9, 0x3004443a0b6d6f292271180c221577ca348619100c463a8b4c6f206335008264a874c6cec67b1100a321cd9da344681008c4732c95ceb0876e100c8742c55ce8c0d94008c464a895c6ce85a0110083398b8d2f20741)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 14 w = true :=
  ⟨unpackHints 5 15 76 [
      (5, 0x104642a0f6d676133e01048331d15ceb6930c0104642a0f6d676076e00080532433be08000b01048331d15ceb68746)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (13, 0x8865218f8d276bbe9010cc1290fbcab04727010cc1290fbcab0472b008c4821cd5d676199e0090481a4b6ddf4999d201cc30a175d5334dc723140b3a833c6484d9323140b3a833c6484dc32014c119177ca34cf2f231c0b2a671a6b0cdc4011c062a671a6b083ca0104c3390bac2f2c6bd000443390b6c2b2836b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackHints 5 15 76 [
      (58, 0x18827418b4cef44af22014c119177ca34b2ad2014c119177ca34b2c3008865218f8d276e4032014c119177ca349db02014c119177ca349dbd0104c551077cad0198f10146239898d2f26402008864414d7caf498e10104c551077cad0199b0104c551077cad0198910146239898d2f26915008864414d7caf4934b0104c551077cad019972028a119176c1f297a31200a950c56c2ce40251200a950c56c2ce402e2014c119177ca348d5e0104a650c99bad0996f0104a650c99bad099750104a650c99bad099630104a650c99bad0996c231c0b2a671a6b0cd87100c82298f8d276f5bd0118271acb4ce3464ee3008e1214d8d276c7283008e1214d8d276c606018448390b6caf4cb4c231c0b2a671a6b0cdb73004e231498d2f245f6011c262ac74ceb0e4ef100c82298f8d2769239100883398b8d2f2123800046231497cab00559100c82298f8d2769209100883398b8d2f213070114063a833c64803c700046231497cab0036104006748834b28a0407001441190d7ca34833604006748834b28a0406201cc120d75cab0114a231c0b2a671a6b0cd782018a120d7ac26e0d0850916010d56c1f2dfe65090c010d77ca34e2932018a120d7ac26e0d5823a0062aa71a6f2dd625080c450c57cad072452018a120d7ac26e1d9e018448390b6caf4d3e12018a120d7ac26e1da401a041290f6d2f253ea201cc120d75cab039a32018a120d7ac26e1c85018447510b6c2d2c5eb2018a120d7ac26e1ca801a041290f6d2f26980)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (44, 0x1046531117d2f23d3e2014c119177ca34bd3f20154119176c1f296f201046531117d2f230ec01046531117d2f21d6a010465510f6cad016f112004950cd5c2ce375320154119176c1f28b112014c119177ca348d5201048650d35bad09af04d563bcda0341e56ef973080b41433ce8839a04d563bcda0341e56cc173080b41433ce8839a102563acda0341e5052d03080a39433c648014300806520919b2ae84590008a119156c1f2808e30048231517d2f245e20114263a893c6f2507c100ce229914ceb692b11008a339934c6f412ad00806548914b28e840003080a39433c6480142000462290f6cab0008d50804450cf6cad05f9f73080b41433ce8839a250804450cf6cad05f9c73080b41433ce8839a401046531117d2f20d5140a54010d75b9b0b76b4d563bcda0341e56faf50804450cf6cad05f9865880a39433c6481aec9d523bc560339a5376b73080b41433ce8839a3010465510f6cad00b0f010c2732095d6f2ccc6acd23bc560339a53a84201cc30a175d5334dc101046531117d2f24e4f00004120cd5c26e00020104a339156c2f2c6fa00080639433c648002a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0212
