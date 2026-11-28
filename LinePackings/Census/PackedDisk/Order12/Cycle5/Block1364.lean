module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1364

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54560 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 9, 8, 4, 0, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (24, 0x7009030af45224d2cb27009030af45224d2cb941a0a102d5711936ae441a0a10296711936aafa805661232429e7b6b412aa6012134b1d7b02b5522023053b38c8c6be5522023053b38c8c6af5326023855b40c8d4e2819c810256611542d6a75a60230d1a284863bb75a60230d1a284863b741a0a102937119669eb75a60230d1a284868da75a60230d1a284868d240950302d3611d5e996819c810256611542d6890817a21ec22a271d5790817a21ec22a271d5f90817a21ec22a271d665326023855b40c8d283a081642a2e23267667e03aa23408dbc90a8c5104ea23388dbc10a8797)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54561 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 9, 8, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54562 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 9, 8, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54563 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 9, 8, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54564 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 9, 8, 4, 0, 7, 5, 2, 0, 1] 4 11 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x999c40099782154935e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54565 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 9, 8, 4, 0, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (44, 0x8090e302d451193b19d8090e302d451193b1a241a0a102d5711936ae241a0a10296711936ab175660230d1b2848697c12aa6012134b1d7b02d5466023055b38c8c732142a4019499b9964f71142a4019499b99634365326023855b40c8d28490950302b6611c9eb1104ea23388dbc10a8794532c023853ac0c8d23090950302b6611c9eb1041a0a102d5711936adf14aa0341574b88c57be9901563922342eb5be69901563922342eb5be79901563922342eb5df6890165326233aa90fd4890165326233aa90fd5890165326233aa90fd3546e023053ab8c8c68974ee0230d1a284863a8490179b22612a8fe43533282012177a91226d389013b312233aab4bf789013b312233aab4bf812aa6012134b1d7b02c79017a2a223326909ad79017a2a223326909aa79017a2a223326909af61a0400a969214faca0919c8102966115131a07a057a49a0341658fd67a057a49a0341658fda7901692aa61220d932889017a29e61224d9b1a89017a29e61224d9b187a05492ac60119127127a056a2a2601193371504ea23388dbc10a87709808e30acc5221513379808e30acc52215133d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54566 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 9, 8, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54567 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 8, 4, 0, 7, 5, 2, 0, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54568 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 8, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54569 : ∃ w, groupOk (mkPar 12 5) tab12 300 [10, 8, 4, 0, 7, 5, 2, 0, 1] 11 2047 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x342c40098f92154ad14)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54570 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 4, 0, 7, 5, 2, 0, 1] 11 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54571 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 5, 2, 0, 1] 9 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54572 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 2, 0, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54573 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54574 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54575 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54576 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54577 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54578 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54579 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54580 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54581 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54582 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54583 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54584 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54585 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54586 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54587 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54588 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54589 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54590 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54591 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54592 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54593 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54594 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54595 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54596 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54597 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54598 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54599 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1364
