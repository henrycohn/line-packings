module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30657 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30657_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30657Pattern row30657Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30657_13_start : Option (Grid 12) := box30657_13_startRows.map Grid.ofRows
private theorem box30657_13_start_eq : (some (angleStart row30657Pattern row30657Cuts (208590549928640, 208959985835573))) = box30657_13_start := by decide +kernel

private def box30657_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_start.bind (run row30657Orientation.signs 8 0x84a7a287a4b782b782ba73a9a4b85396))).map Grid.toRows)
private def box30657_13_gram0_run0 : Option (Grid 12) := box30657_13_gram0_run0Rows.map Grid.ofRows
private theorem box30657_13_gram0_run0_eq : (box30657_13_start.bind (run row30657Orientation.signs 8 0x84a7a287a4b782b782ba73a9a4b85396)) = box30657_13_gram0_run0 := by decide +kernel

private theorem box30657_13_gram0_run : box30657_13_start.bind (run row30657Orientation.signs 8 0x84a7a287a4b782b782ba73a9a4b85396) = box30657_13_gram0_run0 :=
  box30657_13_gram0_run0_eq

private def box30657_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_13_gram0_run0 0 0 6 7 (80599657819584) false).map Grid.toRows)
private def box30657_13_gram0_left : Option (Grid 12) := box30657_13_gram0_leftRows.map Grid.ofRows
private theorem box30657_13_gram0_left_eq : splitChild? row30657Orientation.signs box30657_13_gram0_run0 0 0 6 7 (80599657819584) false = box30657_13_gram0_left := by decide +kernel

private def box30657_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_13_gram0_run0 0 0 6 7 (80599657819584) true).map Grid.toRows)
private def box30657_13_gram0_right : Option (Grid 12) := box30657_13_gram0_rightRows.map Grid.ofRows
private theorem box30657_13_gram0_right_eq : splitChild? row30657Orientation.signs box30657_13_gram0_run0 0 0 6 7 (80599657819584) true = box30657_13_gram0_right := by decide +kernel

private def box30657_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram0_left.bind (run row30657Orientation.signs 4 0x63b9b37686b77386))).map Grid.toRows)
private def box30657_13_gram1_run0 : Option (Grid 12) := box30657_13_gram1_run0Rows.map Grid.ofRows
private theorem box30657_13_gram1_run0_eq : (box30657_13_gram0_left.bind (run row30657Orientation.signs 4 0x63b9b37686b77386)) = box30657_13_gram1_run0 := by decide +kernel

private theorem box30657_13_gram1_run : box30657_13_gram0_left.bind (run row30657Orientation.signs 4 0x63b9b37686b77386) = box30657_13_gram1_run0 :=
  box30657_13_gram1_run0_eq

private def box30657_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_13_gram1_run0 0 0 6 7 (54140974960956) false).map Grid.toRows)
private def box30657_13_gram1_left : Option (Grid 12) := box30657_13_gram1_leftRows.map Grid.ofRows
private theorem box30657_13_gram1_left_eq : splitChild? row30657Orientation.signs box30657_13_gram1_run0 0 0 6 7 (54140974960956) false = box30657_13_gram1_left := by decide +kernel

private def box30657_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_13_gram1_run0 0 0 6 7 (54140974960956) true).map Grid.toRows)
private def box30657_13_gram1_right : Option (Grid 12) := box30657_13_gram1_rightRows.map Grid.ofRows
private theorem box30657_13_gram1_right_eq : splitChild? row30657Orientation.signs box30657_13_gram1_run0 0 0 6 7 (54140974960956) true = box30657_13_gram1_right := by decide +kernel

private def box30657_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram1_left.bind (run row30657Orientation.signs 15 0x976376b963b7639797b673967693976373b863b7b397639797b6738697a3))).map Grid.toRows)
private def box30657_13_gram2_run0 : Option (Grid 12) := box30657_13_gram2_run0Rows.map Grid.ofRows
private theorem box30657_13_gram2_run0_eq : (box30657_13_gram1_left.bind (run row30657Orientation.signs 15 0x976376b963b7639797b673967693976373b863b7b397639797b6738697a3)) = box30657_13_gram2_run0 := by decide +kernel

private theorem box30657_13_gram2_run : box30657_13_gram1_left.bind (run row30657Orientation.signs 15 0x976376b963b7639797b673967693976373b863b7b397639797b6738697a3) = box30657_13_gram2_run0 :=
  box30657_13_gram2_run0_eq

def box30657_13_gram2 : Tree 12 := .close 15 0x976376b963b7639797b673967693976373b863b7b397639797b6738697a3
private theorem box30657_13_gram2_checked : box30657_13_gram2.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box30657_13_gram2_run (by decide +kernel)

private def box30657_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram1_right.bind (run row30657Orientation.signs 20 0x63b9a3b8b37660838073a07263b9a287b5a67386b376708263b973b8a6b786b782b7a687b376b276))).map Grid.toRows)
private def box30657_13_gram3_run0 : Option (Grid 12) := box30657_13_gram3_run0Rows.map Grid.ofRows
private theorem box30657_13_gram3_run0_eq : (box30657_13_gram1_right.bind (run row30657Orientation.signs 20 0x63b9a3b8b37660838073a07263b9a287b5a67386b376708263b973b8a6b786b782b7a687b376b276)) = box30657_13_gram3_run0 := by decide +kernel

private theorem box30657_13_gram3_run : box30657_13_gram1_right.bind (run row30657Orientation.signs 20 0x63b9a3b8b37660838073a07263b9a287b5a67386b376708263b973b8a6b786b782b7a687b376b276) = box30657_13_gram3_run0 :=
  box30657_13_gram3_run0_eq

private def box30657_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_13_gram3_run0 0 0 6 7 (67370316390270) false).map Grid.toRows)
private def box30657_13_gram3_left : Option (Grid 12) := box30657_13_gram3_leftRows.map Grid.ofRows
private theorem box30657_13_gram3_left_eq : splitChild? row30657Orientation.signs box30657_13_gram3_run0 0 0 6 7 (67370316390270) false = box30657_13_gram3_left := by decide +kernel

private def box30657_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_13_gram3_run0 0 0 6 7 (67370316390270) true).map Grid.toRows)
private def box30657_13_gram3_right : Option (Grid 12) := box30657_13_gram3_rightRows.map Grid.ofRows
private theorem box30657_13_gram3_right_eq : splitChild? row30657Orientation.signs box30657_13_gram3_run0 0 0 6 7 (67370316390270) true = box30657_13_gram3_right := by decide +kernel

private def box30657_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram3_left.bind (run row30657Orientation.signs 32 0x76323270732073b832b7b296b3767094907492a370b24051504163b950a9a3b832b7a0b7a287b29654867386b376b0769076709492a36083b073a073807370b290a27062405185ba50a9a3b882b732b764976397a287a9b695b6b5a6b29654867386b376927697a392a390a3b0836083a973a07380737082706285ba63b9a3b873b8a6b786b782b732b76497b39797b6b27697a3608380737062))).map Grid.toRows)
private def box30657_13_gram4_run0 : Option (Grid 12) := box30657_13_gram4_run0Rows.map Grid.ofRows
private theorem box30657_13_gram4_run0_eq : (box30657_13_gram3_left.bind (run row30657Orientation.signs 32 0x76323270732073b832b7b296b3767094907492a370b24051504163b950a9a3b832b7a0b7a287b29654867386b376b0769076709492a36083b073a073807370b290a27062405185ba50a9a3b882b732b764976397a287a9b695b6b5a6b29654867386b376927697a392a390a3b0836083a973a07380737082706285ba63b9a3b873b8a6b786b782b732b76497b39797b6b27697a3608380737062)) = box30657_13_gram4_run0 := by decide +kernel

private def box30657_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram4_run0.bind (run row30657Orientation.signs 32 0x76323270732073b832b7b296b3767094907492a370b24051504163b950a9a3b832b7a0b7a287b29654867386b376b0769076709492a36083b073a073807370b290a27062405185ba50a9a3b882b732b764976397a287a9b695b6))).map Grid.toRows)
private def box30657_13_gram4_run32 : Option (Grid 12) := box30657_13_gram4_run32Rows.map Grid.ofRows
private theorem box30657_13_gram4_run32_eq : (box30657_13_gram4_run0.bind (run row30657Orientation.signs 32 0x76323270732073b832b7b296b3767094907492a370b24051504163b950a9a3b832b7a0b7a287b29654867386b376b0769076709492a36083b073a073807370b290a27062405185ba50a9a3b882b732b764976397a287a9b695b6)) = box30657_13_gram4_run32 := by decide +kernel

private def box30657_13_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram4_run32.bind (run row30657Orientation.signs 13 0x76323270732073b832b7b296b3767094907492a370b240515041))).map Grid.toRows)
private def box30657_13_gram4_run64 : Option (Grid 12) := box30657_13_gram4_run64Rows.map Grid.ofRows
private theorem box30657_13_gram4_run64_eq : (box30657_13_gram4_run32.bind (run row30657Orientation.signs 13 0x76323270732073b832b7b296b3767094907492a370b240515041)) = box30657_13_gram4_run64 := by decide +kernel

private theorem box30657_13_gram4_run : box30657_13_gram3_left.bind (run row30657Orientation.signs 77 0x76323270732073b832b7b296b3767094907492a370b24051504163b950a9a3b832b7a0b7a287b29654867386b376b0769076709492a36083b073a073807370b290a27062405185ba50a9a3b882b732b764976397a287a9b695b6b5a6b29654867386b376927697a392a390a3b0836083a973a07380737082706285ba63b9a3b873b8a6b786b782b732b76497b39797b6b27697a3608380737062) = box30657_13_gram4_run64 :=
  run_from_eq row30657Orientation.signs 32 45 0x76323270732073b832b7b296b3767094907492a370b24051504163b950a9a3b832b7a0b7a287b29654867386b376b0769076709492a36083b073a073807370b290a27062405185ba50a9a3b882b732b764976397a287a9b695b6b5a6b29654867386b376927697a392a390a3b0836083a973a07380737082706285ba63b9a3b873b8a6b786b782b732b76497b39797b6b27697a3608380737062 box30657_13_gram4_run0_eq (run_from_eq row30657Orientation.signs 32 13 0x76323270732073b832b7b296b3767094907492a370b24051504163b950a9a3b832b7a0b7a287b29654867386b376b0769076709492a36083b073a073807370b290a27062405185ba50a9a3b882b732b764976397a287a9b695b6 box30657_13_gram4_run32_eq (box30657_13_gram4_run64_eq))

def box30657_13_gram4 : Tree 12 := .close 77 0x76323270732073b832b7b296b3767094907492a370b24051504163b950a9a3b832b7a0b7a287b29654867386b376b0769076709492a36083b073a073807370b290a27062405185ba50a9a3b882b732b764976397a287a9b695b6b5a6b29654867386b376927697a392a390a3b0836083a973a07380737082706285ba63b9a3b873b8a6b786b782b732b76497b39797b6b27697a3608380737062
private theorem box30657_13_gram4_checked : box30657_13_gram4.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box30657_13_gram4_run (by decide +kernel)

private def box30657_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram3_right.bind (run row30657Orientation.signs 32 0x706360727062709490749083608380724051709490a3a0735073986370b290a240515341a3b854865386b073507370b2534185ba75ba53a943a795b6b5a654867386b0737082706263b973b898b7a6b786b764b782b76497b39797b6b2769276))).map Grid.toRows)
private def box30657_13_gram5_run0 : Option (Grid 12) := box30657_13_gram5_run0Rows.map Grid.ofRows
private theorem box30657_13_gram5_run0_eq : (box30657_13_gram3_right.bind (run row30657Orientation.signs 32 0x706360727062709490749083608380724051709490a3a0735073986370b290a240515341a3b854865386b073507370b2534185ba75ba53a943a795b6b5a654867386b0737082706263b973b898b7a6b786b764b782b76497b39797b6b2769276)) = box30657_13_gram5_run0 := by decide +kernel

private def box30657_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram5_run0.bind (run row30657Orientation.signs 16 0x706360727062709490749083608380724051709490a3a0735073986370b290a2))).map Grid.toRows)
private def box30657_13_gram5_run32 : Option (Grid 12) := box30657_13_gram5_run32Rows.map Grid.ofRows
private theorem box30657_13_gram5_run32_eq : (box30657_13_gram5_run0.bind (run row30657Orientation.signs 16 0x706360727062709490749083608380724051709490a3a0735073986370b290a2)) = box30657_13_gram5_run32 := by decide +kernel

private theorem box30657_13_gram5_run : box30657_13_gram3_right.bind (run row30657Orientation.signs 48 0x706360727062709490749083608380724051709490a3a0735073986370b290a240515341a3b854865386b073507370b2534185ba75ba53a943a795b6b5a654867386b0737082706263b973b898b7a6b786b764b782b76497b39797b6b2769276) = box30657_13_gram5_run32 :=
  run_from_eq row30657Orientation.signs 32 16 0x706360727062709490749083608380724051709490a3a0735073986370b290a240515341a3b854865386b073507370b2534185ba75ba53a943a795b6b5a654867386b0737082706263b973b898b7a6b786b764b782b76497b39797b6b2769276 box30657_13_gram5_run0_eq (box30657_13_gram5_run32_eq)

def box30657_13_gram5 : Tree 12 := .close 48 0x706360727062709490749083608380724051709490a3a0735073986370b290a240515341a3b854865386b073507370b2534185ba75ba53a943a795b6b5a654867386b0737082706263b973b898b7a6b786b764b782b76497b39797b6b2769276
private theorem box30657_13_gram5_checked : box30657_13_gram5.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box30657_13_gram5_run (by decide +kernel)

def box30657_13_gram3 : Tree 12 := .split 20 0x63b9a3b8b37660838073a07263b9a287b5a67386b376708263b973b8a6b786b782b7a687b376b276 6 7 (67370316390270) box30657_13_gram4 box30657_13_gram5
private theorem box30657_13_gram3_checked : box30657_13_gram3.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30657_13_gram3_run box30657_13_gram3_left_eq box30657_13_gram3_right_eq box30657_13_gram4_checked box30657_13_gram5_checked

def box30657_13_gram1 : Tree 12 := .split 4 0x63b9b37686b77386 6 7 (54140974960956) box30657_13_gram2 box30657_13_gram3
private theorem box30657_13_gram1_checked : box30657_13_gram1.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30657_13_gram1_run box30657_13_gram1_left_eq box30657_13_gram1_right_eq box30657_13_gram2_checked box30657_13_gram3_checked

private theorem box30657_13_gram6_run : box30657_13_gram0_right.bind (run row30657Orientation.signs 0 0x0) = box30657_13_gram0_right :=
  run_from_zero row30657Orientation.signs 0 box30657_13_gram0_right

private def box30657_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_13_gram0_right 0 0 6 7 (107058340678212) false).map Grid.toRows)
private def box30657_13_gram6_left : Option (Grid 12) := box30657_13_gram6_leftRows.map Grid.ofRows
private theorem box30657_13_gram6_left_eq : splitChild? row30657Orientation.signs box30657_13_gram0_right 0 0 6 7 (107058340678212) false = box30657_13_gram6_left := by decide +kernel

private def box30657_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_13_gram0_right 0 0 6 7 (107058340678212) true).map Grid.toRows)
private def box30657_13_gram6_right : Option (Grid 12) := box30657_13_gram6_rightRows.map Grid.ofRows
private theorem box30657_13_gram6_right_eq : splitChild? row30657Orientation.signs box30657_13_gram0_right 0 0 6 7 (107058340678212) true = box30657_13_gram6_right := by decide +kernel

private def box30657_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram6_left.bind (run row30657Orientation.signs 3 0xb072708286b7))).map Grid.toRows)
private def box30657_13_gram7_run0 : Option (Grid 12) := box30657_13_gram7_run0Rows.map Grid.ofRows
private theorem box30657_13_gram7_run0_eq : (box30657_13_gram6_left.bind (run row30657Orientation.signs 3 0xb072708286b7)) = box30657_13_gram7_run0 := by decide +kernel

private theorem box30657_13_gram7_run : box30657_13_gram6_left.bind (run row30657Orientation.signs 3 0xb072708286b7) = box30657_13_gram7_run0 :=
  box30657_13_gram7_run0_eq

private def box30657_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_13_gram7_run0 0 0 6 7 (93828999248898) false).map Grid.toRows)
private def box30657_13_gram7_left : Option (Grid 12) := box30657_13_gram7_leftRows.map Grid.ofRows
private theorem box30657_13_gram7_left_eq : splitChild? row30657Orientation.signs box30657_13_gram7_run0 0 0 6 7 (93828999248898) false = box30657_13_gram7_left := by decide +kernel

private def box30657_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_13_gram7_run0 0 0 6 7 (93828999248898) true).map Grid.toRows)
private def box30657_13_gram7_right : Option (Grid 12) := box30657_13_gram7_rightRows.map Grid.ofRows
private theorem box30657_13_gram7_right_eq : splitChild? row30657Orientation.signs box30657_13_gram7_run0 0 0 6 7 (93828999248898) true = box30657_13_gram7_right := by decide +kernel

private def box30657_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram7_left.bind (run row30657Orientation.signs 32 0x607470636072706270514051713050a9a0b7b07671947094907490a36083a07380726072706254717051405171309175317571946083507380727062713091a5a17531757194709490a3608370b280724051713091753175a0657194709490a3b0736073507370b290a240515486538691a5a175a065b0736073507370b2a072706285ba75ba53a9a9b695b6b5a6738653866083b0738073708263b9a3b873b8a6b786b782b76497b397a68797b6b276))).map Grid.toRows)
private def box30657_13_gram8_run0 : Option (Grid 12) := box30657_13_gram8_run0Rows.map Grid.ofRows
private theorem box30657_13_gram8_run0_eq : (box30657_13_gram7_left.bind (run row30657Orientation.signs 32 0x607470636072706270514051713050a9a0b7b07671947094907490a36083a07380726072706254717051405171309175317571946083507380727062713091a5a17531757194709490a3608370b280724051713091753175a0657194709490a3b0736073507370b290a240515486538691a5a175a065b0736073507370b2a072706285ba75ba53a9a9b695b6b5a6738653866083b0738073708263b9a3b873b8a6b786b782b76497b397a68797b6b276)) = box30657_13_gram8_run0 := by decide +kernel

private def box30657_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram8_run0.bind (run row30657Orientation.signs 32 0x607470636072706270514051713050a9a0b7b07671947094907490a36083a07380726072706254717051405171309175317571946083507380727062713091a5a17531757194709490a3608370b280724051713091753175a0657194709490a3b0736073507370b290a2405154865386))).map Grid.toRows)
private def box30657_13_gram8_run32 : Option (Grid 12) := box30657_13_gram8_run32Rows.map Grid.ofRows
private theorem box30657_13_gram8_run32_eq : (box30657_13_gram8_run0.bind (run row30657Orientation.signs 32 0x607470636072706270514051713050a9a0b7b07671947094907490a36083a07380726072706254717051405171309175317571946083507380727062713091a5a17531757194709490a3608370b280724051713091753175a0657194709490a3b0736073507370b290a2405154865386)) = box30657_13_gram8_run32 := by decide +kernel

private def box30657_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram8_run32.bind (run row30657Orientation.signs 24 0x607470636072706270514051713050a9a0b7b07671947094907490a36083a07380726072706254717051405171309175))).map Grid.toRows)
private def box30657_13_gram8_run64 : Option (Grid 12) := box30657_13_gram8_run64Rows.map Grid.ofRows
private theorem box30657_13_gram8_run64_eq : (box30657_13_gram8_run32.bind (run row30657Orientation.signs 24 0x607470636072706270514051713050a9a0b7b07671947094907490a36083a07380726072706254717051405171309175)) = box30657_13_gram8_run64 := by decide +kernel

private theorem box30657_13_gram8_run : box30657_13_gram7_left.bind (run row30657Orientation.signs 88 0x607470636072706270514051713050a9a0b7b07671947094907490a36083a07380726072706254717051405171309175317571946083507380727062713091a5a17531757194709490a3608370b280724051713091753175a0657194709490a3b0736073507370b290a240515486538691a5a175a065b0736073507370b2a072706285ba75ba53a9a9b695b6b5a6738653866083b0738073708263b9a3b873b8a6b786b782b76497b397a68797b6b276) = box30657_13_gram8_run64 :=
  run_from_eq row30657Orientation.signs 32 56 0x607470636072706270514051713050a9a0b7b07671947094907490a36083a07380726072706254717051405171309175317571946083507380727062713091a5a17531757194709490a3608370b280724051713091753175a0657194709490a3b0736073507370b290a240515486538691a5a175a065b0736073507370b2a072706285ba75ba53a9a9b695b6b5a6738653866083b0738073708263b9a3b873b8a6b786b782b76497b397a68797b6b276 box30657_13_gram8_run0_eq (run_from_eq row30657Orientation.signs 32 24 0x607470636072706270514051713050a9a0b7b07671947094907490a36083a07380726072706254717051405171309175317571946083507380727062713091a5a17531757194709490a3608370b280724051713091753175a0657194709490a3b0736073507370b290a2405154865386 box30657_13_gram8_run32_eq (box30657_13_gram8_run64_eq))

def box30657_13_gram8 : Tree 12 := .close 88 0x607470636072706270514051713050a9a0b7b07671947094907490a36083a07380726072706254717051405171309175317571946083507380727062713091a5a17531757194709490a3608370b280724051713091753175a0657194709490a3b0736073507370b290a240515486538691a5a175a065b0736073507370b2a072706285ba75ba53a9a9b695b6b5a6738653866083b0738073708263b9a3b873b8a6b786b782b76497b397a68797b6b276
private theorem box30657_13_gram8_checked : box30657_13_gram8.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box30657_13_gram8_run (by decide +kernel)

private def box30657_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram7_right.bind (run row30657Orientation.signs 32 0x63a973865386b073607370b2b3a8a386b07370b263a9b07370b2b3a8a386b07363a9b3a8528752a6a386738685ba75ba63a9a2875287a9b6b5a67082a6b786b764b782b7b397a68797b67586b276))).map Grid.toRows)
private def box30657_13_gram9_run0 : Option (Grid 12) := box30657_13_gram9_run0Rows.map Grid.ofRows
private theorem box30657_13_gram9_run0_eq : (box30657_13_gram7_right.bind (run row30657Orientation.signs 32 0x63a973865386b073607370b2b3a8a386b07370b263a9b07370b2b3a8a386b07363a9b3a8528752a6a386738685ba75ba63a9a2875287a9b6b5a67082a6b786b764b782b7b397a68797b67586b276)) = box30657_13_gram9_run0 := by decide +kernel

private def box30657_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram9_run0.bind (run row30657Orientation.signs 7 0x63a973865386b073607370b2b3a8))).map Grid.toRows)
private def box30657_13_gram9_run32 : Option (Grid 12) := box30657_13_gram9_run32Rows.map Grid.ofRows
private theorem box30657_13_gram9_run32_eq : (box30657_13_gram9_run0.bind (run row30657Orientation.signs 7 0x63a973865386b073607370b2b3a8)) = box30657_13_gram9_run32 := by decide +kernel

private theorem box30657_13_gram9_run : box30657_13_gram7_right.bind (run row30657Orientation.signs 39 0x63a973865386b073607370b2b3a8a386b07370b263a9b07370b2b3a8a386b07363a9b3a8528752a6a386738685ba75ba63a9a2875287a9b6b5a67082a6b786b764b782b7b397a68797b67586b276) = box30657_13_gram9_run32 :=
  run_from_eq row30657Orientation.signs 32 7 0x63a973865386b073607370b2b3a8a386b07370b263a9b07370b2b3a8a386b07363a9b3a8528752a6a386738685ba75ba63a9a2875287a9b6b5a67082a6b786b764b782b7b397a68797b67586b276 box30657_13_gram9_run0_eq (box30657_13_gram9_run32_eq)

private def box30657_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_13_gram9_run32 0 0 6 7 (100443669963555) false).map Grid.toRows)
private def box30657_13_gram9_left : Option (Grid 12) := box30657_13_gram9_leftRows.map Grid.ofRows
private theorem box30657_13_gram9_left_eq : splitChild? row30657Orientation.signs box30657_13_gram9_run32 0 0 6 7 (100443669963555) false = box30657_13_gram9_left := by decide +kernel

private def box30657_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_13_gram9_run32 0 0 6 7 (100443669963555) true).map Grid.toRows)
private def box30657_13_gram9_right : Option (Grid 12) := box30657_13_gram9_rightRows.map Grid.ofRows
private theorem box30657_13_gram9_right_eq : splitChild? row30657Orientation.signs box30657_13_gram9_run32 0 0 6 7 (100443669963555) true = box30657_13_gram9_right := by decide +kernel

private def box30657_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram9_left.bind (run row30657Orientation.signs 32 0x804280324051504132a9a3b8b39884a74297a287a9b698a65486a3869276806560836073507370b240b2532085ba75ba63b963a932a9a3b8a9b798b7a6b786b7a4b782b742b7b4976497b39797b6a38673865386b576b2769276b073507370b2))).map Grid.toRows)
private def box30657_13_gram10_run0 : Option (Grid 12) := box30657_13_gram10_run0Rows.map Grid.ofRows
private theorem box30657_13_gram10_run0_eq : (box30657_13_gram9_left.bind (run row30657Orientation.signs 32 0x804280324051504132a9a3b8b39884a74297a287a9b698a65486a3869276806560836073507370b240b2532085ba75ba63b963a932a9a3b8a9b798b7a6b786b7a4b782b742b7b4976497b39797b6a38673865386b576b2769276b073507370b2)) = box30657_13_gram10_run0 := by decide +kernel

private def box30657_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram10_run0.bind (run row30657Orientation.signs 16 0x804280324051504132a9a3b8b39884a74297a287a9b698a65486a38692768065))).map Grid.toRows)
private def box30657_13_gram10_run32 : Option (Grid 12) := box30657_13_gram10_run32Rows.map Grid.ofRows
private theorem box30657_13_gram10_run32_eq : (box30657_13_gram10_run0.bind (run row30657Orientation.signs 16 0x804280324051504132a9a3b8b39884a74297a287a9b698a65486a38692768065)) = box30657_13_gram10_run32 := by decide +kernel

private theorem box30657_13_gram10_run : box30657_13_gram9_left.bind (run row30657Orientation.signs 48 0x804280324051504132a9a3b8b39884a74297a287a9b698a65486a3869276806560836073507370b240b2532085ba75ba63b963a932a9a3b8a9b798b7a6b786b7a4b782b742b7b4976497b39797b6a38673865386b576b2769276b073507370b2) = box30657_13_gram10_run32 :=
  run_from_eq row30657Orientation.signs 32 16 0x804280324051504132a9a3b8b39884a74297a287a9b698a65486a3869276806560836073507370b240b2532085ba75ba63b963a932a9a3b8a9b798b7a6b786b7a4b782b742b7b4976497b39797b6a38673865386b576b2769276b073507370b2 box30657_13_gram10_run0_eq (box30657_13_gram10_run32_eq)

def box30657_13_gram10 : Tree 12 := .close 48 0x804280324051504132a9a3b8b39884a74297a287a9b698a65486a3869276806560836073507370b240b2532085ba75ba63b963a932a9a3b8a9b798b7a6b786b7a4b782b742b7b4976497b39797b6a38673865386b576b2769276b073507370b2
private theorem box30657_13_gram10_checked : box30657_13_gram10.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box30657_13_gram10_run (by decide +kernel)

private def box30657_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram9_right.bind (run row30657Orientation.signs 32 0x206560835073805380727062605280325041532085ba75ba63a953a932a95287a9b695b6b5a652a65486a386738692766073507370b240b2532085ba75ba63a932a9a9b7a6b786b764b782b742b7b4976497b09797b6b576b2769276b0737062))).map Grid.toRows)
private def box30657_13_gram11_run0 : Option (Grid 12) := box30657_13_gram11_run0Rows.map Grid.ofRows
private theorem box30657_13_gram11_run0_eq : (box30657_13_gram9_right.bind (run row30657Orientation.signs 32 0x206560835073805380727062605280325041532085ba75ba63a953a932a95287a9b695b6b5a652a65486a386738692766073507370b240b2532085ba75ba63a932a9a9b7a6b786b764b782b742b7b4976497b09797b6b576b2769276b0737062)) = box30657_13_gram11_run0 := by decide +kernel

private def box30657_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram11_run0.bind (run row30657Orientation.signs 16 0x206560835073805380727062605280325041532085ba75ba63a953a932a95287))).map Grid.toRows)
private def box30657_13_gram11_run32 : Option (Grid 12) := box30657_13_gram11_run32Rows.map Grid.ofRows
private theorem box30657_13_gram11_run32_eq : (box30657_13_gram11_run0.bind (run row30657Orientation.signs 16 0x206560835073805380727062605280325041532085ba75ba63a953a932a95287)) = box30657_13_gram11_run32 := by decide +kernel

private theorem box30657_13_gram11_run : box30657_13_gram9_right.bind (run row30657Orientation.signs 48 0x206560835073805380727062605280325041532085ba75ba63a953a932a95287a9b695b6b5a652a65486a386738692766073507370b240b2532085ba75ba63a932a9a9b7a6b786b764b782b742b7b4976497b09797b6b576b2769276b0737062) = box30657_13_gram11_run32 :=
  run_from_eq row30657Orientation.signs 32 16 0x206560835073805380727062605280325041532085ba75ba63a953a932a95287a9b695b6b5a652a65486a386738692766073507370b240b2532085ba75ba63a932a9a9b7a6b786b764b782b742b7b4976497b09797b6b576b2769276b0737062 box30657_13_gram11_run0_eq (box30657_13_gram11_run32_eq)

def box30657_13_gram11 : Tree 12 := .close 48 0x206560835073805380727062605280325041532085ba75ba63a953a932a95287a9b695b6b5a652a65486a386738692766073507370b240b2532085ba75ba63a932a9a9b7a6b786b764b782b742b7b4976497b09797b6b576b2769276b0737062
private theorem box30657_13_gram11_checked : box30657_13_gram11.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box30657_13_gram11_run (by decide +kernel)

def box30657_13_gram9 : Tree 12 := .split 39 0x63a973865386b073607370b2b3a8a386b07370b263a9b07370b2b3a8a386b07363a9b3a8528752a6a386738685ba75ba63a9a2875287a9b6b5a67082a6b786b764b782b7b397a68797b67586b276 6 7 (100443669963555) box30657_13_gram10 box30657_13_gram11
private theorem box30657_13_gram9_checked : box30657_13_gram9.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box30657_13_gram9_run box30657_13_gram9_left_eq box30657_13_gram9_right_eq box30657_13_gram10_checked box30657_13_gram11_checked

def box30657_13_gram7 : Tree 12 := .split 3 0xb072708286b7 6 7 (93828999248898) box30657_13_gram8 box30657_13_gram9
private theorem box30657_13_gram7_checked : box30657_13_gram7.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box30657_13_gram7_run box30657_13_gram7_left_eq box30657_13_gram7_right_eq box30657_13_gram8_checked box30657_13_gram9_checked

private def box30657_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram6_right.bind (run row30657Orientation.signs 32 0x81a631a66185a17581757162213063a932a931a66185a17581757162213031a66185a17581757162213031a6a3866185a17581757162213063a932a931a6a386618581636185816363a931a6a38691a56185a1758175816363a9a9b692a6a38671b4a6b797b6a68576858675b175618485ba75ba64b795b67586b576))).map Grid.toRows)
private def box30657_13_gram12_run0 : Option (Grid 12) := box30657_13_gram12_run0Rows.map Grid.ofRows
private theorem box30657_13_gram12_run0_eq : (box30657_13_gram6_right.bind (run row30657Orientation.signs 32 0x81a631a66185a17581757162213063a932a931a66185a17581757162213031a66185a17581757162213031a6a3866185a17581757162213063a932a931a6a386618581636185816363a931a6a38691a56185a1758175816363a9a9b692a6a38671b4a6b797b6a68576858675b175618485ba75ba64b795b67586b576)) = box30657_13_gram12_run0 := by decide +kernel

private def box30657_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram12_run0.bind (run row30657Orientation.signs 30 0x81a631a66185a17581757162213063a932a931a66185a17581757162213031a66185a17581757162213031a6a3866185a17581757162213063a932a9))).map Grid.toRows)
private def box30657_13_gram12_run32 : Option (Grid 12) := box30657_13_gram12_run32Rows.map Grid.ofRows
private theorem box30657_13_gram12_run32_eq : (box30657_13_gram12_run0.bind (run row30657Orientation.signs 30 0x81a631a66185a17581757162213063a932a931a66185a17581757162213031a66185a17581757162213031a6a3866185a17581757162213063a932a9)) = box30657_13_gram12_run32 := by decide +kernel

private theorem box30657_13_gram12_run : box30657_13_gram6_right.bind (run row30657Orientation.signs 62 0x81a631a66185a17581757162213063a932a931a66185a17581757162213031a66185a17581757162213031a6a3866185a17581757162213063a932a931a6a386618581636185816363a931a6a38691a56185a1758175816363a9a9b692a6a38671b4a6b797b6a68576858675b175618485ba75ba64b795b67586b576) = box30657_13_gram12_run32 :=
  run_from_eq row30657Orientation.signs 32 30 0x81a631a66185a17581757162213063a932a931a66185a17581757162213031a66185a17581757162213031a6a3866185a17581757162213063a932a931a6a386618581636185816363a931a6a38691a56185a1758175816363a9a9b692a6a38671b4a6b797b6a68576858675b175618485ba75ba64b795b67586b576 box30657_13_gram12_run0_eq (box30657_13_gram12_run32_eq)

private def box30657_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_13_gram12_run32 0 0 6 7 (118622716783827) false).map Grid.toRows)
private def box30657_13_gram12_left : Option (Grid 12) := box30657_13_gram12_leftRows.map Grid.ofRows
private theorem box30657_13_gram12_left_eq : splitChild? row30657Orientation.signs box30657_13_gram12_run32 0 0 6 7 (118622716783827) false = box30657_13_gram12_left := by decide +kernel

private def box30657_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_13_gram12_run32 0 0 6 7 (118622716783827) true).map Grid.toRows)
private def box30657_13_gram12_right : Option (Grid 12) := box30657_13_gram12_rightRows.map Grid.ofRows
private theorem box30657_13_gram12_right_eq : splitChild? row30657Orientation.signs box30657_13_gram12_run32 0 0 6 7 (118622716783827) true = box30657_13_gram12_right := by decide +kernel

private def box30657_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram12_left.bind (run row30657Orientation.signs 32 0x76212130312021b7b196318661a5a195b1758175719491747162213063a932a992a6a3863186817691a5618581757194a1747162213063a932a9a287a9b6a3863186927691a56185a17581757194a9b27162213063a932a9a9b7a6b786b782b797b631a6b2766185817571622130))).map Grid.toRows)
private def box30657_13_gram13_run0 : Option (Grid 12) := box30657_13_gram13_run0Rows.map Grid.ofRows
private theorem box30657_13_gram13_run0_eq : (box30657_13_gram12_left.bind (run row30657Orientation.signs 32 0x76212130312021b7b196318661a5a195b1758175719491747162213063a932a992a6a3863186817691a5618581757194a1747162213063a932a9a287a9b6a3863186927691a56185a17581757194a9b27162213063a932a9a9b7a6b786b782b797b631a6b2766185817571622130)) = box30657_13_gram13_run0 := by decide +kernel

private def box30657_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram13_run0.bind (run row30657Orientation.signs 23 0x76212130312021b7b196318661a5a195b1758175719491747162213063a932a992a6a3863186817691a561858175))).map Grid.toRows)
private def box30657_13_gram13_run32 : Option (Grid 12) := box30657_13_gram13_run32Rows.map Grid.ofRows
private theorem box30657_13_gram13_run32_eq : (box30657_13_gram13_run0.bind (run row30657Orientation.signs 23 0x76212130312021b7b196318661a5a195b1758175719491747162213063a932a992a6a3863186817691a561858175)) = box30657_13_gram13_run32 := by decide +kernel

private theorem box30657_13_gram13_run : box30657_13_gram12_left.bind (run row30657Orientation.signs 55 0x76212130312021b7b196318661a5a195b1758175719491747162213063a932a992a6a3863186817691a5618581757194a1747162213063a932a9a287a9b6a3863186927691a56185a17581757194a9b27162213063a932a9a9b7a6b786b782b797b631a6b2766185817571622130) = box30657_13_gram13_run32 :=
  run_from_eq row30657Orientation.signs 32 23 0x76212130312021b7b196318661a5a195b1758175719491747162213063a932a992a6a3863186817691a5618581757194a1747162213063a932a9a287a9b6a3863186927691a56185a17581757194a9b27162213063a932a9a9b7a6b786b782b797b631a6b2766185817571622130 box30657_13_gram13_run0_eq (box30657_13_gram13_run32_eq)

def box30657_13_gram13 : Tree 12 := .close 55 0x76212130312021b7b196318661a5a195b1758175719491747162213063a932a992a6a3863186817691a5618581757194a1747162213063a932a9a287a9b6a3863186927691a56185a17581757194a9b27162213063a932a9a9b7a6b786b782b797b631a6b2766185817571622130
private theorem box30657_13_gram13_checked : box30657_13_gram13.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box30657_13_gram13_run (by decide +kernel)

private def box30657_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_13_gram12_right.bind (run row30657Orientation.signs 32 0x7195917597659174715471622130312075ba32a9a3b8b398a9b798b754b75497a28797b695b675b63186b5769276827681766185987586758175976571622130))).map Grid.toRows)
private def box30657_13_gram14_run0 : Option (Grid 12) := box30657_13_gram14_run0Rows.map Grid.ofRows
private theorem box30657_13_gram14_run0_eq : (box30657_13_gram12_right.bind (run row30657Orientation.signs 32 0x7195917597659174715471622130312075ba32a9a3b8b398a9b798b754b75497a28797b695b675b63186b5769276827681766185987586758175976571622130)) = box30657_13_gram14_run0 := by decide +kernel

private theorem box30657_13_gram14_run : box30657_13_gram12_right.bind (run row30657Orientation.signs 32 0x7195917597659174715471622130312075ba32a9a3b8b398a9b798b754b75497a28797b695b675b63186b5769276827681766185987586758175976571622130) = box30657_13_gram14_run0 :=
  box30657_13_gram14_run0_eq

def box30657_13_gram14 : Tree 12 := .close 32 0x7195917597659174715471622130312075ba32a9a3b8b398a9b798b754b75497a28797b695b675b63186b5769276827681766185987586758175976571622130
private theorem box30657_13_gram14_checked : box30657_13_gram14.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box30657_13_gram14_run (by decide +kernel)

def box30657_13_gram12 : Tree 12 := .split 62 0x81a631a66185a17581757162213063a932a931a66185a17581757162213031a66185a17581757162213031a6a3866185a17581757162213063a932a931a6a386618581636185816363a931a6a38691a56185a1758175816363a9a9b692a6a38671b4a6b797b6a68576858675b175618485ba75ba64b795b67586b576 6 7 (118622716783827) box30657_13_gram13 box30657_13_gram14
private theorem box30657_13_gram12_checked : box30657_13_gram12.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box30657_13_gram12_run box30657_13_gram12_left_eq box30657_13_gram12_right_eq box30657_13_gram13_checked box30657_13_gram14_checked

def box30657_13_gram6 : Tree 12 := .split 0 0x0 6 7 (107058340678212) box30657_13_gram7 box30657_13_gram12
private theorem box30657_13_gram6_checked : box30657_13_gram6.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30657_13_gram6_run box30657_13_gram6_left_eq box30657_13_gram6_right_eq box30657_13_gram7_checked box30657_13_gram12_checked

def box30657_13_gram0 : Tree 12 := .split 8 0x84a7a287a4b782b782ba73a9a4b85396 6 7 (80599657819584) box30657_13_gram1 box30657_13_gram6
private theorem box30657_13_gram0_checked : box30657_13_gram0.checkToFrom row30657Orientation.signs (fun _ => false) box30657_13_start = true :=
  Tree.checkToFrom_split_eq box30657_13_gram0_run box30657_13_gram0_left_eq box30657_13_gram0_right_eq box30657_13_gram1_checked box30657_13_gram6_checked

def box30657_13 : CoherenceTree 12 := .box box30657_13_gram0

theorem box30657_13_checked : box30657_13.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30657Pattern) (s := row30657Orientation.signs) (cuts := row30657Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30657_13_gram0)
    box30657_13_start_eq box30657_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
