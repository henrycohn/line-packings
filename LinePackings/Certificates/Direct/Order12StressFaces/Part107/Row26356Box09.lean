module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26356 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26356_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26356Pattern row26356Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box26356_9_start : Option (Grid 12) := box26356_9_startRows.map Grid.ofRows
private theorem box26356_9_start_eq : (some (angleStart row26356Pattern row26356Cuts (207112806300908, 207482242207841))) = box26356_9_start := by decide +kernel

private def box26356_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_start.bind (run row26356Orientation.signs 6 0x549350939043546152618531))).map Grid.toRows)
private def box26356_9_gram0_run0 : Option (Grid 12) := box26356_9_gram0_run0Rows.map Grid.ofRows
private theorem box26356_9_gram0_run0_eq : (box26356_9_start.bind (run row26356Orientation.signs 6 0x549350939043546152618531)) = box26356_9_gram0_run0 := by decide +kernel

private theorem box26356_9_gram0_run : box26356_9_start.bind (run row26356Orientation.signs 6 0x549350939043546152618531) = box26356_9_gram0_run0 :=
  box26356_9_gram0_run0_eq

private def box26356_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram0_run0 0 0 0 7 (115399824534877) false).map Grid.toRows)
private def box26356_9_gram0_left : Option (Grid 12) := box26356_9_gram0_leftRows.map Grid.ofRows
private theorem box26356_9_gram0_left_eq : splitChild? row26356Orientation.signs box26356_9_gram0_run0 0 0 0 7 (115399824534877) false = box26356_9_gram0_left := by decide +kernel

private def box26356_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram0_run0 0 0 0 7 (115399824534877) true).map Grid.toRows)
private def box26356_9_gram0_right : Option (Grid 12) := box26356_9_gram0_rightRows.map Grid.ofRows
private theorem box26356_9_gram0_right_eq : splitChild? row26356Orientation.signs box26356_9_gram0_run0 0 0 0 7 (115399824534877) true = box26356_9_gram0_right := by decide +kernel

private theorem box26356_9_gram1_run : box26356_9_gram0_left.bind (run row26356Orientation.signs 0 0x0) = box26356_9_gram0_left :=
  run_from_zero row26356Orientation.signs 0 box26356_9_gram0_left

private def box26356_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram0_left 0 0 4 7 (-117528569079969) false).map Grid.toRows)
private def box26356_9_gram1_left : Option (Grid 12) := box26356_9_gram1_leftRows.map Grid.ofRows
private theorem box26356_9_gram1_left_eq : splitChild? row26356Orientation.signs box26356_9_gram0_left 0 0 4 7 (-117528569079969) false = box26356_9_gram1_left := by decide +kernel

private def box26356_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram0_left 0 0 4 7 (-117528569079969) true).map Grid.toRows)
private def box26356_9_gram1_right : Option (Grid 12) := box26356_9_gram1_rightRows.map Grid.ofRows
private theorem box26356_9_gram1_right_eq : splitChild? row26356Orientation.signs box26356_9_gram0_left 0 0 4 7 (-117528569079969) true = box26356_9_gram1_right := by decide +kernel

private def box26356_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram1_left.bind (run row26356Orientation.signs 19 0x5490547074307310719470949154905450735041749073407430541070949053543050737340))).map Grid.toRows)
private def box26356_9_gram2_run0 : Option (Grid 12) := box26356_9_gram2_run0Rows.map Grid.ofRows
private theorem box26356_9_gram2_run0_eq : (box26356_9_gram1_left.bind (run row26356Orientation.signs 19 0x5490547074307310719470949154905450735041749073407430541070949053543050737340)) = box26356_9_gram2_run0 := by decide +kernel

private theorem box26356_9_gram2_run : box26356_9_gram1_left.bind (run row26356Orientation.signs 19 0x5490547074307310719470949154905450735041749073407430541070949053543050737340) = box26356_9_gram2_run0 :=
  box26356_9_gram2_run0_eq

def box26356_9_gram2 : Tree 12 := .close 19 0x5490547074307310719470949154905450735041749073407430541070949053543050737340
private theorem box26356_9_gram2_checked : box26356_9_gram2.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box26356_9_gram2_run (by decide +kernel)

private def box26356_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram1_right.bind (run row26356Orientation.signs 7 0x4075504154105430507454305074))).map Grid.toRows)
private def box26356_9_gram3_run0 : Option (Grid 12) := box26356_9_gram3_run0Rows.map Grid.ofRows
private theorem box26356_9_gram3_run0_eq : (box26356_9_gram1_right.bind (run row26356Orientation.signs 7 0x4075504154105430507454305074)) = box26356_9_gram3_run0 := by decide +kernel

private theorem box26356_9_gram3_run : box26356_9_gram1_right.bind (run row26356Orientation.signs 7 0x4075504154105430507454305074) = box26356_9_gram3_run0 :=
  box26356_9_gram3_run0_eq

def box26356_9_gram3 : Tree 12 := .close 7 0x4075504154105430507454305074
private theorem box26356_9_gram3_checked : box26356_9_gram3.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box26356_9_gram3_run (by decide +kernel)

def box26356_9_gram1 : Tree 12 := .split 0 0x0 4 7 (-117528569079969) box26356_9_gram2 box26356_9_gram3
private theorem box26356_9_gram1_checked : box26356_9_gram1.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box26356_9_gram1_run box26356_9_gram1_left_eq box26356_9_gram1_right_eq box26356_9_gram2_checked box26356_9_gram3_checked

private theorem box26356_9_gram4_run : box26356_9_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_9_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_9_gram0_right

private def box26356_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram0_right 0 0 4 7 (-117528569079969) false).map Grid.toRows)
private def box26356_9_gram4_left : Option (Grid 12) := box26356_9_gram4_leftRows.map Grid.ofRows
private theorem box26356_9_gram4_left_eq : splitChild? row26356Orientation.signs box26356_9_gram0_right 0 0 4 7 (-117528569079969) false = box26356_9_gram4_left := by decide +kernel

private def box26356_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram0_right 0 0 4 7 (-117528569079969) true).map Grid.toRows)
private def box26356_9_gram4_right : Option (Grid 12) := box26356_9_gram4_rightRows.map Grid.ofRows
private theorem box26356_9_gram4_right_eq : splitChild? row26356Orientation.signs box26356_9_gram0_right 0 0 4 7 (-117528569079969) true = box26356_9_gram4_right := by decide +kernel

private def box26356_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram4_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_9_gram5_run0 : Option (Grid 12) := box26356_9_gram5_run0Rows.map Grid.ofRows
private theorem box26356_9_gram5_run0_eq : (box26356_9_gram4_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_9_gram5_run0 := by decide +kernel

private theorem box26356_9_gram5_run : box26356_9_gram4_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_9_gram5_run0 :=
  box26356_9_gram5_run0_eq

private def box26356_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram5_run0 0 0 0 7 (161441033371359) false).map Grid.toRows)
private def box26356_9_gram5_left : Option (Grid 12) := box26356_9_gram5_leftRows.map Grid.ofRows
private theorem box26356_9_gram5_left_eq : splitChild? row26356Orientation.signs box26356_9_gram5_run0 0 0 0 7 (161441033371359) false = box26356_9_gram5_left := by decide +kernel

private def box26356_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram5_run0 0 0 0 7 (161441033371359) true).map Grid.toRows)
private def box26356_9_gram5_right : Option (Grid 12) := box26356_9_gram5_rightRows.map Grid.ofRows
private theorem box26356_9_gram5_right_eq : splitChild? row26356Orientation.signs box26356_9_gram5_run0 0 0 0 7 (161441033371359) true = box26356_9_gram5_right := by decide +kernel

private def box26356_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340))).map Grid.toRows)
private def box26356_9_gram6_run0 : Option (Grid 12) := box26356_9_gram6_run0Rows.map Grid.ofRows
private theorem box26356_9_gram6_run0_eq : (box26356_9_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340)) = box26356_9_gram6_run0 := by decide +kernel

private theorem box26356_9_gram6_run : box26356_9_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340) = box26356_9_gram6_run0 :=
  box26356_9_gram6_run0_eq

private def box26356_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram6_run0 0 0 4 7 (-162505405643905) false).map Grid.toRows)
private def box26356_9_gram6_left : Option (Grid 12) := box26356_9_gram6_leftRows.map Grid.ofRows
private theorem box26356_9_gram6_left_eq : splitChild? row26356Orientation.signs box26356_9_gram6_run0 0 0 4 7 (-162505405643905) false = box26356_9_gram6_left := by decide +kernel

private def box26356_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram6_run0 0 0 4 7 (-162505405643905) true).map Grid.toRows)
private def box26356_9_gram6_right : Option (Grid 12) := box26356_9_gram6_rightRows.map Grid.ofRows
private theorem box26356_9_gram6_right_eq : splitChild? row26356Orientation.signs box26356_9_gram6_run0 0 0 4 7 (-162505405643905) true = box26356_9_gram6_right := by decide +kernel

private def box26356_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram6_left.bind (run row26356Orientation.signs 32 0x804384b1b481b140b187b195b084b054847391735481b540541085b973649841504163405410b5875487b084857384739173507360727694736496406340631060728541548776947194913285419640213098b7b087b784718480748473927392536072327076407340))).map Grid.toRows)
private def box26356_9_gram7_run0 : Option (Grid 12) := box26356_9_gram7_run0Rows.map Grid.ofRows
private theorem box26356_9_gram7_run0_eq : (box26356_9_gram6_left.bind (run row26356Orientation.signs 32 0x804384b1b481b140b187b195b084b054847391735481b540541085b973649841504163405410b5875487b084857384739173507360727694736496406340631060728541548776947194913285419640213098b7b087b784718480748473927392536072327076407340)) = box26356_9_gram7_run0 := by decide +kernel

private def box26356_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram7_run0.bind (run row26356Orientation.signs 21 0x804384b1b481b140b187b195b084b054847391735481b540541085b973649841504163405410b5875487))).map Grid.toRows)
private def box26356_9_gram7_run32 : Option (Grid 12) := box26356_9_gram7_run32Rows.map Grid.ofRows
private theorem box26356_9_gram7_run32_eq : (box26356_9_gram7_run0.bind (run row26356Orientation.signs 21 0x804384b1b481b140b187b195b084b054847391735481b540541085b973649841504163405410b5875487)) = box26356_9_gram7_run32 := by decide +kernel

private theorem box26356_9_gram7_run : box26356_9_gram6_left.bind (run row26356Orientation.signs 53 0x804384b1b481b140b187b195b084b054847391735481b540541085b973649841504163405410b5875487b084857384739173507360727694736496406340631060728541548776947194913285419640213098b7b087b784718480748473927392536072327076407340) = box26356_9_gram7_run32 :=
  run_from_eq row26356Orientation.signs 32 21 0x804384b1b481b140b187b195b084b054847391735481b540541085b973649841504163405410b5875487b084857384739173507360727694736496406340631060728541548776947194913285419640213098b7b087b784718480748473927392536072327076407340 box26356_9_gram7_run0_eq (box26356_9_gram7_run32_eq)

def box26356_9_gram7 : Tree 12 := .close 53 0x804384b1b481b140b187b195b084b054847391735481b540541085b973649841504163405410b5875487b084857384739173507360727694736496406340631060728541548776947194913285419640213098b7b087b784718480748473927392536072327076407340
private theorem box26356_9_gram7_checked : box26356_9_gram7.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box26356_9_gram7_run (by decide +kernel)

private theorem box26356_9_gram8_run : box26356_9_gram6_right.bind (run row26356Orientation.signs 0 0x0) = box26356_9_gram6_right :=
  run_from_zero row26356Orientation.signs 0 box26356_9_gram6_right

private def box26356_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram6_right 0 0 0 7 (138420428953118) false).map Grid.toRows)
private def box26356_9_gram8_left : Option (Grid 12) := box26356_9_gram8_leftRows.map Grid.ofRows
private theorem box26356_9_gram8_left_eq : splitChild? row26356Orientation.signs box26356_9_gram6_right 0 0 0 7 (138420428953118) false = box26356_9_gram8_left := by decide +kernel

private def box26356_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram6_right 0 0 0 7 (138420428953118) true).map Grid.toRows)
private def box26356_9_gram8_right : Option (Grid 12) := box26356_9_gram8_rightRows.map Grid.ofRows
private theorem box26356_9_gram8_right_eq : splitChild? row26356Orientation.signs box26356_9_gram6_right 0 0 0 7 (138420428953118) true = box26356_9_gram8_right := by decide +kernel

private def box26356_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram8_left.bind (run row26356Orientation.signs 8 0x70949074749090729273925332707340))).map Grid.toRows)
private def box26356_9_gram9_run0 : Option (Grid 12) := box26356_9_gram9_run0Rows.map Grid.ofRows
private theorem box26356_9_gram9_run0_eq : (box26356_9_gram8_left.bind (run row26356Orientation.signs 8 0x70949074749090729273925332707340)) = box26356_9_gram9_run0 := by decide +kernel

private theorem box26356_9_gram9_run : box26356_9_gram8_left.bind (run row26356Orientation.signs 8 0x70949074749090729273925332707340) = box26356_9_gram9_run0 :=
  box26356_9_gram9_run0_eq

def box26356_9_gram9 : Tree 12 := .close 8 0x70949074749090729273925332707340
private theorem box26356_9_gram9_checked : box26356_9_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box26356_9_gram9_run (by decide +kernel)

private def box26356_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram8_right.bind (run row26356Orientation.signs 7 0x9273925321305273327073407130))).map Grid.toRows)
private def box26356_9_gram10_run0 : Option (Grid 12) := box26356_9_gram10_run0Rows.map Grid.ofRows
private theorem box26356_9_gram10_run0_eq : (box26356_9_gram8_right.bind (run row26356Orientation.signs 7 0x9273925321305273327073407130)) = box26356_9_gram10_run0 := by decide +kernel

private theorem box26356_9_gram10_run : box26356_9_gram8_right.bind (run row26356Orientation.signs 7 0x9273925321305273327073407130) = box26356_9_gram10_run0 :=
  box26356_9_gram10_run0_eq

private def box26356_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram10_run0 0 0 4 7 (-140016987361937) false).map Grid.toRows)
private def box26356_9_gram10_left : Option (Grid 12) := box26356_9_gram10_leftRows.map Grid.ofRows
private theorem box26356_9_gram10_left_eq : splitChild? row26356Orientation.signs box26356_9_gram10_run0 0 0 4 7 (-140016987361937) false = box26356_9_gram10_left := by decide +kernel

private def box26356_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram10_run0 0 0 4 7 (-140016987361937) true).map Grid.toRows)
private def box26356_9_gram10_right : Option (Grid 12) := box26356_9_gram10_rightRows.map Grid.ofRows
private theorem box26356_9_gram10_right_eq : splitChild? row26356Orientation.signs box26356_9_gram10_run0 0 0 4 7 (-140016987361937) true = box26356_9_gram10_right := by decide +kernel

private def box26356_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram10_left.bind (run row26356Orientation.signs 30 0xb841b490b195b184b574b074b78184715471b0417140b19570949074b5719031b187b1957194b574917491545471b0877194b7848073913273407140))).map Grid.toRows)
private def box26356_9_gram11_run0 : Option (Grid 12) := box26356_9_gram11_run0Rows.map Grid.ofRows
private theorem box26356_9_gram11_run0_eq : (box26356_9_gram10_left.bind (run row26356Orientation.signs 30 0xb841b490b195b184b574b074b78184715471b0417140b19570949074b5719031b187b1957194b574917491545471b0877194b7848073913273407140)) = box26356_9_gram11_run0 := by decide +kernel

private theorem box26356_9_gram11_run : box26356_9_gram10_left.bind (run row26356Orientation.signs 30 0xb841b490b195b184b574b074b78184715471b0417140b19570949074b5719031b187b1957194b574917491545471b0877194b7848073913273407140) = box26356_9_gram11_run0 :=
  box26356_9_gram11_run0_eq

def box26356_9_gram11 : Tree 12 := .close 30 0xb841b490b195b184b574b074b78184715471b0417140b19570949074b5719031b187b1957194b574917491545471b0877194b7848073913273407140
private theorem box26356_9_gram11_checked : box26356_9_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box26356_9_gram11_run (by decide +kernel)

private def box26356_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram10_right.bind (run row26356Orientation.signs 15 0xb781b7417140b187b19571947094b5749074b75491549054504354717140))).map Grid.toRows)
private def box26356_9_gram12_run0 : Option (Grid 12) := box26356_9_gram12_run0Rows.map Grid.ofRows
private theorem box26356_9_gram12_run0_eq : (box26356_9_gram10_right.bind (run row26356Orientation.signs 15 0xb781b7417140b187b19571947094b5749074b75491549054504354717140)) = box26356_9_gram12_run0 := by decide +kernel

private theorem box26356_9_gram12_run : box26356_9_gram10_right.bind (run row26356Orientation.signs 15 0xb781b7417140b187b19571947094b5749074b75491549054504354717140) = box26356_9_gram12_run0 :=
  box26356_9_gram12_run0_eq

def box26356_9_gram12 : Tree 12 := .close 15 0xb781b7417140b187b19571947094b5749074b75491549054504354717140
private theorem box26356_9_gram12_checked : box26356_9_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box26356_9_gram12_run (by decide +kernel)

def box26356_9_gram10 : Tree 12 := .split 7 0x9273925321305273327073407130 4 7 (-140016987361937) box26356_9_gram11 box26356_9_gram12
private theorem box26356_9_gram10_checked : box26356_9_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box26356_9_gram10_run box26356_9_gram10_left_eq box26356_9_gram10_right_eq box26356_9_gram11_checked box26356_9_gram12_checked

def box26356_9_gram8 : Tree 12 := .split 0 0x0 0 7 (138420428953118) box26356_9_gram9 box26356_9_gram10
private theorem box26356_9_gram8_checked : box26356_9_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box26356_9_gram8_run box26356_9_gram8_left_eq box26356_9_gram8_right_eq box26356_9_gram9_checked box26356_9_gram10_checked

def box26356_9_gram6 : Tree 12 := .split 3 0x527332707340 4 7 (-162505405643905) box26356_9_gram7 box26356_9_gram8
private theorem box26356_9_gram6_checked : box26356_9_gram6.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box26356_9_gram6_run box26356_9_gram6_left_eq box26356_9_gram6_right_eq box26356_9_gram7_checked box26356_9_gram8_checked

private def box26356_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram5_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_9_gram13_run0 : Option (Grid 12) := box26356_9_gram13_run0Rows.map Grid.ofRows
private theorem box26356_9_gram13_run0_eq : (box26356_9_gram5_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_9_gram13_run0 := by decide +kernel

private theorem box26356_9_gram13_run : box26356_9_gram5_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_9_gram13_run0 :=
  box26356_9_gram13_run0_eq

private def box26356_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram13_run0 0 0 4 7 (-162505405643905) false).map Grid.toRows)
private def box26356_9_gram13_left : Option (Grid 12) := box26356_9_gram13_leftRows.map Grid.ofRows
private theorem box26356_9_gram13_left_eq : splitChild? row26356Orientation.signs box26356_9_gram13_run0 0 0 4 7 (-162505405643905) false = box26356_9_gram13_left := by decide +kernel

private def box26356_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram13_run0 0 0 4 7 (-162505405643905) true).map Grid.toRows)
private def box26356_9_gram13_right : Option (Grid 12) := box26356_9_gram13_rightRows.map Grid.ofRows
private theorem box26356_9_gram13_right_eq : splitChild? row26356Orientation.signs box26356_9_gram13_run0 0 0 4 7 (-162505405643905) true = box26356_9_gram13_right := by decide +kernel

private def box26356_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram13_left.bind (run row26356Orientation.signs 1 0x8074))).map Grid.toRows)
private def box26356_9_gram14_run0 : Option (Grid 12) := box26356_9_gram14_run0Rows.map Grid.ofRows
private theorem box26356_9_gram14_run0_eq : (box26356_9_gram13_left.bind (run row26356Orientation.signs 1 0x8074)) = box26356_9_gram14_run0 := by decide +kernel

private theorem box26356_9_gram14_run : box26356_9_gram13_left.bind (run row26356Orientation.signs 1 0x8074) = box26356_9_gram14_run0 :=
  box26356_9_gram14_run0_eq

def box26356_9_gram14 : Tree 12 := .close 1 0x8074
private theorem box26356_9_gram14_checked : box26356_9_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box26356_9_gram14_run (by decide +kernel)

private theorem box26356_9_gram15_run : box26356_9_gram13_right.bind (run row26356Orientation.signs 0 0x0) = box26356_9_gram13_right :=
  run_from_zero row26356Orientation.signs 0 box26356_9_gram13_right

private def box26356_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram13_right 0 0 0 7 (184461637789600) false).map Grid.toRows)
private def box26356_9_gram15_left : Option (Grid 12) := box26356_9_gram15_leftRows.map Grid.ofRows
private theorem box26356_9_gram15_left_eq : splitChild? row26356Orientation.signs box26356_9_gram13_right 0 0 0 7 (184461637789600) false = box26356_9_gram15_left := by decide +kernel

private def box26356_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram13_right 0 0 0 7 (184461637789600) true).map Grid.toRows)
private def box26356_9_gram15_right : Option (Grid 12) := box26356_9_gram15_rightRows.map Grid.ofRows
private theorem box26356_9_gram15_right_eq : splitChild? row26356Orientation.signs box26356_9_gram13_right 0 0 0 7 (184461637789600) true = box26356_9_gram15_right := by decide +kernel

private def box26356_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram15_left.bind (run row26356Orientation.signs 4 0x9253527332707340))).map Grid.toRows)
private def box26356_9_gram16_run0 : Option (Grid 12) := box26356_9_gram16_run0Rows.map Grid.ofRows
private theorem box26356_9_gram16_run0_eq : (box26356_9_gram15_left.bind (run row26356Orientation.signs 4 0x9253527332707340)) = box26356_9_gram16_run0 := by decide +kernel

private theorem box26356_9_gram16_run : box26356_9_gram15_left.bind (run row26356Orientation.signs 4 0x9253527332707340) = box26356_9_gram16_run0 :=
  box26356_9_gram16_run0_eq

private def box26356_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram16_run0 0 0 4 7 (-140016987361937) false).map Grid.toRows)
private def box26356_9_gram16_left : Option (Grid 12) := box26356_9_gram16_leftRows.map Grid.ofRows
private theorem box26356_9_gram16_left_eq : splitChild? row26356Orientation.signs box26356_9_gram16_run0 0 0 4 7 (-140016987361937) false = box26356_9_gram16_left := by decide +kernel

private def box26356_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram16_run0 0 0 4 7 (-140016987361937) true).map Grid.toRows)
private def box26356_9_gram16_right : Option (Grid 12) := box26356_9_gram16_rightRows.map Grid.ofRows
private theorem box26356_9_gram16_right_eq : splitChild? row26356Orientation.signs box26356_9_gram16_run0 0 0 4 7 (-140016987361937) true = box26356_9_gram16_right := by decide +kernel

private def box26356_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram16_left.bind (run row26356Orientation.signs 32 0x804384b1b497b195b781b57171b8b1958073b57171b8b1957364b54163407620b195b184b5736072b1877194b38471847364b16491325461634061408430213076206310b7848074927360728470327076407340))).map Grid.toRows)
private def box26356_9_gram17_run0 : Option (Grid 12) := box26356_9_gram17_run0Rows.map Grid.ofRows
private theorem box26356_9_gram17_run0_eq : (box26356_9_gram16_left.bind (run row26356Orientation.signs 32 0x804384b1b497b195b781b57171b8b1958073b57171b8b1957364b54163407620b195b184b5736072b1877194b38471847364b16491325461634061408430213076206310b7848074927360728470327076407340)) = box26356_9_gram17_run0 := by decide +kernel

private def box26356_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram17_run0.bind (run row26356Orientation.signs 10 0x804384b1b497b195b781b57171b8b1958073b571))).map Grid.toRows)
private def box26356_9_gram17_run32 : Option (Grid 12) := box26356_9_gram17_run32Rows.map Grid.ofRows
private theorem box26356_9_gram17_run32_eq : (box26356_9_gram17_run0.bind (run row26356Orientation.signs 10 0x804384b1b497b195b781b57171b8b1958073b571)) = box26356_9_gram17_run32 := by decide +kernel

private theorem box26356_9_gram17_run : box26356_9_gram16_left.bind (run row26356Orientation.signs 42 0x804384b1b497b195b781b57171b8b1958073b57171b8b1957364b54163407620b195b184b5736072b1877194b38471847364b16491325461634061408430213076206310b7848074927360728470327076407340) = box26356_9_gram17_run32 :=
  run_from_eq row26356Orientation.signs 32 10 0x804384b1b497b195b781b57171b8b1958073b57171b8b1957364b54163407620b195b184b5736072b1877194b38471847364b16491325461634061408430213076206310b7848074927360728470327076407340 box26356_9_gram17_run0_eq (box26356_9_gram17_run32_eq)

def box26356_9_gram17 : Tree 12 := .close 42 0x804384b1b497b195b781b57171b8b1958073b57171b8b1957364b54163407620b195b184b5736072b1877194b38471847364b16491325461634061408430213076206310b7848074927360728470327076407340
private theorem box26356_9_gram17_checked : box26356_9_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box26356_9_gram17_run (by decide +kernel)

private def box26356_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram16_right.bind (run row26356Orientation.signs 25 0xb187b195b58785b9987585b998759841914085b998759074b75485715471984190417194b574917491545471714071307340))).map Grid.toRows)
private def box26356_9_gram18_run0 : Option (Grid 12) := box26356_9_gram18_run0Rows.map Grid.ofRows
private theorem box26356_9_gram18_run0_eq : (box26356_9_gram16_right.bind (run row26356Orientation.signs 25 0xb187b195b58785b9987585b998759841914085b998759074b75485715471984190417194b574917491545471714071307340)) = box26356_9_gram18_run0 := by decide +kernel

private theorem box26356_9_gram18_run : box26356_9_gram16_right.bind (run row26356Orientation.signs 25 0xb187b195b58785b9987585b998759841914085b998759074b75485715471984190417194b574917491545471714071307340) = box26356_9_gram18_run0 :=
  box26356_9_gram18_run0_eq

private def box26356_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram18_run0 0 0 0 7 (172951335580479) false).map Grid.toRows)
private def box26356_9_gram18_left : Option (Grid 12) := box26356_9_gram18_leftRows.map Grid.ofRows
private theorem box26356_9_gram18_left_eq : splitChild? row26356Orientation.signs box26356_9_gram18_run0 0 0 0 7 (172951335580479) false = box26356_9_gram18_left := by decide +kernel

private def box26356_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram18_run0 0 0 0 7 (172951335580479) true).map Grid.toRows)
private def box26356_9_gram18_right : Option (Grid 12) := box26356_9_gram18_rightRows.map Grid.ofRows
private theorem box26356_9_gram18_right_eq : splitChild? row26356Orientation.signs box26356_9_gram18_run0 0 0 0 7 (172951335580479) true = box26356_9_gram18_right := by decide +kernel

private def box26356_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram18_left.bind (run row26356Orientation.signs 7 0x71b571b4b574b174b78154717140))).map Grid.toRows)
private def box26356_9_gram19_run0 : Option (Grid 12) := box26356_9_gram19_run0Rows.map Grid.ofRows
private theorem box26356_9_gram19_run0_eq : (box26356_9_gram18_left.bind (run row26356Orientation.signs 7 0x71b571b4b574b174b78154717140)) = box26356_9_gram19_run0 := by decide +kernel

private theorem box26356_9_gram19_run : box26356_9_gram18_left.bind (run row26356Orientation.signs 7 0x71b571b4b574b174b78154717140) = box26356_9_gram19_run0 :=
  box26356_9_gram19_run0_eq

def box26356_9_gram19 : Tree 12 := .close 7 0x71b571b4b574b174b78154717140
private theorem box26356_9_gram19_checked : box26356_9_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box26356_9_gram19_run (by decide +kernel)

private def box26356_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram18_right.bind (run row26356Orientation.signs 11 0x721071b8b17575b471b4b574b781b187b75454717140))).map Grid.toRows)
private def box26356_9_gram20_run0 : Option (Grid 12) := box26356_9_gram20_run0Rows.map Grid.ofRows
private theorem box26356_9_gram20_run0_eq : (box26356_9_gram18_right.bind (run row26356Orientation.signs 11 0x721071b8b17575b471b4b574b781b187b75454717140)) = box26356_9_gram20_run0 := by decide +kernel

private theorem box26356_9_gram20_run : box26356_9_gram18_right.bind (run row26356Orientation.signs 11 0x721071b8b17575b471b4b574b781b187b75454717140) = box26356_9_gram20_run0 :=
  box26356_9_gram20_run0_eq

def box26356_9_gram20 : Tree 12 := .close 11 0x721071b8b17575b471b4b574b781b187b75454717140
private theorem box26356_9_gram20_checked : box26356_9_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box26356_9_gram20_run (by decide +kernel)

def box26356_9_gram18 : Tree 12 := .split 25 0xb187b195b58785b9987585b998759841914085b998759074b75485715471984190417194b574917491545471714071307340 0 7 (172951335580479) box26356_9_gram19 box26356_9_gram20
private theorem box26356_9_gram18_checked : box26356_9_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box26356_9_gram18_run box26356_9_gram18_left_eq box26356_9_gram18_right_eq box26356_9_gram19_checked box26356_9_gram20_checked

def box26356_9_gram16 : Tree 12 := .split 4 0x9253527332707340 4 7 (-140016987361937) box26356_9_gram17 box26356_9_gram18
private theorem box26356_9_gram16_checked : box26356_9_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box26356_9_gram16_run box26356_9_gram16_left_eq box26356_9_gram16_right_eq box26356_9_gram17_checked box26356_9_gram18_checked

private def box26356_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram15_right.bind (run row26356Orientation.signs 15 0xb1646310b384925360728430762080745273607284703270764073407320))).map Grid.toRows)
private def box26356_9_gram21_run0 : Option (Grid 12) := box26356_9_gram21_run0Rows.map Grid.ofRows
private theorem box26356_9_gram21_run0_eq : (box26356_9_gram15_right.bind (run row26356Orientation.signs 15 0xb1646310b384925360728430762080745273607284703270764073407320)) = box26356_9_gram21_run0 := by decide +kernel

private theorem box26356_9_gram21_run : box26356_9_gram15_right.bind (run row26356Orientation.signs 15 0xb1646310b384925360728430762080745273607284703270764073407320) = box26356_9_gram21_run0 :=
  box26356_9_gram21_run0_eq

private def box26356_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram21_run0 0 0 4 7 (-140016987361937) false).map Grid.toRows)
private def box26356_9_gram21_left : Option (Grid 12) := box26356_9_gram21_leftRows.map Grid.ofRows
private theorem box26356_9_gram21_left_eq : splitChild? row26356Orientation.signs box26356_9_gram21_run0 0 0 4 7 (-140016987361937) false = box26356_9_gram21_left := by decide +kernel

private def box26356_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram21_run0 0 0 4 7 (-140016987361937) true).map Grid.toRows)
private def box26356_9_gram21_right : Option (Grid 12) := box26356_9_gram21_rightRows.map Grid.ofRows
private theorem box26356_9_gram21_right_eq : splitChild? row26356Orientation.signs box26356_9_gram21_run0 0 0 4 7 (-140016987361937) true = box26356_9_gram21_right := by decide +kernel

private def box26356_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram21_left.bind (run row26356Orientation.signs 1 0x7043))).map Grid.toRows)
private def box26356_9_gram22_run0 : Option (Grid 12) := box26356_9_gram22_run0Rows.map Grid.ofRows
private theorem box26356_9_gram22_run0_eq : (box26356_9_gram21_left.bind (run row26356Orientation.signs 1 0x7043)) = box26356_9_gram22_run0 := by decide +kernel

private theorem box26356_9_gram22_run : box26356_9_gram21_left.bind (run row26356Orientation.signs 1 0x7043) = box26356_9_gram22_run0 :=
  box26356_9_gram22_run0_eq

def box26356_9_gram22 : Tree 12 := .close 1 0x7043
private theorem box26356_9_gram22_checked : box26356_9_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box26356_9_gram22_run (by decide +kernel)

private def box26356_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram21_right.bind (run row26356Orientation.signs 14 0x9273b187736463407130213076206072546176206072714061407620))).map Grid.toRows)
private def box26356_9_gram23_run0 : Option (Grid 12) := box26356_9_gram23_run0Rows.map Grid.ofRows
private theorem box26356_9_gram23_run0_eq : (box26356_9_gram21_right.bind (run row26356Orientation.signs 14 0x9273b187736463407130213076206072546176206072714061407620)) = box26356_9_gram23_run0 := by decide +kernel

private theorem box26356_9_gram23_run : box26356_9_gram21_right.bind (run row26356Orientation.signs 14 0x9273b187736463407130213076206072546176206072714061407620) = box26356_9_gram23_run0 :=
  box26356_9_gram23_run0_eq

private def box26356_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram23_run0 0 0 0 7 (195971939998720) false).map Grid.toRows)
private def box26356_9_gram23_left : Option (Grid 12) := box26356_9_gram23_leftRows.map Grid.ofRows
private theorem box26356_9_gram23_left_eq : splitChild? row26356Orientation.signs box26356_9_gram23_run0 0 0 0 7 (195971939998720) false = box26356_9_gram23_left := by decide +kernel

private def box26356_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram23_run0 0 0 0 7 (195971939998720) true).map Grid.toRows)
private def box26356_9_gram23_right : Option (Grid 12) := box26356_9_gram23_rightRows.map Grid.ofRows
private theorem box26356_9_gram23_right_eq : splitChild? row26356Orientation.signs box26356_9_gram23_run0 0 0 0 7 (195971939998720) true = box26356_9_gram23_right := by decide +kernel

private def box26356_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram23_left.bind (run row26356Orientation.signs 28 0x7083804384b1b481b195b58785b9b1849832b571857182719841843071302130b187b195b574917492738073913254713270734071407130))).map Grid.toRows)
private def box26356_9_gram24_run0 : Option (Grid 12) := box26356_9_gram24_run0Rows.map Grid.ofRows
private theorem box26356_9_gram24_run0_eq : (box26356_9_gram23_left.bind (run row26356Orientation.signs 28 0x7083804384b1b481b195b58785b9b1849832b571857182719841843071302130b187b195b574917492738073913254713270734071407130)) = box26356_9_gram24_run0 := by decide +kernel

private theorem box26356_9_gram24_run : box26356_9_gram23_left.bind (run row26356Orientation.signs 28 0x7083804384b1b481b195b58785b9b1849832b571857182719841843071302130b187b195b574917492738073913254713270734071407130) = box26356_9_gram24_run0 :=
  box26356_9_gram24_run0_eq

def box26356_9_gram24 : Tree 12 := .close 28 0x7083804384b1b481b195b58785b9b1849832b571857182719841843071302130b187b195b574917492738073913254713270734071407130
private theorem box26356_9_gram24_checked : box26356_9_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box26356_9_gram24_run (by decide +kernel)

private def box26356_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram23_right.bind (run row26356Orientation.signs 32 0x75417431713075b854b873b871b8b587b395b195b584b783857354715371b751b54184307430713085b9b387b395b195b184917480749873b573807398329132703284715471537182713270734071307320))).map Grid.toRows)
private def box26356_9_gram25_run0 : Option (Grid 12) := box26356_9_gram25_run0Rows.map Grid.ofRows
private theorem box26356_9_gram25_run0_eq : (box26356_9_gram23_right.bind (run row26356Orientation.signs 32 0x75417431713075b854b873b871b8b587b395b195b584b783857354715371b751b54184307430713085b9b387b395b195b184917480749873b573807398329132703284715471537182713270734071307320)) = box26356_9_gram25_run0 := by decide +kernel

private def box26356_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram25_run0.bind (run row26356Orientation.signs 9 0x75417431713075b854b873b871b8b587b395))).map Grid.toRows)
private def box26356_9_gram25_run32 : Option (Grid 12) := box26356_9_gram25_run32Rows.map Grid.ofRows
private theorem box26356_9_gram25_run32_eq : (box26356_9_gram25_run0.bind (run row26356Orientation.signs 9 0x75417431713075b854b873b871b8b587b395)) = box26356_9_gram25_run32 := by decide +kernel

private theorem box26356_9_gram25_run : box26356_9_gram23_right.bind (run row26356Orientation.signs 41 0x75417431713075b854b873b871b8b587b395b195b584b783857354715371b751b54184307430713085b9b387b395b195b184917480749873b573807398329132703284715471537182713270734071307320) = box26356_9_gram25_run32 :=
  run_from_eq row26356Orientation.signs 32 9 0x75417431713075b854b873b871b8b587b395b195b584b783857354715371b751b54184307430713085b9b387b395b195b184917480749873b573807398329132703284715471537182713270734071307320 box26356_9_gram25_run0_eq (box26356_9_gram25_run32_eq)

def box26356_9_gram25 : Tree 12 := .close 41 0x75417431713075b854b873b871b8b587b395b195b584b783857354715371b751b54184307430713085b9b387b395b195b184917480749873b573807398329132703284715471537182713270734071307320
private theorem box26356_9_gram25_checked : box26356_9_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box26356_9_gram25_run (by decide +kernel)

def box26356_9_gram23 : Tree 12 := .split 14 0x9273b187736463407130213076206072546176206072714061407620 0 7 (195971939998720) box26356_9_gram24 box26356_9_gram25
private theorem box26356_9_gram23_checked : box26356_9_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box26356_9_gram23_run box26356_9_gram23_left_eq box26356_9_gram23_right_eq box26356_9_gram24_checked box26356_9_gram25_checked

def box26356_9_gram21 : Tree 12 := .split 15 0xb1646310b384925360728430762080745273607284703270764073407320 4 7 (-140016987361937) box26356_9_gram22 box26356_9_gram23
private theorem box26356_9_gram21_checked : box26356_9_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box26356_9_gram21_run box26356_9_gram21_left_eq box26356_9_gram21_right_eq box26356_9_gram22_checked box26356_9_gram23_checked

def box26356_9_gram15 : Tree 12 := .split 0 0x0 0 7 (184461637789600) box26356_9_gram16 box26356_9_gram21
private theorem box26356_9_gram15_checked : box26356_9_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box26356_9_gram15_run box26356_9_gram15_left_eq box26356_9_gram15_right_eq box26356_9_gram16_checked box26356_9_gram21_checked

def box26356_9_gram13 : Tree 12 := .split 1 0x7320 4 7 (-162505405643905) box26356_9_gram14 box26356_9_gram15
private theorem box26356_9_gram13_checked : box26356_9_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box26356_9_gram13_run box26356_9_gram13_left_eq box26356_9_gram13_right_eq box26356_9_gram14_checked box26356_9_gram15_checked

def box26356_9_gram5 : Tree 12 := .split 1 0xb784 0 7 (161441033371359) box26356_9_gram6 box26356_9_gram13
private theorem box26356_9_gram5_checked : box26356_9_gram5.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box26356_9_gram5_run box26356_9_gram5_left_eq box26356_9_gram5_right_eq box26356_9_gram6_checked box26356_9_gram13_checked

private theorem box26356_9_gram26_run : box26356_9_gram4_right.bind (run row26356Orientation.signs 0 0x0) = box26356_9_gram4_right :=
  run_from_zero row26356Orientation.signs 0 box26356_9_gram4_right

private def box26356_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram4_right 0 0 0 7 (161441033371359) false).map Grid.toRows)
private def box26356_9_gram26_left : Option (Grid 12) := box26356_9_gram26_leftRows.map Grid.ofRows
private theorem box26356_9_gram26_left_eq : splitChild? row26356Orientation.signs box26356_9_gram4_right 0 0 0 7 (161441033371359) false = box26356_9_gram26_left := by decide +kernel

private def box26356_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram4_right 0 0 0 7 (161441033371359) true).map Grid.toRows)
private def box26356_9_gram26_right : Option (Grid 12) := box26356_9_gram26_rightRows.map Grid.ofRows
private theorem box26356_9_gram26_right_eq : splitChild? row26356Orientation.signs box26356_9_gram4_right 0 0 0 7 (161441033371359) true = box26356_9_gram26_right := by decide +kernel

private def box26356_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram26_left.bind (run row26356Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26356_9_gram27_run0 : Option (Grid 12) := box26356_9_gram27_run0Rows.map Grid.ofRows
private theorem box26356_9_gram27_run0_eq : (box26356_9_gram26_left.bind (run row26356Orientation.signs 2 0x71307340)) = box26356_9_gram27_run0 := by decide +kernel

private theorem box26356_9_gram27_run : box26356_9_gram26_left.bind (run row26356Orientation.signs 2 0x71307340) = box26356_9_gram27_run0 :=
  box26356_9_gram27_run0_eq

private def box26356_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram27_run0 0 0 4 7 (-72551732516033) false).map Grid.toRows)
private def box26356_9_gram27_left : Option (Grid 12) := box26356_9_gram27_leftRows.map Grid.ofRows
private theorem box26356_9_gram27_left_eq : splitChild? row26356Orientation.signs box26356_9_gram27_run0 0 0 4 7 (-72551732516033) false = box26356_9_gram27_left := by decide +kernel

private def box26356_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram27_run0 0 0 4 7 (-72551732516033) true).map Grid.toRows)
private def box26356_9_gram27_right : Option (Grid 12) := box26356_9_gram27_rightRows.map Grid.ofRows
private theorem box26356_9_gram27_right_eq : splitChild? row26356Orientation.signs box26356_9_gram27_run0 0 0 4 7 (-72551732516033) true = box26356_9_gram27_right := by decide +kernel

private def box26356_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram27_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b1957194b574b754915454717140))).map Grid.toRows)
private def box26356_9_gram28_run0 : Option (Grid 12) := box26356_9_gram28_run0Rows.map Grid.ofRows
private theorem box26356_9_gram28_run0_eq : (box26356_9_gram27_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b1957194b574b754915454717140)) = box26356_9_gram28_run0 := by decide +kernel

private theorem box26356_9_gram28_run : box26356_9_gram27_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b1957194b574b754915454717140) = box26356_9_gram28_run0 :=
  box26356_9_gram28_run0_eq

def box26356_9_gram28 : Tree 12 := .close 11 0xb781b74171b8b187b1957194b574b754915454717140
private theorem box26356_9_gram28_checked : box26356_9_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box26356_9_gram28_run (by decide +kernel)

private def box26356_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram27_right.bind (run row26356Orientation.signs 3 0x759454717140))).map Grid.toRows)
private def box26356_9_gram29_run0 : Option (Grid 12) := box26356_9_gram29_run0Rows.map Grid.ofRows
private theorem box26356_9_gram29_run0_eq : (box26356_9_gram27_right.bind (run row26356Orientation.signs 3 0x759454717140)) = box26356_9_gram29_run0 := by decide +kernel

private theorem box26356_9_gram29_run : box26356_9_gram27_right.bind (run row26356Orientation.signs 3 0x759454717140) = box26356_9_gram29_run0 :=
  box26356_9_gram29_run0_eq

def box26356_9_gram29 : Tree 12 := .close 3 0x759454717140
private theorem box26356_9_gram29_checked : box26356_9_gram29.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box26356_9_gram29_run (by decide +kernel)

def box26356_9_gram27 : Tree 12 := .split 2 0x71307340 4 7 (-72551732516033) box26356_9_gram28 box26356_9_gram29
private theorem box26356_9_gram27_checked : box26356_9_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box26356_9_gram27_run box26356_9_gram27_left_eq box26356_9_gram27_right_eq box26356_9_gram28_checked box26356_9_gram29_checked

private def box26356_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram26_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_9_gram30_run0 : Option (Grid 12) := box26356_9_gram30_run0Rows.map Grid.ofRows
private theorem box26356_9_gram30_run0_eq : (box26356_9_gram26_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_9_gram30_run0 := by decide +kernel

private theorem box26356_9_gram30_run : box26356_9_gram26_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_9_gram30_run0 :=
  box26356_9_gram30_run0_eq

private def box26356_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram30_run0 0 0 4 7 (-72551732516033) false).map Grid.toRows)
private def box26356_9_gram30_left : Option (Grid 12) := box26356_9_gram30_leftRows.map Grid.ofRows
private theorem box26356_9_gram30_left_eq : splitChild? row26356Orientation.signs box26356_9_gram30_run0 0 0 4 7 (-72551732516033) false = box26356_9_gram30_left := by decide +kernel

private def box26356_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram30_run0 0 0 4 7 (-72551732516033) true).map Grid.toRows)
private def box26356_9_gram30_right : Option (Grid 12) := box26356_9_gram30_rightRows.map Grid.ofRows
private theorem box26356_9_gram30_right_eq : splitChild? row26356Orientation.signs box26356_9_gram30_run0 0 0 4 7 (-72551732516033) true = box26356_9_gram30_right := by decide +kernel

private def box26356_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram30_left.bind (run row26356Orientation.signs 2 0x54977340))).map Grid.toRows)
private def box26356_9_gram31_run0 : Option (Grid 12) := box26356_9_gram31_run0Rows.map Grid.ofRows
private theorem box26356_9_gram31_run0_eq : (box26356_9_gram30_left.bind (run row26356Orientation.signs 2 0x54977340)) = box26356_9_gram31_run0 := by decide +kernel

private theorem box26356_9_gram31_run : box26356_9_gram30_left.bind (run row26356Orientation.signs 2 0x54977340) = box26356_9_gram31_run0 :=
  box26356_9_gram31_run0_eq

private def box26356_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram31_run0 0 0 0 7 (184461637789600) false).map Grid.toRows)
private def box26356_9_gram31_left : Option (Grid 12) := box26356_9_gram31_leftRows.map Grid.ofRows
private theorem box26356_9_gram31_left_eq : splitChild? row26356Orientation.signs box26356_9_gram31_run0 0 0 0 7 (184461637789600) false = box26356_9_gram31_left := by decide +kernel

private def box26356_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram31_run0 0 0 0 7 (184461637789600) true).map Grid.toRows)
private def box26356_9_gram31_right : Option (Grid 12) := box26356_9_gram31_rightRows.map Grid.ofRows
private theorem box26356_9_gram31_right_eq : splitChild? row26356Orientation.signs box26356_9_gram31_run0 0 0 0 7 (184461637789600) true = box26356_9_gram31_right := by decide +kernel

private def box26356_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram31_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130))).map Grid.toRows)
private def box26356_9_gram32_run0 : Option (Grid 12) := box26356_9_gram32_run0Rows.map Grid.ofRows
private theorem box26356_9_gram32_run0_eq : (box26356_9_gram31_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130)) = box26356_9_gram32_run0 := by decide +kernel

private theorem box26356_9_gram32_run : box26356_9_gram31_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130) = box26356_9_gram32_run0 :=
  box26356_9_gram32_run0_eq

def box26356_9_gram32 : Tree 12 := .close 11 0xb781b74171b8b187b195b574b7549154547171407130
private theorem box26356_9_gram32_checked : box26356_9_gram32.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box26356_9_gram32_run (by decide +kernel)

private def box26356_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram31_right.bind (run row26356Orientation.signs 2 0x71307320))).map Grid.toRows)
private def box26356_9_gram33_run0 : Option (Grid 12) := box26356_9_gram33_run0Rows.map Grid.ofRows
private theorem box26356_9_gram33_run0_eq : (box26356_9_gram31_right.bind (run row26356Orientation.signs 2 0x71307320)) = box26356_9_gram33_run0 := by decide +kernel

private theorem box26356_9_gram33_run : box26356_9_gram31_right.bind (run row26356Orientation.signs 2 0x71307320) = box26356_9_gram33_run0 :=
  box26356_9_gram33_run0_eq

private def box26356_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram33_run0 0 0 4 7 (-95040150798001) false).map Grid.toRows)
private def box26356_9_gram33_left : Option (Grid 12) := box26356_9_gram33_leftRows.map Grid.ofRows
private theorem box26356_9_gram33_left_eq : splitChild? row26356Orientation.signs box26356_9_gram33_run0 0 0 4 7 (-95040150798001) false = box26356_9_gram33_left := by decide +kernel

private def box26356_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram33_run0 0 0 4 7 (-95040150798001) true).map Grid.toRows)
private def box26356_9_gram33_right : Option (Grid 12) := box26356_9_gram33_rightRows.map Grid.ofRows
private theorem box26356_9_gram33_right_eq : splitChild? row26356Orientation.signs box26356_9_gram33_run0 0 0 4 7 (-95040150798001) true = box26356_9_gram33_right := by decide +kernel

private theorem box26356_9_gram34_run : box26356_9_gram33_left.bind (run row26356Orientation.signs 0 0x0) = box26356_9_gram33_left :=
  run_from_zero row26356Orientation.signs 0 box26356_9_gram33_left

private def box26356_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram33_left 0 0 0 7 (195971939998720) false).map Grid.toRows)
private def box26356_9_gram34_left : Option (Grid 12) := box26356_9_gram34_leftRows.map Grid.ofRows
private theorem box26356_9_gram34_left_eq : splitChild? row26356Orientation.signs box26356_9_gram33_left 0 0 0 7 (195971939998720) false = box26356_9_gram34_left := by decide +kernel

private def box26356_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_9_gram33_left 0 0 0 7 (195971939998720) true).map Grid.toRows)
private def box26356_9_gram34_right : Option (Grid 12) := box26356_9_gram34_rightRows.map Grid.ofRows
private theorem box26356_9_gram34_right_eq : splitChild? row26356Orientation.signs box26356_9_gram33_left 0 0 0 7 (195971939998720) true = box26356_9_gram34_right := by decide +kernel

private def box26356_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram34_left.bind (run row26356Orientation.signs 9 0x721071b8b195b574b7549154547171407130))).map Grid.toRows)
private def box26356_9_gram35_run0 : Option (Grid 12) := box26356_9_gram35_run0Rows.map Grid.ofRows
private theorem box26356_9_gram35_run0_eq : (box26356_9_gram34_left.bind (run row26356Orientation.signs 9 0x721071b8b195b574b7549154547171407130)) = box26356_9_gram35_run0 := by decide +kernel

private theorem box26356_9_gram35_run : box26356_9_gram34_left.bind (run row26356Orientation.signs 9 0x721071b8b195b574b7549154547171407130) = box26356_9_gram35_run0 :=
  box26356_9_gram35_run0_eq

def box26356_9_gram35 : Tree 12 := .close 9 0x721071b8b195b574b7549154547171407130
private theorem box26356_9_gram35_checked : box26356_9_gram35.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box26356_9_gram35_run (by decide +kernel)

private def box26356_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram34_right.bind (run row26356Orientation.signs 18 0xb781b74171b8b187b195b574b783b387b395b5749174b754915454717340714071307320))).map Grid.toRows)
private def box26356_9_gram36_run0 : Option (Grid 12) := box26356_9_gram36_run0Rows.map Grid.ofRows
private theorem box26356_9_gram36_run0_eq : (box26356_9_gram34_right.bind (run row26356Orientation.signs 18 0xb781b74171b8b187b195b574b783b387b395b5749174b754915454717340714071307320)) = box26356_9_gram36_run0 := by decide +kernel

private theorem box26356_9_gram36_run : box26356_9_gram34_right.bind (run row26356Orientation.signs 18 0xb781b74171b8b187b195b574b783b387b395b5749174b754915454717340714071307320) = box26356_9_gram36_run0 :=
  box26356_9_gram36_run0_eq

def box26356_9_gram36 : Tree 12 := .close 18 0xb781b74171b8b187b195b574b783b387b395b5749174b754915454717340714071307320
private theorem box26356_9_gram36_checked : box26356_9_gram36.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box26356_9_gram36_run (by decide +kernel)

def box26356_9_gram34 : Tree 12 := .split 0 0x0 0 7 (195971939998720) box26356_9_gram35 box26356_9_gram36
private theorem box26356_9_gram34_checked : box26356_9_gram34.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box26356_9_gram34_run box26356_9_gram34_left_eq box26356_9_gram34_right_eq box26356_9_gram35_checked box26356_9_gram36_checked

private def box26356_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram33_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140))).map Grid.toRows)
private def box26356_9_gram37_run0 : Option (Grid 12) := box26356_9_gram37_run0Rows.map Grid.ofRows
private theorem box26356_9_gram37_run0_eq : (box26356_9_gram33_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140)) = box26356_9_gram37_run0 := by decide +kernel

private theorem box26356_9_gram37_run : box26356_9_gram33_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140) = box26356_9_gram37_run0 :=
  box26356_9_gram37_run0_eq

def box26356_9_gram37 : Tree 12 := .close 7 0x71b8b195b574b754915454717140
private theorem box26356_9_gram37_checked : box26356_9_gram37.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box26356_9_gram37_run (by decide +kernel)

def box26356_9_gram33 : Tree 12 := .split 2 0x71307320 4 7 (-95040150798001) box26356_9_gram34 box26356_9_gram37
private theorem box26356_9_gram33_checked : box26356_9_gram33.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box26356_9_gram33_run box26356_9_gram33_left_eq box26356_9_gram33_right_eq box26356_9_gram34_checked box26356_9_gram37_checked

def box26356_9_gram31 : Tree 12 := .split 2 0x54977340 0 7 (184461637789600) box26356_9_gram32 box26356_9_gram33
private theorem box26356_9_gram31_checked : box26356_9_gram31.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box26356_9_gram31_run box26356_9_gram31_left_eq box26356_9_gram31_right_eq box26356_9_gram32_checked box26356_9_gram33_checked

private def box26356_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_9_gram30_right.bind (run row26356Orientation.signs 6 0x745075405410507450415497))).map Grid.toRows)
private def box26356_9_gram38_run0 : Option (Grid 12) := box26356_9_gram38_run0Rows.map Grid.ofRows
private theorem box26356_9_gram38_run0_eq : (box26356_9_gram30_right.bind (run row26356Orientation.signs 6 0x745075405410507450415497)) = box26356_9_gram38_run0 := by decide +kernel

private theorem box26356_9_gram38_run : box26356_9_gram30_right.bind (run row26356Orientation.signs 6 0x745075405410507450415497) = box26356_9_gram38_run0 :=
  box26356_9_gram38_run0_eq

def box26356_9_gram38 : Tree 12 := .close 6 0x745075405410507450415497
private theorem box26356_9_gram38_checked : box26356_9_gram38.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box26356_9_gram38_run (by decide +kernel)

def box26356_9_gram30 : Tree 12 := .split 1 0x7320 4 7 (-72551732516033) box26356_9_gram31 box26356_9_gram38
private theorem box26356_9_gram30_checked : box26356_9_gram30.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box26356_9_gram30_run box26356_9_gram30_left_eq box26356_9_gram30_right_eq box26356_9_gram31_checked box26356_9_gram38_checked

def box26356_9_gram26 : Tree 12 := .split 0 0x0 0 7 (161441033371359) box26356_9_gram27 box26356_9_gram30
private theorem box26356_9_gram26_checked : box26356_9_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box26356_9_gram26_run box26356_9_gram26_left_eq box26356_9_gram26_right_eq box26356_9_gram27_checked box26356_9_gram30_checked

def box26356_9_gram4 : Tree 12 := .split 0 0x0 4 7 (-117528569079969) box26356_9_gram5 box26356_9_gram26
private theorem box26356_9_gram4_checked : box26356_9_gram4.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_9_gram4_run box26356_9_gram4_left_eq box26356_9_gram4_right_eq box26356_9_gram5_checked box26356_9_gram26_checked

def box26356_9_gram0 : Tree 12 := .split 6 0x549350939043546152618531 0 7 (115399824534877) box26356_9_gram1 box26356_9_gram4
private theorem box26356_9_gram0_checked : box26356_9_gram0.checkToFrom row26356Orientation.signs (fun _ => false) box26356_9_start = true :=
  Tree.checkToFrom_split_eq box26356_9_gram0_run box26356_9_gram0_left_eq box26356_9_gram0_right_eq box26356_9_gram1_checked box26356_9_gram4_checked

def box26356_9 : CoherenceTree 12 := .box box26356_9_gram0

theorem box26356_9_checked : box26356_9.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26356Pattern) (s := row26356Orientation.signs) (cuts := row26356Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box26356_9_gram0)
    box26356_9_start_eq box26356_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
