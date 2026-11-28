module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27121_9_start : Option (Grid 12) := box27121_9_startRows.map Grid.ofRows
private theorem box27121_9_start_eq : (some (angleStart row27121Pattern row27121Cuts (207112806300908, 207482242207841))) = box27121_9_start := by decide +kernel

private def box27121_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_start.bind (run row27121Orientation.signs 13 0x42b6749573959275a9b454a350a3b043a0439041853121303210))).map Grid.toRows)
private def box27121_9_gram0_run0 : Option (Grid 12) := box27121_9_gram0_run0Rows.map Grid.ofRows
private theorem box27121_9_gram0_run0_eq : (box27121_9_start.bind (run row27121Orientation.signs 13 0x42b6749573959275a9b454a350a3b043a0439041853121303210)) = box27121_9_gram0_run0 := by decide +kernel

private theorem box27121_9_gram0_run : box27121_9_start.bind (run row27121Orientation.signs 13 0x42b6749573959275a9b454a350a3b043a0439041853121303210) = box27121_9_gram0_run0 :=
  box27121_9_gram0_run0_eq

private def box27121_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram0_run0 0 0 0 7 (115399824534877) false).map Grid.toRows)
private def box27121_9_gram0_left : Option (Grid 12) := box27121_9_gram0_leftRows.map Grid.ofRows
private theorem box27121_9_gram0_left_eq : splitChild? row27121Orientation.signs box27121_9_gram0_run0 0 0 0 7 (115399824534877) false = box27121_9_gram0_left := by decide +kernel

private def box27121_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram0_run0 0 0 0 7 (115399824534877) true).map Grid.toRows)
private def box27121_9_gram0_right : Option (Grid 12) := box27121_9_gram0_rightRows.map Grid.ofRows
private theorem box27121_9_gram0_right_eq : splitChild? row27121Orientation.signs box27121_9_gram0_run0 0 0 0 7 (115399824534877) true = box27121_9_gram0_right := by decide +kernel

private def box27121_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram0_left.bind (run row27121Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27121_9_gram1_run0 : Option (Grid 12) := box27121_9_gram1_run0Rows.map Grid.ofRows
private theorem box27121_9_gram1_run0_eq : (box27121_9_gram0_left.bind (run row27121Orientation.signs 1 0xb072)) = box27121_9_gram1_run0 := by decide +kernel

private theorem box27121_9_gram1_run : box27121_9_gram0_left.bind (run row27121Orientation.signs 1 0xb072) = box27121_9_gram1_run0 :=
  box27121_9_gram1_run0_eq

private def box27121_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram1_run0 0 0 4 7 (-125335299288938) false).map Grid.toRows)
private def box27121_9_gram1_left : Option (Grid 12) := box27121_9_gram1_leftRows.map Grid.ofRows
private theorem box27121_9_gram1_left_eq : splitChild? row27121Orientation.signs box27121_9_gram1_run0 0 0 4 7 (-125335299288938) false = box27121_9_gram1_left := by decide +kernel

private def box27121_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram1_run0 0 0 4 7 (-125335299288938) true).map Grid.toRows)
private def box27121_9_gram1_right : Option (Grid 12) := box27121_9_gram1_rightRows.map Grid.ofRows
private theorem box27121_9_gram1_right_eq : splitChild? row27121Orientation.signs box27121_9_gram1_run0 0 0 4 7 (-125335299288938) true = box27121_9_gram1_right := by decide +kernel

private theorem box27121_9_gram2_run : box27121_9_gram1_left.bind (run row27121Orientation.signs 0 0x0) = box27121_9_gram1_left :=
  run_from_zero row27121Orientation.signs 0 box27121_9_gram1_left

private def box27121_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram1_left 0 0 0 7 (69358615698395) false).map Grid.toRows)
private def box27121_9_gram2_left : Option (Grid 12) := box27121_9_gram2_leftRows.map Grid.ofRows
private theorem box27121_9_gram2_left_eq : splitChild? row27121Orientation.signs box27121_9_gram1_left 0 0 0 7 (69358615698395) false = box27121_9_gram2_left := by decide +kernel

private def box27121_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram1_left 0 0 0 7 (69358615698395) true).map Grid.toRows)
private def box27121_9_gram2_right : Option (Grid 12) := box27121_9_gram2_rightRows.map Grid.ofRows
private theorem box27121_9_gram2_right_eq : splitChild? row27121Orientation.signs box27121_9_gram1_left 0 0 0 7 (69358615698395) true = box27121_9_gram2_right := by decide +kernel

private def box27121_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram2_left.bind (run row27121Orientation.signs 4 0xb0a7a0b4b072b740))).map Grid.toRows)
private def box27121_9_gram3_run0 : Option (Grid 12) := box27121_9_gram3_run0Rows.map Grid.ofRows
private theorem box27121_9_gram3_run0_eq : (box27121_9_gram2_left.bind (run row27121Orientation.signs 4 0xb0a7a0b4b072b740)) = box27121_9_gram3_run0 := by decide +kernel

private theorem box27121_9_gram3_run : box27121_9_gram2_left.bind (run row27121Orientation.signs 4 0xb0a7a0b4b072b740) = box27121_9_gram3_run0 :=
  box27121_9_gram3_run0_eq

def box27121_9_gram3 : Tree 12 := .close 4 0xb0a7a0b4b072b740
private theorem box27121_9_gram3_checked : box27121_9_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_9_gram3_run (by decide +kernel)

private def box27121_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram2_right.bind (run row27121Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27121_9_gram4_run0 : Option (Grid 12) := box27121_9_gram4_run0Rows.map Grid.ofRows
private theorem box27121_9_gram4_run0_eq : (box27121_9_gram2_right.bind (run row27121Orientation.signs 1 0x9072)) = box27121_9_gram4_run0 := by decide +kernel

private theorem box27121_9_gram4_run : box27121_9_gram2_right.bind (run row27121Orientation.signs 1 0x9072) = box27121_9_gram4_run0 :=
  box27121_9_gram4_run0_eq

private def box27121_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram4_run0 0 0 4 7 (-166408770748390) false).map Grid.toRows)
private def box27121_9_gram4_left : Option (Grid 12) := box27121_9_gram4_leftRows.map Grid.ofRows
private theorem box27121_9_gram4_left_eq : splitChild? row27121Orientation.signs box27121_9_gram4_run0 0 0 4 7 (-166408770748390) false = box27121_9_gram4_left := by decide +kernel

private def box27121_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram4_run0 0 0 4 7 (-166408770748390) true).map Grid.toRows)
private def box27121_9_gram4_right : Option (Grid 12) := box27121_9_gram4_rightRows.map Grid.ofRows
private theorem box27121_9_gram4_right_eq : splitChild? row27121Orientation.signs box27121_9_gram4_run0 0 0 4 7 (-166408770748390) true = box27121_9_gram4_right := by decide +kernel

private def box27121_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram4_left.bind (run row27121Orientation.signs 20 0x90755091907550919075509190755091907550919075509190755091907550415091504354977340))).map Grid.toRows)
private def box27121_9_gram5_run0 : Option (Grid 12) := box27121_9_gram5_run0Rows.map Grid.ofRows
private theorem box27121_9_gram5_run0_eq : (box27121_9_gram4_left.bind (run row27121Orientation.signs 20 0x90755091907550919075509190755091907550919075509190755091907550415091504354977340)) = box27121_9_gram5_run0 := by decide +kernel

private theorem box27121_9_gram5_run : box27121_9_gram4_left.bind (run row27121Orientation.signs 20 0x90755091907550919075509190755091907550919075509190755091907550415091504354977340) = box27121_9_gram5_run0 :=
  box27121_9_gram5_run0_eq

private def box27121_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram5_run0 0 0 4 7 (-186945506478116) false).map Grid.toRows)
private def box27121_9_gram5_left : Option (Grid 12) := box27121_9_gram5_leftRows.map Grid.ofRows
private theorem box27121_9_gram5_left_eq : splitChild? row27121Orientation.signs box27121_9_gram5_run0 0 0 4 7 (-186945506478116) false = box27121_9_gram5_left := by decide +kernel

private def box27121_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram5_run0 0 0 4 7 (-186945506478116) true).map Grid.toRows)
private def box27121_9_gram5_right : Option (Grid 12) := box27121_9_gram5_rightRows.map Grid.ofRows
private theorem box27121_9_gram5_right_eq : splitChild? row27121Orientation.signs box27121_9_gram5_run0 0 0 4 7 (-186945506478116) true = box27121_9_gram5_right := by decide +kernel

private def box27121_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram5_left.bind (run row27121Orientation.signs 32 0x50315398508785b6869575a385738073b5328791537152703270735093407130732093105210b3a885b6869571959075709475a3a8738573b53287915041327073507130213054977195907575a35041327073507320b3a85497709475a3735073209075709450415497907571a4a194a9745091))).map Grid.toRows)
private def box27121_9_gram6_run0 : Option (Grid 12) := box27121_9_gram6_run0Rows.map Grid.ofRows
private theorem box27121_9_gram6_run0_eq : (box27121_9_gram5_left.bind (run row27121Orientation.signs 32 0x50315398508785b6869575a385738073b5328791537152703270735093407130732093105210b3a885b6869571959075709475a3a8738573b53287915041327073507130213054977195907575a35041327073507320b3a85497709475a3735073209075709450415497907571a4a194a9745091)) = box27121_9_gram6_run0 := by decide +kernel

private def box27121_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram6_run0.bind (run row27121Orientation.signs 26 0x50315398508785b6869575a385738073b5328791537152703270735093407130732093105210b3a885b6869571959075709475a3))).map Grid.toRows)
private def box27121_9_gram6_run32 : Option (Grid 12) := box27121_9_gram6_run32Rows.map Grid.ofRows
private theorem box27121_9_gram6_run32_eq : (box27121_9_gram6_run0.bind (run row27121Orientation.signs 26 0x50315398508785b6869575a385738073b5328791537152703270735093407130732093105210b3a885b6869571959075709475a3)) = box27121_9_gram6_run32 := by decide +kernel

private theorem box27121_9_gram6_run : box27121_9_gram5_left.bind (run row27121Orientation.signs 58 0x50315398508785b6869575a385738073b5328791537152703270735093407130732093105210b3a885b6869571959075709475a3a8738573b53287915041327073507130213054977195907575a35041327073507320b3a85497709475a3735073209075709450415497907571a4a194a9745091) = box27121_9_gram6_run32 :=
  run_from_eq row27121Orientation.signs 32 26 0x50315398508785b6869575a385738073b5328791537152703270735093407130732093105210b3a885b6869571959075709475a3a8738573b53287915041327073507130213054977195907575a35041327073507320b3a85497709475a3735073209075709450415497907571a4a194a9745091 box27121_9_gram6_run0_eq (box27121_9_gram6_run32_eq)

def box27121_9_gram6 : Tree 12 := .close 58 0x50315398508785b6869575a385738073b5328791537152703270735093407130732093105210b3a885b6869571959075709475a3a8738573b53287915041327073507130213054977195907575a35041327073507320b3a85497709475a3735073209075709450415497907571a4a194a9745091
private theorem box27121_9_gram6_checked : box27121_9_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27121_9_gram6_run (by decide +kernel)

private def box27121_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram5_right.bind (run row27121Orientation.signs 1 0x9074))).map Grid.toRows)
private def box27121_9_gram7_run0 : Option (Grid 12) := box27121_9_gram7_run0Rows.map Grid.ofRows
private theorem box27121_9_gram7_run0_eq : (box27121_9_gram5_right.bind (run row27121Orientation.signs 1 0x9074)) = box27121_9_gram7_run0 := by decide +kernel

private theorem box27121_9_gram7_run : box27121_9_gram5_right.bind (run row27121Orientation.signs 1 0x9074) = box27121_9_gram7_run0 :=
  box27121_9_gram7_run0_eq

def box27121_9_gram7 : Tree 12 := .close 1 0x9074
private theorem box27121_9_gram7_checked : box27121_9_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box27121_9_gram7_run (by decide +kernel)

def box27121_9_gram5 : Tree 12 := .split 20 0x90755091907550919075509190755091907550919075509190755091907550415091504354977340 4 7 (-186945506478116) box27121_9_gram6 box27121_9_gram7
private theorem box27121_9_gram5_checked : box27121_9_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box27121_9_gram5_run box27121_9_gram5_left_eq box27121_9_gram5_right_eq box27121_9_gram6_checked box27121_9_gram7_checked

private def box27121_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram4_right.bind (run row27121Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box27121_9_gram8_run0 : Option (Grid 12) := box27121_9_gram8_run0Rows.map Grid.ofRows
private theorem box27121_9_gram8_run0_eq : (box27121_9_gram4_right.bind (run row27121Orientation.signs 2 0x70949074)) = box27121_9_gram8_run0 := by decide +kernel

private theorem box27121_9_gram8_run : box27121_9_gram4_right.bind (run row27121Orientation.signs 2 0x70949074) = box27121_9_gram8_run0 :=
  box27121_9_gram8_run0_eq

def box27121_9_gram8 : Tree 12 := .close 2 0x70949074
private theorem box27121_9_gram8_checked : box27121_9_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27121_9_gram8_run (by decide +kernel)

def box27121_9_gram4 : Tree 12 := .split 1 0x9072 4 7 (-166408770748390) box27121_9_gram5 box27121_9_gram8
private theorem box27121_9_gram4_checked : box27121_9_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27121_9_gram4_run box27121_9_gram4_left_eq box27121_9_gram4_right_eq box27121_9_gram5_checked box27121_9_gram8_checked

def box27121_9_gram2 : Tree 12 := .split 0 0x0 0 7 (69358615698395) box27121_9_gram3 box27121_9_gram4
private theorem box27121_9_gram2_checked : box27121_9_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_9_gram2_run box27121_9_gram2_left_eq box27121_9_gram2_right_eq box27121_9_gram3_checked box27121_9_gram4_checked

private def box27121_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b470b4b794b974a974b0748074b072b740))).map Grid.toRows)
private def box27121_9_gram9_run0 : Option (Grid 12) := box27121_9_gram9_run0Rows.map Grid.ofRows
private theorem box27121_9_gram9_run0_eq : (box27121_9_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b470b4b794b974a974b0748074b072b740)) = box27121_9_gram9_run0 := by decide +kernel

private theorem box27121_9_gram9_run : box27121_9_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b470b4b794b974a974b0748074b072b740) = box27121_9_gram9_run0 :=
  box27121_9_gram9_run0_eq

def box27121_9_gram9 : Tree 12 := .close 13 0x40a7a0979087a0b490b470b4b794b974a974b0748074b072b740
private theorem box27121_9_gram9_checked : box27121_9_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_9_gram9_run (by decide +kernel)

def box27121_9_gram1 : Tree 12 := .split 1 0xb072 4 7 (-125335299288938) box27121_9_gram2 box27121_9_gram9
private theorem box27121_9_gram1_checked : box27121_9_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_9_gram1_run box27121_9_gram1_left_eq box27121_9_gram1_right_eq box27121_9_gram2_checked box27121_9_gram9_checked

private def box27121_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram0_right.bind (run row27121Orientation.signs 9 0x73a8a87373a8a87373a8a87373a8a8737320))).map Grid.toRows)
private def box27121_9_gram10_run0 : Option (Grid 12) := box27121_9_gram10_run0Rows.map Grid.ofRows
private theorem box27121_9_gram10_run0_eq : (box27121_9_gram0_right.bind (run row27121Orientation.signs 9 0x73a8a87373a8a87373a8a87373a8a8737320)) = box27121_9_gram10_run0 := by decide +kernel

private theorem box27121_9_gram10_run : box27121_9_gram0_right.bind (run row27121Orientation.signs 9 0x73a8a87373a8a87373a8a87373a8a8737320) = box27121_9_gram10_run0 :=
  box27121_9_gram10_run0_eq

private def box27121_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram10_run0 0 0 4 7 (-125335299288938) false).map Grid.toRows)
private def box27121_9_gram10_left : Option (Grid 12) := box27121_9_gram10_leftRows.map Grid.ofRows
private theorem box27121_9_gram10_left_eq : splitChild? row27121Orientation.signs box27121_9_gram10_run0 0 0 4 7 (-125335299288938) false = box27121_9_gram10_left := by decide +kernel

private def box27121_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram10_run0 0 0 4 7 (-125335299288938) true).map Grid.toRows)
private def box27121_9_gram10_right : Option (Grid 12) := box27121_9_gram10_rightRows.map Grid.ofRows
private theorem box27121_9_gram10_right_eq : splitChild? row27121Orientation.signs box27121_9_gram10_run0 0 0 4 7 (-125335299288938) true = box27121_9_gram10_right := by decide +kernel

private def box27121_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram10_left.bind (run row27121Orientation.signs 4 0x73a8a87373a8a873))).map Grid.toRows)
private def box27121_9_gram11_run0 : Option (Grid 12) := box27121_9_gram11_run0Rows.map Grid.ofRows
private theorem box27121_9_gram11_run0_eq : (box27121_9_gram10_left.bind (run row27121Orientation.signs 4 0x73a8a87373a8a873)) = box27121_9_gram11_run0 := by decide +kernel

private theorem box27121_9_gram11_run : box27121_9_gram10_left.bind (run row27121Orientation.signs 4 0x73a8a87373a8a873) = box27121_9_gram11_run0 :=
  box27121_9_gram11_run0_eq

private def box27121_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram11_run0 0 0 0 7 (161441033371359) false).map Grid.toRows)
private def box27121_9_gram11_left : Option (Grid 12) := box27121_9_gram11_leftRows.map Grid.ofRows
private theorem box27121_9_gram11_left_eq : splitChild? row27121Orientation.signs box27121_9_gram11_run0 0 0 0 7 (161441033371359) false = box27121_9_gram11_left := by decide +kernel

private def box27121_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram11_run0 0 0 0 7 (161441033371359) true).map Grid.toRows)
private def box27121_9_gram11_right : Option (Grid 12) := box27121_9_gram11_rightRows.map Grid.ofRows
private theorem box27121_9_gram11_right_eq : splitChild? row27121Orientation.signs box27121_9_gram11_run0 0 0 0 7 (161441033371359) true = box27121_9_gram11_right := by decide +kernel

private def box27121_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram11_left.bind (run row27121Orientation.signs 1 0x6072))).map Grid.toRows)
private def box27121_9_gram12_run0 : Option (Grid 12) := box27121_9_gram12_run0Rows.map Grid.ofRows
private theorem box27121_9_gram12_run0_eq : (box27121_9_gram11_left.bind (run row27121Orientation.signs 1 0x6072)) = box27121_9_gram12_run0 := by decide +kernel

private theorem box27121_9_gram12_run : box27121_9_gram11_left.bind (run row27121Orientation.signs 1 0x6072) = box27121_9_gram12_run0 :=
  box27121_9_gram12_run0_eq

private def box27121_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram12_run0 0 0 4 7 (-166408770748390) false).map Grid.toRows)
private def box27121_9_gram12_left : Option (Grid 12) := box27121_9_gram12_leftRows.map Grid.ofRows
private theorem box27121_9_gram12_left_eq : splitChild? row27121Orientation.signs box27121_9_gram12_run0 0 0 4 7 (-166408770748390) false = box27121_9_gram12_left := by decide +kernel

private def box27121_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram12_run0 0 0 4 7 (-166408770748390) true).map Grid.toRows)
private def box27121_9_gram12_right : Option (Grid 12) := box27121_9_gram12_rightRows.map Grid.ofRows
private theorem box27121_9_gram12_right_eq : splitChild? row27121Orientation.signs box27121_9_gram12_run0 0 0 4 7 (-166408770748390) true = box27121_9_gram12_right := by decide +kernel

private def box27121_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram12_left.bind (run row27121Orientation.signs 12 0x85b6b573b7a8b3a8719586b471a4a194a974a87384737340))).map Grid.toRows)
private def box27121_9_gram13_run0 : Option (Grid 12) := box27121_9_gram13_run0Rows.map Grid.ofRows
private theorem box27121_9_gram13_run0_eq : (box27121_9_gram12_left.bind (run row27121Orientation.signs 12 0x85b6b573b7a8b3a8719586b471a4a194a974a87384737340)) = box27121_9_gram13_run0 := by decide +kernel

private theorem box27121_9_gram13_run : box27121_9_gram12_left.bind (run row27121Orientation.signs 12 0x85b6b573b7a8b3a8719586b471a4a194a974a87384737340) = box27121_9_gram13_run0 :=
  box27121_9_gram13_run0_eq

private def box27121_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram13_run0 0 0 0 7 (138420428953118) false).map Grid.toRows)
private def box27121_9_gram13_left : Option (Grid 12) := box27121_9_gram13_leftRows.map Grid.ofRows
private theorem box27121_9_gram13_left_eq : splitChild? row27121Orientation.signs box27121_9_gram13_run0 0 0 0 7 (138420428953118) false = box27121_9_gram13_left := by decide +kernel

private def box27121_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram13_run0 0 0 0 7 (138420428953118) true).map Grid.toRows)
private def box27121_9_gram13_right : Option (Grid 12) := box27121_9_gram13_rightRows.map Grid.ofRows
private theorem box27121_9_gram13_right_eq : splitChild? row27121Orientation.signs box27121_9_gram13_run0 0 0 0 7 (138420428953118) true = box27121_9_gram13_right := by decide +kernel

private def box27121_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram13_left.bind (run row27121Orientation.signs 32 0x539885b6b57386424231849093402130931032104297219782968695b7a290729281857182707130213085b6829686959275a2738273527380738571327073407130))).map Grid.toRows)
private def box27121_9_gram14_run0 : Option (Grid 12) := box27121_9_gram14_run0Rows.map Grid.ofRows
private theorem box27121_9_gram14_run0_eq : (box27121_9_gram13_left.bind (run row27121Orientation.signs 32 0x539885b6b57386424231849093402130931032104297219782968695b7a290729281857182707130213085b6829686959275a2738273527380738571327073407130)) = box27121_9_gram14_run0 := by decide +kernel

private def box27121_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram14_run0.bind (run row27121Orientation.signs 1 0x5398))).map Grid.toRows)
private def box27121_9_gram14_run32 : Option (Grid 12) := box27121_9_gram14_run32Rows.map Grid.ofRows
private theorem box27121_9_gram14_run32_eq : (box27121_9_gram14_run0.bind (run row27121Orientation.signs 1 0x5398)) = box27121_9_gram14_run32 := by decide +kernel

private theorem box27121_9_gram14_run : box27121_9_gram13_left.bind (run row27121Orientation.signs 33 0x539885b6b57386424231849093402130931032104297219782968695b7a290729281857182707130213085b6829686959275a2738273527380738571327073407130) = box27121_9_gram14_run32 :=
  run_from_eq row27121Orientation.signs 32 1 0x539885b6b57386424231849093402130931032104297219782968695b7a290729281857182707130213085b6829686959275a2738273527380738571327073407130 box27121_9_gram14_run0_eq (box27121_9_gram14_run32_eq)

def box27121_9_gram14 : Tree 12 := .close 33 0x539885b6b57386424231849093402130931032104297219782968695b7a290729281857182707130213085b6829686959275a2738273527380738571327073407130
private theorem box27121_9_gram14_checked : box27121_9_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box27121_9_gram14_run (by decide +kernel)

private def box27121_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram13_right.bind (run row27121Orientation.signs 23 0x2140213042103210429721878296928142318640713021308296927586b484738273527380736072327073407320))).map Grid.toRows)
private def box27121_9_gram15_run0 : Option (Grid 12) := box27121_9_gram15_run0Rows.map Grid.ofRows
private theorem box27121_9_gram15_run0_eq : (box27121_9_gram13_right.bind (run row27121Orientation.signs 23 0x2140213042103210429721878296928142318640713021308296927586b484738273527380736072327073407320)) = box27121_9_gram15_run0 := by decide +kernel

private theorem box27121_9_gram15_run : box27121_9_gram13_right.bind (run row27121Orientation.signs 23 0x2140213042103210429721878296928142318640713021308296927586b484738273527380736072327073407320) = box27121_9_gram15_run0 :=
  box27121_9_gram15_run0_eq

def box27121_9_gram15 : Tree 12 := .close 23 0x2140213042103210429721878296928142318640713021308296927586b484738273527380736072327073407320
private theorem box27121_9_gram15_checked : box27121_9_gram15.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27121_9_gram15_run (by decide +kernel)

def box27121_9_gram13 : Tree 12 := .split 12 0x85b6b573b7a8b3a8719586b471a4a194a974a87384737340 0 7 (138420428953118) box27121_9_gram14 box27121_9_gram15
private theorem box27121_9_gram13_checked : box27121_9_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box27121_9_gram13_run box27121_9_gram13_left_eq box27121_9_gram13_right_eq box27121_9_gram14_checked box27121_9_gram15_checked

private def box27121_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram12_right.bind (run row27121Orientation.signs 4 0x84a77195a9747140))).map Grid.toRows)
private def box27121_9_gram16_run0 : Option (Grid 12) := box27121_9_gram16_run0Rows.map Grid.ofRows
private theorem box27121_9_gram16_run0_eq : (box27121_9_gram12_right.bind (run row27121Orientation.signs 4 0x84a77195a9747140)) = box27121_9_gram16_run0 := by decide +kernel

private theorem box27121_9_gram16_run : box27121_9_gram12_right.bind (run row27121Orientation.signs 4 0x84a77195a9747140) = box27121_9_gram16_run0 :=
  box27121_9_gram16_run0_eq

private def box27121_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram16_run0 0 0 0 7 (138420428953118) false).map Grid.toRows)
private def box27121_9_gram16_left : Option (Grid 12) := box27121_9_gram16_leftRows.map Grid.ofRows
private theorem box27121_9_gram16_left_eq : splitChild? row27121Orientation.signs box27121_9_gram16_run0 0 0 0 7 (138420428953118) false = box27121_9_gram16_left := by decide +kernel

private def box27121_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_9_gram16_run0 0 0 0 7 (138420428953118) true).map Grid.toRows)
private def box27121_9_gram16_right : Option (Grid 12) := box27121_9_gram16_rightRows.map Grid.ofRows
private theorem box27121_9_gram16_right_eq : splitChild? row27121Orientation.signs box27121_9_gram16_run0 0 0 0 7 (138420428953118) true = box27121_9_gram16_right := by decide +kernel

private def box27121_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram16_left.bind (run row27121Orientation.signs 32 0x60545043604250815471423132807180827087404297928785b686b4807481438043b5328470827032708430b3a88073509173a021308273a073907232707340))).map Grid.toRows)
private def box27121_9_gram17_run0 : Option (Grid 12) := box27121_9_gram17_run0Rows.map Grid.ofRows
private theorem box27121_9_gram17_run0_eq : (box27121_9_gram16_left.bind (run row27121Orientation.signs 32 0x60545043604250815471423132807180827087404297928785b686b4807481438043b5328470827032708430b3a88073509173a021308273a073907232707340)) = box27121_9_gram17_run0 := by decide +kernel

private theorem box27121_9_gram17_run : box27121_9_gram16_left.bind (run row27121Orientation.signs 32 0x60545043604250815471423132807180827087404297928785b686b4807481438043b5328470827032708430b3a88073509173a021308273a073907232707340) = box27121_9_gram17_run0 :=
  box27121_9_gram17_run0_eq

def box27121_9_gram17 : Tree 12 := .close 32 0x60545043604250815471423132807180827087404297928785b686b4807481438043b5328470827032708430b3a88073509173a021308273a073907232707340
private theorem box27121_9_gram17_checked : box27121_9_gram17.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box27121_9_gram17_run (by decide +kernel)

private def box27121_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram16_right.bind (run row27121Orientation.signs 31 0x7420421042972187829692a471a4a273a132423173a0a37032708640213073a842979275a8738473a27382735273a0738073a07260723270734071307320))).map Grid.toRows)
private def box27121_9_gram18_run0 : Option (Grid 12) := box27121_9_gram18_run0Rows.map Grid.ofRows
private theorem box27121_9_gram18_run0_eq : (box27121_9_gram16_right.bind (run row27121Orientation.signs 31 0x7420421042972187829692a471a4a273a132423173a0a37032708640213073a842979275a8738473a27382735273a0738073a07260723270734071307320)) = box27121_9_gram18_run0 := by decide +kernel

private theorem box27121_9_gram18_run : box27121_9_gram16_right.bind (run row27121Orientation.signs 31 0x7420421042972187829692a471a4a273a132423173a0a37032708640213073a842979275a8738473a27382735273a0738073a07260723270734071307320) = box27121_9_gram18_run0 :=
  box27121_9_gram18_run0_eq

def box27121_9_gram18 : Tree 12 := .close 31 0x7420421042972187829692a471a4a273a132423173a0a37032708640213073a842979275a8738473a27382735273a0738073a07260723270734071307320
private theorem box27121_9_gram18_checked : box27121_9_gram18.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27121_9_gram18_run (by decide +kernel)

def box27121_9_gram16 : Tree 12 := .split 4 0x84a77195a9747140 0 7 (138420428953118) box27121_9_gram17 box27121_9_gram18
private theorem box27121_9_gram16_checked : box27121_9_gram16.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box27121_9_gram16_run box27121_9_gram16_left_eq box27121_9_gram16_right_eq box27121_9_gram17_checked box27121_9_gram18_checked

def box27121_9_gram12 : Tree 12 := .split 1 0x6072 4 7 (-166408770748390) box27121_9_gram13 box27121_9_gram16
private theorem box27121_9_gram12_checked : box27121_9_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box27121_9_gram12_run box27121_9_gram12_left_eq box27121_9_gram12_right_eq box27121_9_gram13_checked box27121_9_gram16_checked

private def box27121_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram11_right.bind (run row27121Orientation.signs 15 0x321032a721a3a273a143a37232702130732073a832a7a873a27332707320))).map Grid.toRows)
private def box27121_9_gram19_run0 : Option (Grid 12) := box27121_9_gram19_run0Rows.map Grid.ofRows
private theorem box27121_9_gram19_run0_eq : (box27121_9_gram11_right.bind (run row27121Orientation.signs 15 0x321032a721a3a273a143a37232702130732073a832a7a873a27332707320)) = box27121_9_gram19_run0 := by decide +kernel

private theorem box27121_9_gram19_run : box27121_9_gram11_right.bind (run row27121Orientation.signs 15 0x321032a721a3a273a143a37232702130732073a832a7a873a27332707320) = box27121_9_gram19_run0 :=
  box27121_9_gram19_run0_eq

def box27121_9_gram19 : Tree 12 := .close 15 0x321032a721a3a273a143a37232702130732073a832a7a873a27332707320
private theorem box27121_9_gram19_checked : box27121_9_gram19.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box27121_9_gram19_run (by decide +kernel)

def box27121_9_gram11 : Tree 12 := .split 4 0x73a8a87373a8a873 0 7 (161441033371359) box27121_9_gram12 box27121_9_gram19
private theorem box27121_9_gram11_checked : box27121_9_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27121_9_gram11_run box27121_9_gram11_left_eq box27121_9_gram11_right_eq box27121_9_gram12_checked box27121_9_gram19_checked

private def box27121_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_9_gram10_right.bind (run row27121Orientation.signs 23 0x60747642704260427032324142313240214021307320321073a8a8913240214042a7a29792b6b9a5a1957694a974))).map Grid.toRows)
private def box27121_9_gram20_run0 : Option (Grid 12) := box27121_9_gram20_run0Rows.map Grid.ofRows
private theorem box27121_9_gram20_run0_eq : (box27121_9_gram10_right.bind (run row27121Orientation.signs 23 0x60747642704260427032324142313240214021307320321073a8a8913240214042a7a29792b6b9a5a1957694a974)) = box27121_9_gram20_run0 := by decide +kernel

private theorem box27121_9_gram20_run : box27121_9_gram10_right.bind (run row27121Orientation.signs 23 0x60747642704260427032324142313240214021307320321073a8a8913240214042a7a29792b6b9a5a1957694a974) = box27121_9_gram20_run0 :=
  box27121_9_gram20_run0_eq

def box27121_9_gram20 : Tree 12 := .close 23 0x60747642704260427032324142313240214021307320321073a8a8913240214042a7a29792b6b9a5a1957694a974
private theorem box27121_9_gram20_checked : box27121_9_gram20.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27121_9_gram20_run (by decide +kernel)

def box27121_9_gram10 : Tree 12 := .split 9 0x73a8a87373a8a87373a8a87373a8a8737320 4 7 (-125335299288938) box27121_9_gram11 box27121_9_gram20
private theorem box27121_9_gram10_checked : box27121_9_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_9_gram10_run box27121_9_gram10_left_eq box27121_9_gram10_right_eq box27121_9_gram11_checked box27121_9_gram20_checked

def box27121_9_gram0 : Tree 12 := .split 13 0x42b6749573959275a9b454a350a3b043a0439041853121303210 0 7 (115399824534877) box27121_9_gram1 box27121_9_gram10
private theorem box27121_9_gram0_checked : box27121_9_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_9_start = true :=
  Tree.checkToFrom_split_eq box27121_9_gram0_run box27121_9_gram0_left_eq box27121_9_gram0_right_eq box27121_9_gram1_checked box27121_9_gram10_checked

def box27121_9 : CoherenceTree 12 := .box box27121_9_gram0

theorem box27121_9_checked : box27121_9.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27121_9_gram0)
    box27121_9_start_eq box27121_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
