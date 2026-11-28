module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17549 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17549_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17549Pattern row17549Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box17549_5_start : Option (Grid 12) := box17549_5_startRows.map Grid.ofRows
private theorem box17549_5_start_eq : (some (angleStart row17549Pattern row17549Cuts (205635062673177, 206004498580110))) = box17549_5_start := by decide +kernel

private def box17549_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_start.bind (run row17549Orientation.signs 9 0x21303210213032102130321097a521303210))).map Grid.toRows)
private def box17549_5_gram0_run0 : Option (Grid 12) := box17549_5_gram0_run0Rows.map Grid.ofRows
private theorem box17549_5_gram0_run0_eq : (box17549_5_start.bind (run row17549Orientation.signs 9 0x21303210213032102130321097a521303210)) = box17549_5_gram0_run0 := by decide +kernel

private theorem box17549_5_gram0_run : box17549_5_start.bind (run row17549Orientation.signs 9 0x21303210213032102130321097a521303210) = box17549_5_gram0_run0 :=
  box17549_5_gram0_run0_eq

private def box17549_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_5_gram0_run0 0 0 1 5 (114756288986714) false).map Grid.toRows)
private def box17549_5_gram0_left : Option (Grid 12) := box17549_5_gram0_leftRows.map Grid.ofRows
private theorem box17549_5_gram0_left_eq : splitChild? row17549Orientation.signs box17549_5_gram0_run0 0 0 1 5 (114756288986714) false = box17549_5_gram0_left := by decide +kernel

private def box17549_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_5_gram0_run0 0 0 1 5 (114756288986714) true).map Grid.toRows)
private def box17549_5_gram0_right : Option (Grid 12) := box17549_5_gram0_rightRows.map Grid.ofRows
private theorem box17549_5_gram0_right_eq : splitChild? row17549Orientation.signs box17549_5_gram0_run0 0 0 1 5 (114756288986714) true = box17549_5_gram0_right := by decide +kernel

private def box17549_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram0_left.bind (run row17549Orientation.signs 10 0x2154426564b26452426564b242656452426564b2))).map Grid.toRows)
private def box17549_5_gram1_run0 : Option (Grid 12) := box17549_5_gram1_run0Rows.map Grid.ofRows
private theorem box17549_5_gram1_run0_eq : (box17549_5_gram0_left.bind (run row17549Orientation.signs 10 0x2154426564b26452426564b242656452426564b2)) = box17549_5_gram1_run0 := by decide +kernel

private theorem box17549_5_gram1_run : box17549_5_gram0_left.bind (run row17549Orientation.signs 10 0x2154426564b26452426564b242656452426564b2) = box17549_5_gram1_run0 :=
  box17549_5_gram1_run0_eq

private def box17549_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_5_gram1_run0 0 0 1 2 (73064197544422) false).map Grid.toRows)
private def box17549_5_gram1_left : Option (Grid 12) := box17549_5_gram1_leftRows.map Grid.ofRows
private theorem box17549_5_gram1_left_eq : splitChild? row17549Orientation.signs box17549_5_gram1_run0 0 0 1 2 (73064197544422) false = box17549_5_gram1_left := by decide +kernel

private def box17549_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_5_gram1_run0 0 0 1 2 (73064197544422) true).map Grid.toRows)
private def box17549_5_gram1_right : Option (Grid 12) := box17549_5_gram1_rightRows.map Grid.ofRows
private theorem box17549_5_gram1_right_eq : splitChild? row17549Orientation.signs box17549_5_gram1_run0 0 0 1 2 (73064197544422) true = box17549_5_gram1_right := by decide +kernel

private def box17549_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram1_left.bind (run row17549Orientation.signs 32 0x9853986198515321859021b5918598b361b251b28072615286b185b182b1b261534150414031b5218521b3214321b960324085b650b621b570954265b154b05464b261b251b2b56251626152b14282b1b261b06150414031b5214321402121b661b261523241))).map Grid.toRows)
private def box17549_5_gram2_run0 : Option (Grid 12) := box17549_5_gram2_run0Rows.map Grid.ofRows
private theorem box17549_5_gram2_run0_eq : (box17549_5_gram1_left.bind (run row17549Orientation.signs 32 0x9853986198515321859021b5918598b361b251b28072615286b185b182b1b261534150414031b5218521b3214321b960324085b650b621b570954265b154b05464b261b251b2b56251626152b14282b1b261b06150414031b5214321402121b661b261523241)) = box17549_5_gram2_run0 := by decide +kernel

private def box17549_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram2_run0.bind (run row17549Orientation.signs 19 0x9853986198515321859021b5918598b361b251b28072615286b185b182b1b261534150414031))).map Grid.toRows)
private def box17549_5_gram2_run32 : Option (Grid 12) := box17549_5_gram2_run32Rows.map Grid.ofRows
private theorem box17549_5_gram2_run32_eq : (box17549_5_gram2_run0.bind (run row17549Orientation.signs 19 0x9853986198515321859021b5918598b361b251b28072615286b185b182b1b261534150414031)) = box17549_5_gram2_run32 := by decide +kernel

private theorem box17549_5_gram2_run : box17549_5_gram1_left.bind (run row17549Orientation.signs 51 0x9853986198515321859021b5918598b361b251b28072615286b185b182b1b261534150414031b5218521b3214321b960324085b650b621b570954265b154b05464b261b251b2b56251626152b14282b1b261b06150414031b5214321402121b661b261523241) = box17549_5_gram2_run32 :=
  run_from_eq row17549Orientation.signs 32 19 0x9853986198515321859021b5918598b361b251b28072615286b185b182b1b261534150414031b5218521b3214321b960324085b650b621b570954265b154b05464b261b251b2b56251626152b14282b1b261b06150414031b5214321402121b661b261523241 box17549_5_gram2_run0_eq (box17549_5_gram2_run32_eq)

def box17549_5_gram2 : Tree 12 := .close 51 0x9853986198515321859021b5918598b361b251b28072615286b185b182b1b261534150414031b5218521b3214321b960324085b650b621b570954265b154b05464b261b251b2b56251626152b14282b1b261b06150414031b5214321402121b661b261523241
private theorem box17549_5_gram2_checked : box17549_5_gram2.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box17549_5_gram2_run (by decide +kernel)

private def box17549_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210))).map Grid.toRows)
private def box17549_5_gram3_run0 : Option (Grid 12) := box17549_5_gram3_run0Rows.map Grid.ofRows
private theorem box17549_5_gram3_run0_eq : (box17549_5_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210)) = box17549_5_gram3_run0 := by decide +kernel

private theorem box17549_5_gram3_run : box17549_5_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210) = box17549_5_gram3_run0 :=
  box17549_5_gram3_run0_eq

def box17549_5_gram3 : Tree 12 := .close 6 0x652121b661b2615221303210
private theorem box17549_5_gram3_checked : box17549_5_gram3.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box17549_5_gram3_run (by decide +kernel)

def box17549_5_gram1 : Tree 12 := .split 10 0x2154426564b26452426564b242656452426564b2 1 2 (73064197544422) box17549_5_gram2 box17549_5_gram3
private theorem box17549_5_gram1_checked : box17549_5_gram1.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box17549_5_gram1_run box17549_5_gram1_left_eq box17549_5_gram1_right_eq box17549_5_gram2_checked box17549_5_gram3_checked

private def box17549_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram0_right.bind (run row17549Orientation.signs 26 0x42656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b24265))).map Grid.toRows)
private def box17549_5_gram4_run0 : Option (Grid 12) := box17549_5_gram4_run0Rows.map Grid.ofRows
private theorem box17549_5_gram4_run0_eq : (box17549_5_gram0_right.bind (run row17549Orientation.signs 26 0x42656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b24265)) = box17549_5_gram4_run0 := by decide +kernel

private theorem box17549_5_gram4_run : box17549_5_gram0_right.bind (run row17549Orientation.signs 26 0x42656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b24265) = box17549_5_gram4_run0 :=
  box17549_5_gram4_run0_eq

private def box17549_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_5_gram4_run0 0 0 1 2 (85077630362261) false).map Grid.toRows)
private def box17549_5_gram4_left : Option (Grid 12) := box17549_5_gram4_leftRows.map Grid.ofRows
private theorem box17549_5_gram4_left_eq : splitChild? row17549Orientation.signs box17549_5_gram4_run0 0 0 1 2 (85077630362261) false = box17549_5_gram4_left := by decide +kernel

private def box17549_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_5_gram4_run0 0 0 1 2 (85077630362261) true).map Grid.toRows)
private def box17549_5_gram4_right : Option (Grid 12) := box17549_5_gram4_rightRows.map Grid.ofRows
private theorem box17549_5_gram4_right_eq : splitChild? row17549Orientation.signs box17549_5_gram4_run0 0 0 1 2 (85077630362261) true = box17549_5_gram4_right := by decide +kernel

private def box17549_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram4_left.bind (run row17549Orientation.signs 13 0x4031432132404031432132404031432132404031432140213210))).map Grid.toRows)
private def box17549_5_gram5_run0 : Option (Grid 12) := box17549_5_gram5_run0Rows.map Grid.ofRows
private theorem box17549_5_gram5_run0_eq : (box17549_5_gram4_left.bind (run row17549Orientation.signs 13 0x4031432132404031432132404031432132404031432140213210)) = box17549_5_gram5_run0 := by decide +kernel

private theorem box17549_5_gram5_run : box17549_5_gram4_left.bind (run row17549Orientation.signs 13 0x4031432132404031432132404031432132404031432140213210) = box17549_5_gram5_run0 :=
  box17549_5_gram5_run0_eq

private def box17549_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_5_gram5_run0 0 0 1 5 (160380393783412) false).map Grid.toRows)
private def box17549_5_gram5_left : Option (Grid 12) := box17549_5_gram5_leftRows.map Grid.ofRows
private theorem box17549_5_gram5_left_eq : splitChild? row17549Orientation.signs box17549_5_gram5_run0 0 0 1 5 (160380393783412) false = box17549_5_gram5_left := by decide +kernel

private def box17549_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_5_gram5_run0 0 0 1 5 (160380393783412) true).map Grid.toRows)
private def box17549_5_gram5_right : Option (Grid 12) := box17549_5_gram5_rightRows.map Grid.ofRows
private theorem box17549_5_gram5_right_eq : splitChild? row17549Orientation.signs box17549_5_gram5_run0 0 0 1 5 (160380393783412) true = box17549_5_gram5_right := by decide +kernel

private def box17549_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram5_left.bind (run row17549Orientation.signs 12 0xb154b083807282b1b521b154b521b3217095b1545341b521))).map Grid.toRows)
private def box17549_5_gram6_run0 : Option (Grid 12) := box17549_5_gram6_run0Rows.map Grid.ofRows
private theorem box17549_5_gram6_run0_eq : (box17549_5_gram5_left.bind (run row17549Orientation.signs 12 0xb154b083807282b1b521b154b521b3217095b1545341b521)) = box17549_5_gram6_run0 := by decide +kernel

private theorem box17549_5_gram6_run : box17549_5_gram5_left.bind (run row17549Orientation.signs 12 0xb154b083807282b1b521b154b521b3217095b1545341b521) = box17549_5_gram6_run0 :=
  box17549_5_gram6_run0_eq

private def box17549_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_5_gram6_run0 0 0 1 2 (52030592299973) false).map Grid.toRows)
private def box17549_5_gram6_left : Option (Grid 12) := box17549_5_gram6_leftRows.map Grid.ofRows
private theorem box17549_5_gram6_left_eq : splitChild? row17549Orientation.signs box17549_5_gram6_run0 0 0 1 2 (52030592299973) false = box17549_5_gram6_left := by decide +kernel

private def box17549_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_5_gram6_run0 0 0 1 2 (52030592299973) true).map Grid.toRows)
private def box17549_5_gram6_right : Option (Grid 12) := box17549_5_gram6_rightRows.map Grid.ofRows
private theorem box17549_5_gram6_right_eq : splitChild? row17549Orientation.signs box17549_5_gram6_run0 0 0 1 2 (52030592299973) true = box17549_5_gram6_right := by decide +kernel

private def box17549_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram6_left.bind (run row17549Orientation.signs 32 0x328773a4743282b143213240421073b8a395b154b783b73253414031b521b32143213240421073b87395b154b73253414031b521b32143213240421073b8b7957395b154b26153414031b521b3214321b9604210b154b0836152b0428032b26132414031b521b321532143214021324061204210))).map Grid.toRows)
private def box17549_5_gram7_run0 : Option (Grid 12) := box17549_5_gram7_run0Rows.map Grid.ofRows
private theorem box17549_5_gram7_run0_eq : (box17549_5_gram6_left.bind (run row17549Orientation.signs 32 0x328773a4743282b143213240421073b8a395b154b783b73253414031b521b32143213240421073b87395b154b73253414031b521b32143213240421073b8b7957395b154b26153414031b521b3214321b9604210b154b0836152b0428032b26132414031b521b321532143214021324061204210)) = box17549_5_gram7_run0 := by decide +kernel

private def box17549_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram7_run0.bind (run row17549Orientation.signs 26 0x328773a4743282b143213240421073b8a395b154b783b73253414031b521b32143213240421073b87395b154b73253414031b521))).map Grid.toRows)
private def box17549_5_gram7_run32 : Option (Grid 12) := box17549_5_gram7_run32Rows.map Grid.ofRows
private theorem box17549_5_gram7_run32_eq : (box17549_5_gram7_run0.bind (run row17549Orientation.signs 26 0x328773a4743282b143213240421073b8a395b154b783b73253414031b521b32143213240421073b87395b154b73253414031b521)) = box17549_5_gram7_run32 := by decide +kernel

private theorem box17549_5_gram7_run : box17549_5_gram6_left.bind (run row17549Orientation.signs 58 0x328773a4743282b143213240421073b8a395b154b783b73253414031b521b32143213240421073b87395b154b73253414031b521b32143213240421073b8b7957395b154b26153414031b521b3214321b9604210b154b0836152b0428032b26132414031b521b321532143214021324061204210) = box17549_5_gram7_run32 :=
  run_from_eq row17549Orientation.signs 32 26 0x328773a4743282b143213240421073b8a395b154b783b73253414031b521b32143213240421073b87395b154b73253414031b521b32143213240421073b8b7957395b154b26153414031b521b3214321b9604210b154b0836152b0428032b26132414031b521b321532143214021324061204210 box17549_5_gram7_run0_eq (box17549_5_gram7_run32_eq)

def box17549_5_gram7 : Tree 12 := .close 58 0x328773a4743282b143213240421073b8a395b154b783b73253414031b521b32143213240421073b87395b154b73253414031b521b32143213240421073b8b7957395b154b26153414031b521b3214321b9604210b154b0836152b0428032b26132414031b521b321532143214021324061204210
private theorem box17549_5_gram7_checked : box17549_5_gram7.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box17549_5_gram7_run (by decide +kernel)

private def box17549_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram6_right.bind (run row17549Orientation.signs 31 0x328773a474a3a372743273b8b73273b8a243b732b781b32173b8b7657182b732713282b1a3957395b154738282b1a3418231b521b3215321432171203210))).map Grid.toRows)
private def box17549_5_gram8_run0 : Option (Grid 12) := box17549_5_gram8_run0Rows.map Grid.ofRows
private theorem box17549_5_gram8_run0_eq : (box17549_5_gram6_right.bind (run row17549Orientation.signs 31 0x328773a474a3a372743273b8b73273b8a243b732b781b32173b8b7657182b732713282b1a3957395b154738282b1a3418231b521b3215321432171203210)) = box17549_5_gram8_run0 := by decide +kernel

private theorem box17549_5_gram8_run : box17549_5_gram6_right.bind (run row17549Orientation.signs 31 0x328773a474a3a372743273b8b73273b8a243b732b781b32173b8b7657182b732713282b1a3957395b154738282b1a3418231b521b3215321432171203210) = box17549_5_gram8_run0 :=
  box17549_5_gram8_run0_eq

def box17549_5_gram8 : Tree 12 := .close 31 0x328773a474a3a372743273b8b73273b8a243b732b781b32173b8b7657182b732713282b1a3957395b154738282b1a3418231b521b3215321432171203210
private theorem box17549_5_gram8_checked : box17549_5_gram8.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box17549_5_gram8_run (by decide +kernel)

def box17549_5_gram6 : Tree 12 := .split 12 0xb154b083807282b1b521b154b521b3217095b1545341b521 1 2 (52030592299973) box17549_5_gram7 box17549_5_gram8
private theorem box17549_5_gram6_checked : box17549_5_gram6.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box17549_5_gram6_run box17549_5_gram6_left_eq box17549_5_gram6_right_eq box17549_5_gram7_checked box17549_5_gram8_checked

private def box17549_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram5_right.bind (run row17549Orientation.signs 3 0x403143212154))).map Grid.toRows)
private def box17549_5_gram9_run0 : Option (Grid 12) := box17549_5_gram9_run0Rows.map Grid.ofRows
private theorem box17549_5_gram9_run0_eq : (box17549_5_gram5_right.bind (run row17549Orientation.signs 3 0x403143212154)) = box17549_5_gram9_run0 := by decide +kernel

private theorem box17549_5_gram9_run : box17549_5_gram5_right.bind (run row17549Orientation.signs 3 0x403143212154) = box17549_5_gram9_run0 :=
  box17549_5_gram9_run0_eq

private def box17549_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_5_gram9_run0 0 0 1 2 (54835455522824) false).map Grid.toRows)
private def box17549_5_gram9_left : Option (Grid 12) := box17549_5_gram9_leftRows.map Grid.ofRows
private theorem box17549_5_gram9_left_eq : splitChild? row17549Orientation.signs box17549_5_gram9_run0 0 0 1 2 (54835455522824) false = box17549_5_gram9_left := by decide +kernel

private def box17549_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_5_gram9_run0 0 0 1 2 (54835455522824) true).map Grid.toRows)
private def box17549_5_gram9_right : Option (Grid 12) := box17549_5_gram9_rightRows.map Grid.ofRows
private theorem box17549_5_gram9_right_eq : splitChild? row17549Orientation.signs box17549_5_gram9_run0 0 0 1 2 (54835455522824) true = box17549_5_gram9_right := by decide +kernel

private def box17549_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram9_left.bind (run row17549Orientation.signs 32 0xb182b172817282b1b781b2818271218771a4b1427432713282b14321324073b873952154425353414031b721b32153214321324071a421544253a143b14251427432b261534140314321402132407420a3957095215442535142403143213240531042537152514253413241403153214321502140213240612051204210))).map Grid.toRows)
private def box17549_5_gram10_run0 : Option (Grid 12) := box17549_5_gram10_run0Rows.map Grid.ofRows
private theorem box17549_5_gram10_run0_eq : (box17549_5_gram9_left.bind (run row17549Orientation.signs 32 0xb182b172817282b1b781b2818271218771a4b1427432713282b14321324073b873952154425353414031b721b32153214321324071a421544253a143b14251427432b261534140314321402132407420a3957095215442535142403143213240531042537152514253413241403153214321502140213240612051204210)) = box17549_5_gram10_run0 := by decide +kernel

private def box17549_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram10_run0.bind (run row17549Orientation.signs 31 0xb182b172817282b1b781b2818271218771a4b1427432713282b14321324073b873952154425353414031b721b32153214321324071a421544253a143b142))).map Grid.toRows)
private def box17549_5_gram10_run32 : Option (Grid 12) := box17549_5_gram10_run32Rows.map Grid.ofRows
private theorem box17549_5_gram10_run32_eq : (box17549_5_gram10_run0.bind (run row17549Orientation.signs 31 0xb182b172817282b1b781b2818271218771a4b1427432713282b14321324073b873952154425353414031b721b32153214321324071a421544253a143b142)) = box17549_5_gram10_run32 := by decide +kernel

private theorem box17549_5_gram10_run : box17549_5_gram9_left.bind (run row17549Orientation.signs 63 0xb182b172817282b1b781b2818271218771a4b1427432713282b14321324073b873952154425353414031b721b32153214321324071a421544253a143b14251427432b261534140314321402132407420a3957095215442535142403143213240531042537152514253413241403153214321502140213240612051204210) = box17549_5_gram10_run32 :=
  run_from_eq row17549Orientation.signs 32 31 0xb182b172817282b1b781b2818271218771a4b1427432713282b14321324073b873952154425353414031b721b32153214321324071a421544253a143b14251427432b261534140314321402132407420a3957095215442535142403143213240531042537152514253413241403153214321502140213240612051204210 box17549_5_gram10_run0_eq (box17549_5_gram10_run32_eq)

def box17549_5_gram10 : Tree 12 := .close 63 0xb182b172817282b1b781b2818271218771a4b1427432713282b14321324073b873952154425353414031b721b32153214321324071a421544253a143b14251427432b261534140314321402132407420a3957095215442535142403143213240531042537152514253413241403153214321502140213240612051204210
private theorem box17549_5_gram10_checked : box17549_5_gram10.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box17549_5_gram10_run (by decide +kernel)

private def box17549_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram9_right.bind (run row17549Orientation.signs 11 0x738282b1b14271204253703282315321432153203210))).map Grid.toRows)
private def box17549_5_gram11_run0 : Option (Grid 12) := box17549_5_gram11_run0Rows.map Grid.ofRows
private theorem box17549_5_gram11_run0_eq : (box17549_5_gram9_right.bind (run row17549Orientation.signs 11 0x738282b1b14271204253703282315321432153203210)) = box17549_5_gram11_run0 := by decide +kernel

private theorem box17549_5_gram11_run : box17549_5_gram9_right.bind (run row17549Orientation.signs 11 0x738282b1b14271204253703282315321432153203210) = box17549_5_gram11_run0 :=
  box17549_5_gram11_run0_eq

private def box17549_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_5_gram11_run0 0 0 1 5 (183192446181761) false).map Grid.toRows)
private def box17549_5_gram11_left : Option (Grid 12) := box17549_5_gram11_leftRows.map Grid.ofRows
private theorem box17549_5_gram11_left_eq : splitChild? row17549Orientation.signs box17549_5_gram11_run0 0 0 1 5 (183192446181761) false = box17549_5_gram11_left := by decide +kernel

private def box17549_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_5_gram11_run0 0 0 1 5 (183192446181761) true).map Grid.toRows)
private def box17549_5_gram11_right : Option (Grid 12) := box17549_5_gram11_rightRows.map Grid.ofRows
private theorem box17549_5_gram11_right_eq : splitChild? row17549Orientation.signs box17549_5_gram11_run0 0 0 1 5 (183192446181761) true = box17549_5_gram11_right := by decide +kernel

private def box17549_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram11_left.bind (run row17549Orientation.signs 32 0xb973b972b372b342b732b781b96073a973b8b2a792a7a39797a57395a37571a4ba7495739753a243a143a372b73275327432b78173b897a573a571a4a143a372b7327532743273b8b732b781b02173b8b083a24392437182b342b7327132803282b1b261a3957395b15442536152b3424251b5215321))).map Grid.toRows)
private def box17549_5_gram12_run0 : Option (Grid 12) := box17549_5_gram12_run0Rows.map Grid.ofRows
private theorem box17549_5_gram12_run0_eq : (box17549_5_gram11_left.bind (run row17549Orientation.signs 32 0xb973b972b372b342b732b781b96073a973b8b2a792a7a39797a57395a37571a4ba7495739753a243a143a372b73275327432b78173b897a573a571a4a143a372b7327532743273b8b732b781b02173b8b083a24392437182b342b7327132803282b1b261a3957395b15442536152b3424251b5215321)) = box17549_5_gram12_run0 := by decide +kernel

private def box17549_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram12_run0.bind (run row17549Orientation.signs 27 0xb973b972b372b342b732b781b96073a973b8b2a792a7a39797a57395a37571a4ba7495739753a243a143a372b73275327432b78173b8))).map Grid.toRows)
private def box17549_5_gram12_run32 : Option (Grid 12) := box17549_5_gram12_run32Rows.map Grid.ofRows
private theorem box17549_5_gram12_run32_eq : (box17549_5_gram12_run0.bind (run row17549Orientation.signs 27 0xb973b972b372b342b732b781b96073a973b8b2a792a7a39797a57395a37571a4ba7495739753a243a143a372b73275327432b78173b8)) = box17549_5_gram12_run32 := by decide +kernel

private theorem box17549_5_gram12_run : box17549_5_gram11_left.bind (run row17549Orientation.signs 59 0xb973b972b372b342b732b781b96073a973b8b2a792a7a39797a57395a37571a4ba7495739753a243a143a372b73275327432b78173b897a573a571a4a143a372b7327532743273b8b732b781b02173b8b083a24392437182b342b7327132803282b1b261a3957395b15442536152b3424251b5215321) = box17549_5_gram12_run32 :=
  run_from_eq row17549Orientation.signs 32 27 0xb973b972b372b342b732b781b96073a973b8b2a792a7a39797a57395a37571a4ba7495739753a243a143a372b73275327432b78173b897a573a571a4a143a372b7327532743273b8b732b781b02173b8b083a24392437182b342b7327132803282b1b261a3957395b15442536152b3424251b5215321 box17549_5_gram12_run0_eq (box17549_5_gram12_run32_eq)

def box17549_5_gram12 : Tree 12 := .close 59 0xb973b972b372b342b732b781b96073a973b8b2a792a7a39797a57395a37571a4ba7495739753a243a143a372b73275327432b78173b897a573a571a4a143a372b7327532743273b8b732b781b02173b8b083a24392437182b342b7327132803282b1b261a3957395b15442536152b3424251b5215321
private theorem box17549_5_gram12_checked : box17549_5_gram12.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box17549_5_gram12_run (by decide +kernel)

private def box17549_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram11_right.bind (run row17549Orientation.signs 32 0x6052504242614061603161306397739697a59753756276b1b7817690976063a973b85397709697a5a675a37571a471b270b275327432703276b1b781b721762173b871a471b27432b781b72173b8a1b771a4ba74a143b73274327132b78173b8a37571a4b7327432713273b8b73273b863426142b732b021b083a14373826452b342b142803282b1a3954253b142531042536152605253215021))).map Grid.toRows)
private def box17549_5_gram13_run0 : Option (Grid 12) := box17549_5_gram13_run0Rows.map Grid.ofRows
private theorem box17549_5_gram13_run0_eq : (box17549_5_gram11_right.bind (run row17549Orientation.signs 32 0x6052504242614061603161306397739697a59753756276b1b7817690976063a973b85397709697a5a675a37571a471b270b275327432703276b1b781b721762173b871a471b27432b781b72173b8a1b771a4ba74a143b73274327132b78173b8a37571a4b7327432713273b8b73273b863426142b732b021b083a14373826452b342b142803282b1a3954253b142531042536152605253215021)) = box17549_5_gram13_run0 := by decide +kernel

private def box17549_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram13_run0.bind (run row17549Orientation.signs 32 0x6052504242614061603161306397739697a59753756276b1b7817690976063a973b85397709697a5a675a37571a471b270b275327432703276b1b781b721762173b871a471b27432b781b72173b8a1b771a4ba74a143b7327432))).map Grid.toRows)
private def box17549_5_gram13_run32 : Option (Grid 12) := box17549_5_gram13_run32Rows.map Grid.ofRows
private theorem box17549_5_gram13_run32_eq : (box17549_5_gram13_run0.bind (run row17549Orientation.signs 32 0x6052504242614061603161306397739697a59753756276b1b7817690976063a973b85397709697a5a675a37571a471b270b275327432703276b1b781b721762173b871a471b27432b781b72173b8a1b771a4ba74a143b7327432)) = box17549_5_gram13_run32 := by decide +kernel

private def box17549_5_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram13_run32.bind (run row17549Orientation.signs 13 0x6052504242614061603161306397739697a59753756276b1b781))).map Grid.toRows)
private def box17549_5_gram13_run64 : Option (Grid 12) := box17549_5_gram13_run64Rows.map Grid.ofRows
private theorem box17549_5_gram13_run64_eq : (box17549_5_gram13_run32.bind (run row17549Orientation.signs 13 0x6052504242614061603161306397739697a59753756276b1b781)) = box17549_5_gram13_run64 := by decide +kernel

private theorem box17549_5_gram13_run : box17549_5_gram11_right.bind (run row17549Orientation.signs 77 0x6052504242614061603161306397739697a59753756276b1b7817690976063a973b85397709697a5a675a37571a471b270b275327432703276b1b781b721762173b871a471b27432b781b72173b8a1b771a4ba74a143b73274327132b78173b8a37571a4b7327432713273b8b73273b863426142b732b021b083a14373826452b342b142803282b1a3954253b142531042536152605253215021) = box17549_5_gram13_run64 :=
  run_from_eq row17549Orientation.signs 32 45 0x6052504242614061603161306397739697a59753756276b1b7817690976063a973b85397709697a5a675a37571a471b270b275327432703276b1b781b721762173b871a471b27432b781b72173b8a1b771a4ba74a143b73274327132b78173b8a37571a4b7327432713273b8b73273b863426142b732b021b083a14373826452b342b142803282b1a3954253b142531042536152605253215021 box17549_5_gram13_run0_eq (run_from_eq row17549Orientation.signs 32 13 0x6052504242614061603161306397739697a59753756276b1b7817690976063a973b85397709697a5a675a37571a471b270b275327432703276b1b781b721762173b871a471b27432b781b72173b8a1b771a4ba74a143b7327432 box17549_5_gram13_run32_eq (box17549_5_gram13_run64_eq))

def box17549_5_gram13 : Tree 12 := .close 77 0x6052504242614061603161306397739697a59753756276b1b7817690976063a973b85397709697a5a675a37571a471b270b275327432703276b1b781b721762173b871a471b27432b781b72173b8a1b771a4ba74a143b73274327132b78173b8a37571a4b7327432713273b8b73273b863426142b732b021b083a14373826452b342b142803282b1a3954253b142531042536152605253215021
private theorem box17549_5_gram13_checked : box17549_5_gram13.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box17549_5_gram13_run (by decide +kernel)

def box17549_5_gram11 : Tree 12 := .split 11 0x738282b1b14271204253703282315321432153203210 1 5 (183192446181761) box17549_5_gram12 box17549_5_gram13
private theorem box17549_5_gram11_checked : box17549_5_gram11.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box17549_5_gram11_run box17549_5_gram11_left_eq box17549_5_gram11_right_eq box17549_5_gram12_checked box17549_5_gram13_checked

def box17549_5_gram9 : Tree 12 := .split 3 0x403143212154 1 2 (54835455522824) box17549_5_gram10 box17549_5_gram11
private theorem box17549_5_gram9_checked : box17549_5_gram9.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box17549_5_gram9_run box17549_5_gram9_left_eq box17549_5_gram9_right_eq box17549_5_gram10_checked box17549_5_gram11_checked

def box17549_5_gram5 : Tree 12 := .split 13 0x4031432132404031432132404031432132404031432140213210 1 5 (160380393783412) box17549_5_gram6 box17549_5_gram9
private theorem box17549_5_gram5_checked : box17549_5_gram5.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box17549_5_gram5_run box17549_5_gram5_left_eq box17549_5_gram5_right_eq box17549_5_gram6_checked box17549_5_gram9_checked

private def box17549_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram4_right.bind (run row17549Orientation.signs 32 0xb25442a3b283a2734253a24373b253b243b2b382b562b34282b1b781b28182315321432121303210a395a375426564b27382b1827182516261528132713282b1b281a3418231b5215321432121307120321061b2813282b18231213053203210))).map Grid.toRows)
private def box17549_5_gram14_run0 : Option (Grid 12) := box17549_5_gram14_run0Rows.map Grid.ofRows
private theorem box17549_5_gram14_run0_eq : (box17549_5_gram4_right.bind (run row17549Orientation.signs 32 0xb25442a3b283a2734253a24373b253b243b2b382b562b34282b1b781b28182315321432121303210a395a375426564b27382b1827182516261528132713282b1b281a3418231b5215321432121307120321061b2813282b18231213053203210)) = box17549_5_gram14_run0 := by decide +kernel

private def box17549_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_5_gram14_run0.bind (run row17549Orientation.signs 16 0xb25442a3b283a2734253a24373b253b243b2b382b562b34282b1b781b2818231))).map Grid.toRows)
private def box17549_5_gram14_run32 : Option (Grid 12) := box17549_5_gram14_run32Rows.map Grid.ofRows
private theorem box17549_5_gram14_run32_eq : (box17549_5_gram14_run0.bind (run row17549Orientation.signs 16 0xb25442a3b283a2734253a24373b253b243b2b382b562b34282b1b781b2818231)) = box17549_5_gram14_run32 := by decide +kernel

private theorem box17549_5_gram14_run : box17549_5_gram4_right.bind (run row17549Orientation.signs 48 0xb25442a3b283a2734253a24373b253b243b2b382b562b34282b1b781b28182315321432121303210a395a375426564b27382b1827182516261528132713282b1b281a3418231b5215321432121307120321061b2813282b18231213053203210) = box17549_5_gram14_run32 :=
  run_from_eq row17549Orientation.signs 32 16 0xb25442a3b283a2734253a24373b253b243b2b382b562b34282b1b781b28182315321432121303210a395a375426564b27382b1827182516261528132713282b1b281a3418231b5215321432121307120321061b2813282b18231213053203210 box17549_5_gram14_run0_eq (box17549_5_gram14_run32_eq)

def box17549_5_gram14 : Tree 12 := .close 48 0xb25442a3b283a2734253a24373b253b243b2b382b562b34282b1b781b28182315321432121303210a395a375426564b27382b1827182516261528132713282b1b281a3418231b5215321432121307120321061b2813282b18231213053203210
private theorem box17549_5_gram14_checked : box17549_5_gram14.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box17549_5_gram14_run (by decide +kernel)

def box17549_5_gram4 : Tree 12 := .split 26 0x42656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b24265 1 2 (85077630362261) box17549_5_gram5 box17549_5_gram14
private theorem box17549_5_gram4_checked : box17549_5_gram4.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box17549_5_gram4_run box17549_5_gram4_left_eq box17549_5_gram4_right_eq box17549_5_gram5_checked box17549_5_gram14_checked

def box17549_5_gram0 : Tree 12 := .split 9 0x21303210213032102130321097a521303210 1 5 (114756288986714) box17549_5_gram1 box17549_5_gram4
private theorem box17549_5_gram0_checked : box17549_5_gram0.checkToFrom row17549Orientation.signs (fun _ => false) box17549_5_start = true :=
  Tree.checkToFrom_split_eq box17549_5_gram0_run box17549_5_gram0_left_eq box17549_5_gram0_right_eq box17549_5_gram1_checked box17549_5_gram4_checked

def box17549_5 : CoherenceTree 12 := .box box17549_5_gram0

theorem box17549_5_checked : box17549_5.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17549Pattern) (s := row17549Orientation.signs) (cuts := row17549Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box17549_5_gram0)
    box17549_5_start_eq box17549_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
