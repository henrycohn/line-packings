module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21998 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21998_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21998Pattern row21998Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box21998_0_start : Option (Grid 12) := box21998_0_startRows.map Grid.ofRows
private theorem box21998_0_start_eq : (some (angleStart row21998Pattern row21998Cuts (203787883138514, 204157319045446))) = box21998_0_start := by decide +kernel

private def box21998_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_start.bind (run row21998Orientation.signs 18 0x215321303210215321303210215332102153213032108496b09321538531946021303210))).map Grid.toRows)
private def box21998_0_gram0_run0 : Option (Grid 12) := box21998_0_gram0_run0Rows.map Grid.ofRows
private theorem box21998_0_gram0_run0_eq : (box21998_0_start.bind (run row21998Orientation.signs 18 0x215321303210215321303210215332102153213032108496b09321538531946021303210)) = box21998_0_gram0_run0 := by decide +kernel

private theorem box21998_0_gram0_run : box21998_0_start.bind (run row21998Orientation.signs 18 0x215321303210215321303210215332102153213032108496b09321538531946021303210) = box21998_0_gram0_run0 :=
  box21998_0_gram0_run0_eq

private def box21998_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_0_gram0_run0 0 0 2 8 (104215817348903) false).map Grid.toRows)
private def box21998_0_gram0_left : Option (Grid 12) := box21998_0_gram0_leftRows.map Grid.ofRows
private theorem box21998_0_gram0_left_eq : splitChild? row21998Orientation.signs box21998_0_gram0_run0 0 0 2 8 (104215817348903) false = box21998_0_gram0_left := by decide +kernel

private def box21998_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_0_gram0_run0 0 0 2 8 (104215817348903) true).map Grid.toRows)
private def box21998_0_gram0_right : Option (Grid 12) := box21998_0_gram0_rightRows.map Grid.ofRows
private theorem box21998_0_gram0_right_eq : splitChild? row21998Orientation.signs box21998_0_gram0_run0 0 0 2 8 (104215817348903) true = box21998_0_gram0_right := by decide +kernel

private def box21998_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_gram0_left.bind (run row21998Orientation.signs 16 0xb69080b97398b051321097b8b832b132502121303210b753b253215321303210))).map Grid.toRows)
private def box21998_0_gram1_run0 : Option (Grid 12) := box21998_0_gram1_run0Rows.map Grid.ofRows
private theorem box21998_0_gram1_run0_eq : (box21998_0_gram0_left.bind (run row21998Orientation.signs 16 0xb69080b97398b051321097b8b832b132502121303210b753b253215321303210)) = box21998_0_gram1_run0 := by decide +kernel

private theorem box21998_0_gram1_run : box21998_0_gram0_left.bind (run row21998Orientation.signs 16 0xb69080b97398b051321097b8b832b132502121303210b753b253215321303210) = box21998_0_gram1_run0 :=
  box21998_0_gram1_run0_eq

private def box21998_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_0_gram1_run0 0 0 0 8 (133556699046553) false).map Grid.toRows)
private def box21998_0_gram1_left : Option (Grid 12) := box21998_0_gram1_leftRows.map Grid.ofRows
private theorem box21998_0_gram1_left_eq : splitChild? row21998Orientation.signs box21998_0_gram1_run0 0 0 0 8 (133556699046553) false = box21998_0_gram1_left := by decide +kernel

private def box21998_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_0_gram1_run0 0 0 0 8 (133556699046553) true).map Grid.toRows)
private def box21998_0_gram1_right : Option (Grid 12) := box21998_0_gram1_rightRows.map Grid.ofRows
private theorem box21998_0_gram1_right_eq : splitChild? row21998Orientation.signs box21998_0_gram1_run0 0 0 0 8 (133556699046553) true = box21998_0_gram1_right := by decide +kernel

private def box21998_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_gram1_left.bind (run row21998Orientation.signs 32 0x408780b6b0867094908386b260b2b68284729781b05142b0b6908690b49084907490b1909780918094608130b1207120821074ba80b9b09882b6429691b592839083b753b253215395b2b1327032b051b690b4909460321080b997b87398b198b09897839283908373827182b832b132918021808210))).map Grid.toRows)
private def box21998_0_gram2_run0 : Option (Grid 12) := box21998_0_gram2_run0Rows.map Grid.ofRows
private theorem box21998_0_gram2_run0_eq : (box21998_0_gram1_left.bind (run row21998Orientation.signs 32 0x408780b6b0867094908386b260b2b68284729781b05142b0b6908690b49084907490b1909780918094608130b1207120821074ba80b9b09882b6429691b592839083b753b253215395b2b1327032b051b690b4909460321080b997b87398b198b09897839283908373827182b832b132918021808210)) = box21998_0_gram2_run0 := by decide +kernel

private def box21998_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_gram2_run0.bind (run row21998Orientation.signs 27 0x408780b6b0867094908386b260b2b68284729781b05142b0b6908690b49084907490b1909780918094608130b1207120821074ba80b9))).map Grid.toRows)
private def box21998_0_gram2_run32 : Option (Grid 12) := box21998_0_gram2_run32Rows.map Grid.ofRows
private theorem box21998_0_gram2_run32_eq : (box21998_0_gram2_run0.bind (run row21998Orientation.signs 27 0x408780b6b0867094908386b260b2b68284729781b05142b0b6908690b49084907490b1909780918094608130b1207120821074ba80b9)) = box21998_0_gram2_run32 := by decide +kernel

private theorem box21998_0_gram2_run : box21998_0_gram1_left.bind (run row21998Orientation.signs 59 0x408780b6b0867094908386b260b2b68284729781b05142b0b6908690b49084907490b1909780918094608130b1207120821074ba80b9b09882b6429691b592839083b753b253215395b2b1327032b051b690b4909460321080b997b87398b198b09897839283908373827182b832b132918021808210) = box21998_0_gram2_run32 :=
  run_from_eq row21998Orientation.signs 32 27 0x408780b6b0867094908386b260b2b68284729781b05142b0b6908690b49084907490b1909780918094608130b1207120821074ba80b9b09882b6429691b592839083b753b253215395b2b1327032b051b690b4909460321080b997b87398b198b09897839283908373827182b832b132918021808210 box21998_0_gram2_run0_eq (box21998_0_gram2_run32_eq)

def box21998_0_gram2 : Tree 12 := .close 59 0x408780b6b0867094908386b260b2b68284729781b05142b0b6908690b49084907490b1909780918094608130b1207120821074ba80b9b09882b6429691b592839083b753b253215395b2b1327032b051b690b4909460321080b997b87398b198b09897839283908373827182b832b132918021808210
private theorem box21998_0_gram2_checked : box21998_0_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box21998_0_gram2_run (by decide +kernel)

private def box21998_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_gram1_right.bind (run row21998Orientation.signs 2 0x71207082))).map Grid.toRows)
private def box21998_0_gram3_run0 : Option (Grid 12) := box21998_0_gram3_run0Rows.map Grid.ofRows
private theorem box21998_0_gram3_run0_eq : (box21998_0_gram1_right.bind (run row21998Orientation.signs 2 0x71207082)) = box21998_0_gram3_run0 := by decide +kernel

private theorem box21998_0_gram3_run : box21998_0_gram1_right.bind (run row21998Orientation.signs 2 0x71207082) = box21998_0_gram3_run0 :=
  box21998_0_gram3_run0_eq

private def box21998_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_0_gram3_run0 0 0 2 8 (58912847711406) false).map Grid.toRows)
private def box21998_0_gram3_left : Option (Grid 12) := box21998_0_gram3_leftRows.map Grid.ofRows
private theorem box21998_0_gram3_left_eq : splitChild? row21998Orientation.signs box21998_0_gram3_run0 0 0 2 8 (58912847711406) false = box21998_0_gram3_left := by decide +kernel

private def box21998_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_0_gram3_run0 0 0 2 8 (58912847711406) true).map Grid.toRows)
private def box21998_0_gram3_right : Option (Grid 12) := box21998_0_gram3_rightRows.map Grid.ofRows
private theorem box21998_0_gram3_right_eq : splitChild? row21998Orientation.signs box21998_0_gram3_run0 0 0 2 8 (58912847711406) true = box21998_0_gram3_right := by decide +kernel

private def box21998_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_gram3_left.bind (run row21998Orientation.signs 13 0x32b5b2939283b38282b932b9b28692b39283b25386b2b382b832))).map Grid.toRows)
private def box21998_0_gram4_run0 : Option (Grid 12) := box21998_0_gram4_run0Rows.map Grid.ofRows
private theorem box21998_0_gram4_run0_eq : (box21998_0_gram3_left.bind (run row21998Orientation.signs 13 0x32b5b2939283b38282b932b9b28692b39283b25386b2b382b832)) = box21998_0_gram4_run0 := by decide +kernel

private theorem box21998_0_gram4_run : box21998_0_gram3_left.bind (run row21998Orientation.signs 13 0x32b5b2939283b38282b932b9b28692b39283b25386b2b382b832) = box21998_0_gram4_run0 :=
  box21998_0_gram4_run0_eq

def box21998_0_gram4 : Tree 12 := .close 13 0x32b5b2939283b38282b932b9b28692b39283b25386b2b382b832
private theorem box21998_0_gram4_checked : box21998_0_gram4.checkToFrom row21998Orientation.signs (fun _ => false) box21998_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box21998_0_gram4_run (by decide +kernel)

private def box21998_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_gram3_right.bind (run row21998Orientation.signs 5 0x9783b753715373827182))).map Grid.toRows)
private def box21998_0_gram5_run0 : Option (Grid 12) := box21998_0_gram5_run0Rows.map Grid.ofRows
private theorem box21998_0_gram5_run0_eq : (box21998_0_gram3_right.bind (run row21998Orientation.signs 5 0x9783b753715373827182)) = box21998_0_gram5_run0 := by decide +kernel

private theorem box21998_0_gram5_run : box21998_0_gram3_right.bind (run row21998Orientation.signs 5 0x9783b753715373827182) = box21998_0_gram5_run0 :=
  box21998_0_gram5_run0_eq

private def box21998_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_0_gram5_run0 0 0 0 8 (168857009045999) false).map Grid.toRows)
private def box21998_0_gram5_left : Option (Grid 12) := box21998_0_gram5_leftRows.map Grid.ofRows
private theorem box21998_0_gram5_left_eq : splitChild? row21998Orientation.signs box21998_0_gram5_run0 0 0 0 8 (168857009045999) false = box21998_0_gram5_left := by decide +kernel

private def box21998_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_0_gram5_run0 0 0 0 8 (168857009045999) true).map Grid.toRows)
private def box21998_0_gram5_right : Option (Grid 12) := box21998_0_gram5_rightRows.map Grid.ofRows
private theorem box21998_0_gram5_right_eq : splitChild? row21998Orientation.signs box21998_0_gram5_run0 0 0 0 8 (168857009045999) true = box21998_0_gram5_right := by decide +kernel

private def box21998_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_gram5_left.bind (run row21998Orientation.signs 20 0x90729781974074ba928371537382b732b4909180946032107385b093908371827082853121808130))).map Grid.toRows)
private def box21998_0_gram6_run0 : Option (Grid 12) := box21998_0_gram6_run0Rows.map Grid.ofRows
private theorem box21998_0_gram6_run0_eq : (box21998_0_gram5_left.bind (run row21998Orientation.signs 20 0x90729781974074ba928371537382b732b4909180946032107385b093908371827082853121808130)) = box21998_0_gram6_run0 := by decide +kernel

private theorem box21998_0_gram6_run : box21998_0_gram5_left.bind (run row21998Orientation.signs 20 0x90729781974074ba928371537382b732b4909180946032107385b093908371827082853121808130) = box21998_0_gram6_run0 :=
  box21998_0_gram6_run0_eq

def box21998_0_gram6 : Tree 12 := .close 20 0x90729781974074ba928371537382b732b4909180946032107385b093908371827082853121808130
private theorem box21998_0_gram6_checked : box21998_0_gram6.checkToFrom row21998Orientation.signs (fun _ => false) box21998_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box21998_0_gram6_run (by decide +kernel)

private def box21998_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_gram5_right.bind (run row21998Orientation.signs 15 0x90744091978174ba7194b4907490946074ba40919781b490913090839180))).map Grid.toRows)
private def box21998_0_gram7_run0 : Option (Grid 12) := box21998_0_gram7_run0Rows.map Grid.ofRows
private theorem box21998_0_gram7_run0_eq : (box21998_0_gram5_right.bind (run row21998Orientation.signs 15 0x90744091978174ba7194b4907490946074ba40919781b490913090839180)) = box21998_0_gram7_run0 := by decide +kernel

private theorem box21998_0_gram7_run : box21998_0_gram5_right.bind (run row21998Orientation.signs 15 0x90744091978174ba7194b4907490946074ba40919781b490913090839180) = box21998_0_gram7_run0 :=
  box21998_0_gram7_run0_eq

def box21998_0_gram7 : Tree 12 := .close 15 0x90744091978174ba7194b4907490946074ba40919781b490913090839180
private theorem box21998_0_gram7_checked : box21998_0_gram7.checkToFrom row21998Orientation.signs (fun _ => false) box21998_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box21998_0_gram7_run (by decide +kernel)

def box21998_0_gram5 : Tree 12 := .split 5 0x9783b753715373827182 0 8 (168857009045999) box21998_0_gram6 box21998_0_gram7
private theorem box21998_0_gram5_checked : box21998_0_gram5.checkToFrom row21998Orientation.signs (fun _ => false) box21998_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_0_gram5_run box21998_0_gram5_left_eq box21998_0_gram5_right_eq box21998_0_gram6_checked box21998_0_gram7_checked

def box21998_0_gram3 : Tree 12 := .split 2 0x71207082 2 8 (58912847711406) box21998_0_gram4 box21998_0_gram5
private theorem box21998_0_gram3_checked : box21998_0_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box21998_0_gram3_run box21998_0_gram3_left_eq box21998_0_gram3_right_eq box21998_0_gram4_checked box21998_0_gram5_checked

def box21998_0_gram1 : Tree 12 := .split 16 0xb69080b97398b051321097b8b832b132502121303210b753b253215321303210 0 8 (133556699046553) box21998_0_gram2 box21998_0_gram3
private theorem box21998_0_gram1_checked : box21998_0_gram1.checkToFrom row21998Orientation.signs (fun _ => false) box21998_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box21998_0_gram1_run box21998_0_gram1_left_eq box21998_0_gram1_right_eq box21998_0_gram2_checked box21998_0_gram3_checked

private def box21998_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_gram0_right.bind (run row21998Orientation.signs 27 0xb75371537032b051321091b5738595838532b13221303210b25382532153502121303210215321307120321021538032703221303210))).map Grid.toRows)
private def box21998_0_gram8_run0 : Option (Grid 12) := box21998_0_gram8_run0Rows.map Grid.ofRows
private theorem box21998_0_gram8_run0_eq : (box21998_0_gram0_right.bind (run row21998Orientation.signs 27 0xb75371537032b051321091b5738595838532b13221303210b25382532153502121303210215321307120321021538032703221303210)) = box21998_0_gram8_run0 := by decide +kernel

private theorem box21998_0_gram8_run : box21998_0_gram0_right.bind (run row21998Orientation.signs 27 0xb75371537032b051321091b5738595838532b13221303210b25382532153502121303210215321307120321021538032703221303210) = box21998_0_gram8_run0 :=
  box21998_0_gram8_run0_eq

private def box21998_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_0_gram8_run0 0 0 0 8 (148628457406300) false).map Grid.toRows)
private def box21998_0_gram8_left : Option (Grid 12) := box21998_0_gram8_leftRows.map Grid.ofRows
private theorem box21998_0_gram8_left_eq : splitChild? row21998Orientation.signs box21998_0_gram8_run0 0 0 0 8 (148628457406300) false = box21998_0_gram8_left := by decide +kernel

private def box21998_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_0_gram8_run0 0 0 0 8 (148628457406300) true).map Grid.toRows)
private def box21998_0_gram8_right : Option (Grid 12) := box21998_0_gram8_rightRows.map Grid.ofRows
private theorem box21998_0_gram8_right_eq : splitChild? row21998Orientation.signs box21998_0_gram8_run0 0 0 0 8 (148628457406300) true = box21998_0_gram8_right := by decide +kernel

private def box21998_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_gram8_left.bind (run row21998Orientation.signs 5 0x80212180823081208210))).map Grid.toRows)
private def box21998_0_gram9_run0 : Option (Grid 12) := box21998_0_gram9_run0Rows.map Grid.ofRows
private theorem box21998_0_gram9_run0_eq : (box21998_0_gram8_left.bind (run row21998Orientation.signs 5 0x80212180823081208210)) = box21998_0_gram9_run0 := by decide +kernel

private theorem box21998_0_gram9_run : box21998_0_gram8_left.bind (run row21998Orientation.signs 5 0x80212180823081208210) = box21998_0_gram9_run0 :=
  box21998_0_gram9_run0_eq

def box21998_0_gram9 : Tree 12 := .close 5 0x80212180823081208210
private theorem box21998_0_gram9_checked : box21998_0_gram9.checkToFrom row21998Orientation.signs (fun _ => false) box21998_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box21998_0_gram9_run (by decide +kernel)

private def box21998_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_gram8_right.bind (run row21998Orientation.signs 4 0x74bab49094609083))).map Grid.toRows)
private def box21998_0_gram10_run0 : Option (Grid 12) := box21998_0_gram10_run0Rows.map Grid.ofRows
private theorem box21998_0_gram10_run0_eq : (box21998_0_gram8_right.bind (run row21998Orientation.signs 4 0x74bab49094609083)) = box21998_0_gram10_run0 := by decide +kernel

private theorem box21998_0_gram10_run : box21998_0_gram8_right.bind (run row21998Orientation.signs 4 0x74bab49094609083) = box21998_0_gram10_run0 :=
  box21998_0_gram10_run0_eq

private def box21998_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_0_gram10_run0 0 0 2 8 (149518602128983) false).map Grid.toRows)
private def box21998_0_gram10_left : Option (Grid 12) := box21998_0_gram10_leftRows.map Grid.ofRows
private theorem box21998_0_gram10_left_eq : splitChild? row21998Orientation.signs box21998_0_gram10_run0 0 0 2 8 (149518602128983) false = box21998_0_gram10_left := by decide +kernel

private def box21998_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_0_gram10_run0 0 0 2 8 (149518602128983) true).map Grid.toRows)
private def box21998_0_gram10_right : Option (Grid 12) := box21998_0_gram10_rightRows.map Grid.ofRows
private theorem box21998_0_gram10_right_eq : splitChild? row21998Orientation.signs box21998_0_gram10_run0 0 0 2 8 (149518602128983) true = box21998_0_gram10_right := by decide +kernel

private def box21998_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_gram10_left.bind (run row21998Orientation.signs 32 0x41737153714343717341743174ba7398719843974375917597839573b753715375327490974074ba739870949783b7327490974074ba739870949783b732974074ba7398b732974074ba9783b753738271827082))).map Grid.toRows)
private def box21998_0_gram11_run0 : Option (Grid 12) := box21998_0_gram11_run0Rows.map Grid.ofRows
private theorem box21998_0_gram11_run0_eq : (box21998_0_gram10_left.bind (run row21998Orientation.signs 32 0x41737153714343717341743174ba7398719843974375917597839573b753715375327490974074ba739870949783b7327490974074ba739870949783b732974074ba7398b732974074ba9783b753738271827082)) = box21998_0_gram11_run0 := by decide +kernel

private def box21998_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_gram11_run0.bind (run row21998Orientation.signs 10 0x41737153714343717341743174ba739871984397))).map Grid.toRows)
private def box21998_0_gram11_run32 : Option (Grid 12) := box21998_0_gram11_run32Rows.map Grid.ofRows
private theorem box21998_0_gram11_run32_eq : (box21998_0_gram11_run0.bind (run row21998Orientation.signs 10 0x41737153714343717341743174ba739871984397)) = box21998_0_gram11_run32 := by decide +kernel

private theorem box21998_0_gram11_run : box21998_0_gram10_left.bind (run row21998Orientation.signs 42 0x41737153714343717341743174ba7398719843974375917597839573b753715375327490974074ba739870949783b7327490974074ba739870949783b732974074ba7398b732974074ba9783b753738271827082) = box21998_0_gram11_run32 :=
  run_from_eq row21998Orientation.signs 32 10 0x41737153714343717341743174ba7398719843974375917597839573b753715375327490974074ba739870949783b7327490974074ba739870949783b732974074ba7398b732974074ba9783b753738271827082 box21998_0_gram11_run0_eq (box21998_0_gram11_run32_eq)

def box21998_0_gram11 : Tree 12 := .close 42 0x41737153714343717341743174ba7398719843974375917597839573b753715375327490974074ba739870949783b7327490974074ba739870949783b732974074ba7398b732974074ba9783b753738271827082
private theorem box21998_0_gram11_checked : box21998_0_gram11.checkToFrom row21998Orientation.signs (fun _ => false) box21998_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box21998_0_gram11_run (by decide +kernel)

private def box21998_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_0_gram10_right.bind (run row21998Orientation.signs 15 0x907470828291409197819720912092107185218521837082853291329281))).map Grid.toRows)
private def box21998_0_gram12_run0 : Option (Grid 12) := box21998_0_gram12_run0Rows.map Grid.ofRows
private theorem box21998_0_gram12_run0_eq : (box21998_0_gram10_right.bind (run row21998Orientation.signs 15 0x907470828291409197819720912092107185218521837082853291329281)) = box21998_0_gram12_run0 := by decide +kernel

private theorem box21998_0_gram12_run : box21998_0_gram10_right.bind (run row21998Orientation.signs 15 0x907470828291409197819720912092107185218521837082853291329281) = box21998_0_gram12_run0 :=
  box21998_0_gram12_run0_eq

def box21998_0_gram12 : Tree 12 := .close 15 0x907470828291409197819720912092107185218521837082853291329281
private theorem box21998_0_gram12_checked : box21998_0_gram12.checkToFrom row21998Orientation.signs (fun _ => false) box21998_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box21998_0_gram12_run (by decide +kernel)

def box21998_0_gram10 : Tree 12 := .split 4 0x74bab49094609083 2 8 (149518602128983) box21998_0_gram11 box21998_0_gram12
private theorem box21998_0_gram10_checked : box21998_0_gram10.checkToFrom row21998Orientation.signs (fun _ => false) box21998_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box21998_0_gram10_run box21998_0_gram10_left_eq box21998_0_gram10_right_eq box21998_0_gram11_checked box21998_0_gram12_checked

def box21998_0_gram8 : Tree 12 := .split 27 0xb75371537032b051321091b5738595838532b13221303210b25382532153502121303210215321307120321021538032703221303210 0 8 (148628457406300) box21998_0_gram9 box21998_0_gram10
private theorem box21998_0_gram8_checked : box21998_0_gram8.checkToFrom row21998Orientation.signs (fun _ => false) box21998_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_0_gram8_run box21998_0_gram8_left_eq box21998_0_gram8_right_eq box21998_0_gram9_checked box21998_0_gram10_checked

def box21998_0_gram0 : Tree 12 := .split 18 0x215321303210215321303210215332102153213032108496b09321538531946021303210 2 8 (104215817348903) box21998_0_gram1 box21998_0_gram8
private theorem box21998_0_gram0_checked : box21998_0_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_0_start = true :=
  Tree.checkToFrom_split_eq box21998_0_gram0_run box21998_0_gram0_left_eq box21998_0_gram0_right_eq box21998_0_gram1_checked box21998_0_gram8_checked

def box21998_0 : CoherenceTree 12 := .box box21998_0_gram0

theorem box21998_0_checked : box21998_0.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box21998_0_gram0)
    box21998_0_start_eq box21998_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
