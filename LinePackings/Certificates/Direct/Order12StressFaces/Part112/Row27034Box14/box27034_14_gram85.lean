module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.Bounds

/-! # Gram checks for row 27034 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_14_gram85_run : box27034_14_gram5_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram5_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram5_right

private def box27034_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram5_right 0 0 0 6 (93784632958212) false).map Grid.toRows)
private def box27034_14_gram85_left : Option (Grid 12) := box27034_14_gram85_leftRows.map Grid.ofRows
private theorem box27034_14_gram85_left_eq : splitChild? row27034Orientation.signs box27034_14_gram5_right 0 0 0 6 (93784632958212) false = box27034_14_gram85_left := by decide +kernel

private def box27034_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram5_right 0 0 0 6 (93784632958212) true).map Grid.toRows)
private def box27034_14_gram85_right : Option (Grid 12) := box27034_14_gram85_rightRows.map Grid.ofRows
private theorem box27034_14_gram85_right_eq : splitChild? row27034Orientation.signs box27034_14_gram5_right 0 0 0 6 (93784632958212) true = box27034_14_gram85_right := by decide +kernel

private def box27034_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram85_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_14_gram86_run0 : Option (Grid 12) := box27034_14_gram86_run0Rows.map Grid.ofRows
private theorem box27034_14_gram86_run0_eq : (box27034_14_gram85_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_14_gram86_run0 := by decide +kernel

private theorem box27034_14_gram86_run : box27034_14_gram85_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_14_gram86_run0 :=
  box27034_14_gram86_run0_eq

private def box27034_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram86_run0 0 0 0 11 (-22973718288040) false).map Grid.toRows)
private def box27034_14_gram86_left : Option (Grid 12) := box27034_14_gram86_leftRows.map Grid.ofRows
private theorem box27034_14_gram86_left_eq : splitChild? row27034Orientation.signs box27034_14_gram86_run0 0 0 0 11 (-22973718288040) false = box27034_14_gram86_left := by decide +kernel

private def box27034_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram86_run0 0 0 0 11 (-22973718288040) true).map Grid.toRows)
private def box27034_14_gram86_right : Option (Grid 12) := box27034_14_gram86_rightRows.map Grid.ofRows
private theorem box27034_14_gram86_right_eq : splitChild? row27034Orientation.signs box27034_14_gram86_run0 0 0 0 11 (-22973718288040) true = box27034_14_gram86_right := by decide +kernel

private def box27034_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram86_left.bind (run row27034Orientation.signs 5 0x21306320321021b0b410))).map Grid.toRows)
private def box27034_14_gram87_run0 : Option (Grid 12) := box27034_14_gram87_run0Rows.map Grid.ofRows
private theorem box27034_14_gram87_run0_eq : (box27034_14_gram86_left.bind (run row27034Orientation.signs 5 0x21306320321021b0b410)) = box27034_14_gram87_run0 := by decide +kernel

private theorem box27034_14_gram87_run : box27034_14_gram86_left.bind (run row27034Orientation.signs 5 0x21306320321021b0b410) = box27034_14_gram87_run0 :=
  box27034_14_gram87_run0_eq

private def box27034_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram87_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27034_14_gram87_left : Option (Grid 12) := box27034_14_gram87_leftRows.map Grid.ofRows
private theorem box27034_14_gram87_left_eq : splitChild? row27034Orientation.signs box27034_14_gram87_run0 0 0 4 6 (-73916127129659) false = box27034_14_gram87_left := by decide +kernel

private def box27034_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram87_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27034_14_gram87_right : Option (Grid 12) := box27034_14_gram87_rightRows.map Grid.ofRows
private theorem box27034_14_gram87_right_eq : splitChild? row27034Orientation.signs box27034_14_gram87_run0 0 0 4 6 (-73916127129659) true = box27034_14_gram87_right := by decide +kernel

private def box27034_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram87_left.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_14_gram88_run0 : Option (Grid 12) := box27034_14_gram88_run0Rows.map Grid.ofRows
private theorem box27034_14_gram88_run0_eq : (box27034_14_gram87_left.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_14_gram88_run0 := by decide +kernel

private theorem box27034_14_gram88_run : box27034_14_gram87_left.bind (run row27034Orientation.signs 2 0x61436340) = box27034_14_gram88_run0 :=
  box27034_14_gram88_run0_eq

private def box27034_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram88_run0 0 0 0 6 (61281497608461) false).map Grid.toRows)
private def box27034_14_gram88_left : Option (Grid 12) := box27034_14_gram88_leftRows.map Grid.ofRows
private theorem box27034_14_gram88_left_eq : splitChild? row27034Orientation.signs box27034_14_gram88_run0 0 0 0 6 (61281497608461) false = box27034_14_gram88_left := by decide +kernel

private def box27034_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram88_run0 0 0 0 6 (61281497608461) true).map Grid.toRows)
private def box27034_14_gram88_right : Option (Grid 12) := box27034_14_gram88_rightRows.map Grid.ofRows
private theorem box27034_14_gram88_right_eq : splitChild? row27034Orientation.signs box27034_14_gram88_run0 0 0 0 6 (61281497608461) true = box27034_14_gram88_right := by decide +kernel

private def box27034_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram88_left.bind (run row27034Orientation.signs 32 0x429693649231214021306320321042969231214021303210429692312140213032104296923121404210429691439231213032109364914363109364612063102130612032102130321021303210213032104231b4604260216063406140))).map Grid.toRows)
private def box27034_14_gram89_run0 : Option (Grid 12) := box27034_14_gram89_run0Rows.map Grid.ofRows
private theorem box27034_14_gram89_run0_eq : (box27034_14_gram88_left.bind (run row27034Orientation.signs 32 0x429693649231214021306320321042969231214021303210429692312140213032104296923121404210429691439231213032109364914363109364612063102130612032102130321021303210213032104231b4604260216063406140)) = box27034_14_gram89_run0 := by decide +kernel

private def box27034_14_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram89_run0.bind (run row27034Orientation.signs 15 0x429693649231214021306320321042969231214021303210429692312140))).map Grid.toRows)
private def box27034_14_gram89_run32 : Option (Grid 12) := box27034_14_gram89_run32Rows.map Grid.ofRows
private theorem box27034_14_gram89_run32_eq : (box27034_14_gram89_run0.bind (run row27034Orientation.signs 15 0x429693649231214021306320321042969231214021303210429692312140)) = box27034_14_gram89_run32 := by decide +kernel

private theorem box27034_14_gram89_run : box27034_14_gram88_left.bind (run row27034Orientation.signs 47 0x429693649231214021306320321042969231214021303210429692312140213032104296923121404210429691439231213032109364914363109364612063102130612032102130321021303210213032104231b4604260216063406140) = box27034_14_gram89_run32 :=
  run_from_eq row27034Orientation.signs 32 15 0x429693649231214021306320321042969231214021303210429692312140213032104296923121404210429691439231213032109364914363109364612063102130612032102130321021303210213032104231b4604260216063406140 box27034_14_gram89_run0_eq (box27034_14_gram89_run32_eq)

private def box27034_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram89_run32 0 0 0 11 (-46204032291095) false).map Grid.toRows)
private def box27034_14_gram89_left : Option (Grid 12) := box27034_14_gram89_leftRows.map Grid.ofRows
private theorem box27034_14_gram89_left_eq : splitChild? row27034Orientation.signs box27034_14_gram89_run32 0 0 0 11 (-46204032291095) false = box27034_14_gram89_left := by decide +kernel

private def box27034_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram89_run32 0 0 0 11 (-46204032291095) true).map Grid.toRows)
private def box27034_14_gram89_right : Option (Grid 12) := box27034_14_gram89_rightRows.map Grid.ofRows
private theorem box27034_14_gram89_right_eq : splitChild? row27034Orientation.signs box27034_14_gram89_run32 0 0 0 11 (-46204032291095) true = box27034_14_gram89_right := by decide +kernel

private def box27034_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram89_left.bind (run row27034Orientation.signs 23 0x429692b4b964b4836420b32042103210429621402130321092b64296b964b4839231b24021402130b32042103210))).map Grid.toRows)
private def box27034_14_gram90_run0 : Option (Grid 12) := box27034_14_gram90_run0Rows.map Grid.ofRows
private theorem box27034_14_gram90_run0_eq : (box27034_14_gram89_left.bind (run row27034Orientation.signs 23 0x429692b4b964b4836420b32042103210429621402130321092b64296b964b4839231b24021402130b32042103210)) = box27034_14_gram90_run0 := by decide +kernel

private theorem box27034_14_gram90_run : box27034_14_gram89_left.bind (run row27034Orientation.signs 23 0x429692b4b964b4836420b32042103210429621402130321092b64296b964b4839231b24021402130b32042103210) = box27034_14_gram90_run0 :=
  box27034_14_gram90_run0_eq

def box27034_14_gram90 : Tree 12 := .close 23 0x429692b4b964b4836420b32042103210429621402130321092b64296b964b4839231b24021402130b32042103210
private theorem box27034_14_gram90_checked : box27034_14_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram90_run (by decide +kernel)

private def box27034_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram89_right.bind (run row27034Orientation.signs 32 0x92649243643292314231214021306320321042969364634292312140213064206320421032104296936491439231214021306320321042969364914392312140213063203210))).map Grid.toRows)
private def box27034_14_gram91_run0 : Option (Grid 12) := box27034_14_gram91_run0Rows.map Grid.ofRows
private theorem box27034_14_gram91_run0_eq : (box27034_14_gram89_right.bind (run row27034Orientation.signs 32 0x92649243643292314231214021306320321042969364634292312140213064206320421032104296936491439231214021306320321042969364914392312140213063203210)) = box27034_14_gram91_run0 := by decide +kernel

private def box27034_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram91_run0.bind (run row27034Orientation.signs 3 0x926492436432))).map Grid.toRows)
private def box27034_14_gram91_run32 : Option (Grid 12) := box27034_14_gram91_run32Rows.map Grid.ofRows
private theorem box27034_14_gram91_run32_eq : (box27034_14_gram91_run0.bind (run row27034Orientation.signs 3 0x926492436432)) = box27034_14_gram91_run32 := by decide +kernel

private theorem box27034_14_gram91_run : box27034_14_gram89_right.bind (run row27034Orientation.signs 35 0x92649243643292314231214021306320321042969364634292312140213064206320421032104296936491439231214021306320321042969364914392312140213063203210) = box27034_14_gram91_run32 :=
  run_from_eq row27034Orientation.signs 32 3 0x92649243643292314231214021306320321042969364634292312140213064206320421032104296936491439231214021306320321042969364914392312140213063203210 box27034_14_gram91_run0_eq (box27034_14_gram91_run32_eq)

def box27034_14_gram91 : Tree 12 := .close 35 0x92649243643292314231214021306320321042969364634292312140213064206320421032104296936491439231214021306320321042969364914392312140213063203210
private theorem box27034_14_gram91_checked : box27034_14_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram91_run (by decide +kernel)

def box27034_14_gram89 : Tree 12 := .split 47 0x429693649231214021306320321042969231214021303210429692312140213032104296923121404210429691439231213032109364914363109364612063102130612032102130321021303210213032104231b4604260216063406140 0 11 (-46204032291095) box27034_14_gram90 box27034_14_gram91
private theorem box27034_14_gram89_checked : box27034_14_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram88_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram89_run box27034_14_gram89_left_eq box27034_14_gram89_right_eq box27034_14_gram90_checked box27034_14_gram91_checked

private def box27034_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram88_right.bind (run row27034Orientation.signs 1 0x4260))).map Grid.toRows)
private def box27034_14_gram92_run0 : Option (Grid 12) := box27034_14_gram92_run0Rows.map Grid.ofRows
private theorem box27034_14_gram92_run0_eq : (box27034_14_gram88_right.bind (run row27034Orientation.signs 1 0x4260)) = box27034_14_gram92_run0 := by decide +kernel

private theorem box27034_14_gram92_run : box27034_14_gram88_right.bind (run row27034Orientation.signs 1 0x4260) = box27034_14_gram92_run0 :=
  box27034_14_gram92_run0_eq

private def box27034_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram92_run0 0 0 0 11 (-46204032291095) false).map Grid.toRows)
private def box27034_14_gram92_left : Option (Grid 12) := box27034_14_gram92_leftRows.map Grid.ofRows
private theorem box27034_14_gram92_left_eq : splitChild? row27034Orientation.signs box27034_14_gram92_run0 0 0 0 11 (-46204032291095) false = box27034_14_gram92_left := by decide +kernel

private def box27034_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram92_run0 0 0 0 11 (-46204032291095) true).map Grid.toRows)
private def box27034_14_gram92_right : Option (Grid 12) := box27034_14_gram92_rightRows.map Grid.ofRows
private theorem box27034_14_gram92_right_eq : splitChild? row27034Orientation.signs box27034_14_gram92_run0 0 0 0 11 (-46204032291095) true = box27034_14_gram92_right := by decide +kernel

private def box27034_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram92_left.bind (run row27034Orientation.signs 3 0x42b0b460b260))).map Grid.toRows)
private def box27034_14_gram93_run0 : Option (Grid 12) := box27034_14_gram93_run0Rows.map Grid.ofRows
private theorem box27034_14_gram93_run0_eq : (box27034_14_gram92_left.bind (run row27034Orientation.signs 3 0x42b0b460b260)) = box27034_14_gram93_run0 := by decide +kernel

private theorem box27034_14_gram93_run : box27034_14_gram92_left.bind (run row27034Orientation.signs 3 0x42b0b460b260) = box27034_14_gram93_run0 :=
  box27034_14_gram93_run0_eq

private def box27034_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram93_run0 0 0 4 6 (-96485009565134) false).map Grid.toRows)
private def box27034_14_gram93_left : Option (Grid 12) := box27034_14_gram93_leftRows.map Grid.ofRows
private theorem box27034_14_gram93_left_eq : splitChild? row27034Orientation.signs box27034_14_gram93_run0 0 0 4 6 (-96485009565134) false = box27034_14_gram93_left := by decide +kernel

private def box27034_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram93_run0 0 0 4 6 (-96485009565134) true).map Grid.toRows)
private def box27034_14_gram93_right : Option (Grid 12) := box27034_14_gram93_rightRows.map Grid.ofRows
private theorem box27034_14_gram93_right_eq : splitChild? row27034Orientation.signs box27034_14_gram93_run0 0 0 4 6 (-96485009565134) true = box27034_14_gram93_right := by decide +kernel

private def box27034_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram93_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460))).map Grid.toRows)
private def box27034_14_gram94_run0 : Option (Grid 12) := box27034_14_gram94_run0Rows.map Grid.ofRows
private theorem box27034_14_gram94_run0_eq : (box27034_14_gram93_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460)) = box27034_14_gram94_run0 := by decide +kernel

private theorem box27034_14_gram94_run : box27034_14_gram93_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460) = box27034_14_gram94_run0 :=
  box27034_14_gram94_run0_eq

def box27034_14_gram94 : Tree 12 := .close 5 0x6420429692b6b964b460
private theorem box27034_14_gram94_checked : box27034_14_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram93_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram94_run (by decide +kernel)

private def box27034_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram93_right.bind (run row27034Orientation.signs 11 0x6094906490b39062b34092b690b6b9649364b4606340))).map Grid.toRows)
private def box27034_14_gram95_run0 : Option (Grid 12) := box27034_14_gram95_run0Rows.map Grid.ofRows
private theorem box27034_14_gram95_run0_eq : (box27034_14_gram93_right.bind (run row27034Orientation.signs 11 0x6094906490b39062b34092b690b6b9649364b4606340)) = box27034_14_gram95_run0 := by decide +kernel

private theorem box27034_14_gram95_run : box27034_14_gram93_right.bind (run row27034Orientation.signs 11 0x6094906490b39062b34092b690b6b9649364b4606340) = box27034_14_gram95_run0 :=
  box27034_14_gram95_run0_eq

def box27034_14_gram95 : Tree 12 := .close 11 0x6094906490b39062b34092b690b6b9649364b4606340
private theorem box27034_14_gram95_checked : box27034_14_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram95_run (by decide +kernel)

def box27034_14_gram93 : Tree 12 := .split 3 0x42b0b460b260 4 6 (-96485009565134) box27034_14_gram94 box27034_14_gram95
private theorem box27034_14_gram93_checked : box27034_14_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram93_run box27034_14_gram93_left_eq box27034_14_gram93_right_eq box27034_14_gram94_checked box27034_14_gram95_checked

private def box27034_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram92_right.bind (run row27034Orientation.signs 3 0x42b0b460b260))).map Grid.toRows)
private def box27034_14_gram96_run0 : Option (Grid 12) := box27034_14_gram96_run0Rows.map Grid.ofRows
private theorem box27034_14_gram96_run0_eq : (box27034_14_gram92_right.bind (run row27034Orientation.signs 3 0x42b0b460b260)) = box27034_14_gram96_run0 := by decide +kernel

private theorem box27034_14_gram96_run : box27034_14_gram92_right.bind (run row27034Orientation.signs 3 0x42b0b460b260) = box27034_14_gram96_run0 :=
  box27034_14_gram96_run0_eq

private def box27034_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram96_run0 0 0 4 6 (-96485009565134) false).map Grid.toRows)
private def box27034_14_gram96_left : Option (Grid 12) := box27034_14_gram96_leftRows.map Grid.ofRows
private theorem box27034_14_gram96_left_eq : splitChild? row27034Orientation.signs box27034_14_gram96_run0 0 0 4 6 (-96485009565134) false = box27034_14_gram96_left := by decide +kernel

private def box27034_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram96_run0 0 0 4 6 (-96485009565134) true).map Grid.toRows)
private def box27034_14_gram96_right : Option (Grid 12) := box27034_14_gram96_rightRows.map Grid.ofRows
private theorem box27034_14_gram96_right_eq : splitChild? row27034Orientation.signs box27034_14_gram96_run0 0 0 4 6 (-96485009565134) true = box27034_14_gram96_right := by decide +kernel

private def box27034_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram96_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460))).map Grid.toRows)
private def box27034_14_gram97_run0 : Option (Grid 12) := box27034_14_gram97_run0Rows.map Grid.ofRows
private theorem box27034_14_gram97_run0_eq : (box27034_14_gram96_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460)) = box27034_14_gram97_run0 := by decide +kernel

private theorem box27034_14_gram97_run : box27034_14_gram96_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460) = box27034_14_gram97_run0 :=
  box27034_14_gram97_run0_eq

def box27034_14_gram97 : Tree 12 := .close 5 0x6420429692b6b964b460
private theorem box27034_14_gram97_checked : box27034_14_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram96_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram97_run (by decide +kernel)

private def box27034_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram96_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340))).map Grid.toRows)
private def box27034_14_gram98_run0 : Option (Grid 12) := box27034_14_gram98_run0Rows.map Grid.ofRows
private theorem box27034_14_gram98_run0_eq : (box27034_14_gram96_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340)) = box27034_14_gram98_run0 := by decide +kernel

private theorem box27034_14_gram98_run : box27034_14_gram96_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340) = box27034_14_gram98_run0 :=
  box27034_14_gram98_run0_eq

def box27034_14_gram98 : Tree 12 := .close 10 0x609490b39062b34092b690b6b9649364b4606340
private theorem box27034_14_gram98_checked : box27034_14_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram96_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram98_run (by decide +kernel)

def box27034_14_gram96 : Tree 12 := .split 3 0x42b0b460b260 4 6 (-96485009565134) box27034_14_gram97 box27034_14_gram98
private theorem box27034_14_gram96_checked : box27034_14_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram92_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram96_run box27034_14_gram96_left_eq box27034_14_gram96_right_eq box27034_14_gram97_checked box27034_14_gram98_checked

def box27034_14_gram92 : Tree 12 := .split 1 0x4260 0 11 (-46204032291095) box27034_14_gram93 box27034_14_gram96
private theorem box27034_14_gram92_checked : box27034_14_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram88_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram92_run box27034_14_gram92_left_eq box27034_14_gram92_right_eq box27034_14_gram93_checked box27034_14_gram96_checked

def box27034_14_gram88 : Tree 12 := .split 2 0x61436340 0 6 (61281497608461) box27034_14_gram89 box27034_14_gram92
private theorem box27034_14_gram88_checked : box27034_14_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram87_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram88_run box27034_14_gram88_left_eq box27034_14_gram88_right_eq box27034_14_gram89_checked box27034_14_gram92_checked

private def box27034_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram87_right.bind (run row27034Orientation.signs 15 0x213091439341904191439341321091439341914321606140936461436340))).map Grid.toRows)
private def box27034_14_gram99_run0 : Option (Grid 12) := box27034_14_gram99_run0Rows.map Grid.ofRows
private theorem box27034_14_gram99_run0_eq : (box27034_14_gram87_right.bind (run row27034Orientation.signs 15 0x213091439341904191439341321091439341914321606140936461436340)) = box27034_14_gram99_run0 := by decide +kernel

private theorem box27034_14_gram99_run : box27034_14_gram87_right.bind (run row27034Orientation.signs 15 0x213091439341904191439341321091439341914321606140936461436340) = box27034_14_gram99_run0 :=
  box27034_14_gram99_run0_eq

private def box27034_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram99_run0 0 0 0 6 (61281497608461) false).map Grid.toRows)
private def box27034_14_gram99_left : Option (Grid 12) := box27034_14_gram99_leftRows.map Grid.ofRows
private theorem box27034_14_gram99_left_eq : splitChild? row27034Orientation.signs box27034_14_gram99_run0 0 0 0 6 (61281497608461) false = box27034_14_gram99_left := by decide +kernel

private def box27034_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram99_run0 0 0 0 6 (61281497608461) true).map Grid.toRows)
private def box27034_14_gram99_right : Option (Grid 12) := box27034_14_gram99_rightRows.map Grid.ofRows
private theorem box27034_14_gram99_right_eq : splitChild? row27034Orientation.signs box27034_14_gram99_run0 0 0 0 6 (61281497608461) true = box27034_14_gram99_right := by decide +kernel

private def box27034_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram99_left.bind (run row27034Orientation.signs 7 0x4062604242312130321021606140))).map Grid.toRows)
private def box27034_14_gram100_run0 : Option (Grid 12) := box27034_14_gram100_run0Rows.map Grid.ofRows
private theorem box27034_14_gram100_run0_eq : (box27034_14_gram99_left.bind (run row27034Orientation.signs 7 0x4062604242312130321021606140)) = box27034_14_gram100_run0 := by decide +kernel

private theorem box27034_14_gram100_run : box27034_14_gram99_left.bind (run row27034Orientation.signs 7 0x4062604242312130321021606140) = box27034_14_gram100_run0 :=
  box27034_14_gram100_run0_eq

def box27034_14_gram100 : Tree 12 := .close 7 0x4062604242312130321021606140
private theorem box27034_14_gram100_checked : box27034_14_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram99_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram100_run (by decide +kernel)

private def box27034_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram99_right.bind (run row27034Orientation.signs 24 0x934193409140904393629341923190319143936290629341923132109143934121303210936491439341216063406140))).map Grid.toRows)
private def box27034_14_gram101_run0 : Option (Grid 12) := box27034_14_gram101_run0Rows.map Grid.ofRows
private theorem box27034_14_gram101_run0_eq : (box27034_14_gram99_right.bind (run row27034Orientation.signs 24 0x934193409140904393629341923190319143936290629341923132109143934121303210936491439341216063406140)) = box27034_14_gram101_run0 := by decide +kernel

private theorem box27034_14_gram101_run : box27034_14_gram99_right.bind (run row27034Orientation.signs 24 0x934193409140904393629341923190319143936290629341923132109143934121303210936491439341216063406140) = box27034_14_gram101_run0 :=
  box27034_14_gram101_run0_eq

def box27034_14_gram101 : Tree 12 := .close 24 0x934193409140904393629341923190319143936290629341923132109143934121303210936491439341216063406140
private theorem box27034_14_gram101_checked : box27034_14_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram99_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram101_run (by decide +kernel)

def box27034_14_gram99 : Tree 12 := .split 15 0x213091439341904191439341321091439341914321606140936461436340 0 6 (61281497608461) box27034_14_gram100 box27034_14_gram101
private theorem box27034_14_gram99_checked : box27034_14_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram87_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram99_run box27034_14_gram99_left_eq box27034_14_gram99_right_eq box27034_14_gram100_checked box27034_14_gram101_checked

def box27034_14_gram87 : Tree 12 := .split 5 0x21306320321021b0b410 4 6 (-73916127129659) box27034_14_gram88 box27034_14_gram99
private theorem box27034_14_gram87_checked : box27034_14_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram86_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram87_run box27034_14_gram87_left_eq box27034_14_gram87_right_eq box27034_14_gram88_checked box27034_14_gram99_checked

private def box27034_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram86_right.bind (run row27034Orientation.signs 8 0x65b0631050b161b0b430b130b410b310))).map Grid.toRows)
private def box27034_14_gram102_run0 : Option (Grid 12) := box27034_14_gram102_run0Rows.map Grid.ofRows
private theorem box27034_14_gram102_run0_eq : (box27034_14_gram86_right.bind (run row27034Orientation.signs 8 0x65b0631050b161b0b430b130b410b310)) = box27034_14_gram102_run0 := by decide +kernel

private theorem box27034_14_gram102_run : box27034_14_gram86_right.bind (run row27034Orientation.signs 8 0x65b0631050b161b0b430b130b410b310) = box27034_14_gram102_run0 :=
  box27034_14_gram102_run0_eq

private def box27034_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram102_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27034_14_gram102_left : Option (Grid 12) := box27034_14_gram102_leftRows.map Grid.ofRows
private theorem box27034_14_gram102_left_eq : splitChild? row27034Orientation.signs box27034_14_gram102_run0 0 0 4 6 (-73916127129659) false = box27034_14_gram102_left := by decide +kernel

private def box27034_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram102_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27034_14_gram102_right : Option (Grid 12) := box27034_14_gram102_rightRows.map Grid.ofRows
private theorem box27034_14_gram102_right_eq : splitChild? row27034Orientation.signs box27034_14_gram102_run0 0 0 4 6 (-73916127129659) true = box27034_14_gram102_right := by decide +kernel

private def box27034_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram102_left.bind (run row27034Orientation.signs 9 0x614365b06340631050b161b0b140b496b460))).map Grid.toRows)
private def box27034_14_gram103_run0 : Option (Grid 12) := box27034_14_gram103_run0Rows.map Grid.ofRows
private theorem box27034_14_gram103_run0_eq : (box27034_14_gram102_left.bind (run row27034Orientation.signs 9 0x614365b06340631050b161b0b140b496b460)) = box27034_14_gram103_run0 := by decide +kernel

private theorem box27034_14_gram103_run : box27034_14_gram102_left.bind (run row27034Orientation.signs 9 0x614365b06340631050b161b0b140b496b460) = box27034_14_gram103_run0 :=
  box27034_14_gram103_run0_eq

private def box27034_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram103_run0 0 0 0 6 (61281497608461) false).map Grid.toRows)
private def box27034_14_gram103_left : Option (Grid 12) := box27034_14_gram103_leftRows.map Grid.ofRows
private theorem box27034_14_gram103_left_eq : splitChild? row27034Orientation.signs box27034_14_gram103_run0 0 0 0 6 (61281497608461) false = box27034_14_gram103_left := by decide +kernel

private def box27034_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram103_run0 0 0 0 6 (61281497608461) true).map Grid.toRows)
private def box27034_14_gram103_right : Option (Grid 12) := box27034_14_gram103_rightRows.map Grid.ofRows
private theorem box27034_14_gram103_right_eq : splitChild? row27034Orientation.signs box27034_14_gram103_run0 0 0 0 6 (61281497608461) true = box27034_14_gram103_right := by decide +kernel

private def box27034_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram103_left.bind (run row27034Orientation.signs 32 0x9264423164b092b0b45021402130321092b64296b06590b4b964b26492b39041504165b064b054b0b450b3506540b240213042103210b96491435041423154b0b450b340213032109364506165b054b0b4605460216063406140))).map Grid.toRows)
private def box27034_14_gram104_run0 : Option (Grid 12) := box27034_14_gram104_run0Rows.map Grid.ofRows
private theorem box27034_14_gram104_run0_eq : (box27034_14_gram103_left.bind (run row27034Orientation.signs 32 0x9264423164b092b0b45021402130321092b64296b06590b4b964b26492b39041504165b064b054b0b450b3506540b240213042103210b96491435041423154b0b450b340213032109364506165b054b0b4605460216063406140)) = box27034_14_gram104_run0 := by decide +kernel

private def box27034_14_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram104_run0.bind (run row27034Orientation.signs 13 0x9264423164b092b0b45021402130321092b64296b06590b4b964))).map Grid.toRows)
private def box27034_14_gram104_run32 : Option (Grid 12) := box27034_14_gram104_run32Rows.map Grid.ofRows
private theorem box27034_14_gram104_run32_eq : (box27034_14_gram104_run0.bind (run row27034Orientation.signs 13 0x9264423164b092b0b45021402130321092b64296b06590b4b964)) = box27034_14_gram104_run32 := by decide +kernel

private theorem box27034_14_gram104_run : box27034_14_gram103_left.bind (run row27034Orientation.signs 45 0x9264423164b092b0b45021402130321092b64296b06590b4b964b26492b39041504165b064b054b0b450b3506540b240213042103210b96491435041423154b0b450b340213032109364506165b054b0b4605460216063406140) = box27034_14_gram104_run32 :=
  run_from_eq row27034Orientation.signs 32 13 0x9264423164b092b0b45021402130321092b64296b06590b4b964b26492b39041504165b064b054b0b450b3506540b240213042103210b96491435041423154b0b450b340213032109364506165b054b0b4605460216063406140 box27034_14_gram104_run0_eq (box27034_14_gram104_run32_eq)

def box27034_14_gram104 : Tree 12 := .close 45 0x9264423164b092b0b45021402130321092b64296b06590b4b964b26492b39041504165b064b054b0b450b3506540b240213042103210b96491435041423154b0b450b340213032109364506165b054b0b4605460216063406140
private theorem box27034_14_gram104_checked : box27034_14_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram103_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram104_run (by decide +kernel)

private def box27034_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram103_right.bind (run row27034Orientation.signs 29 0x90b693b4b964906252b0b45092b6b964504165b054b0b450504154b0504154b0b450b350504154b0504154b0504154b093645061b26063406140))).map Grid.toRows)
private def box27034_14_gram105_run0 : Option (Grid 12) := box27034_14_gram105_run0Rows.map Grid.ofRows
private theorem box27034_14_gram105_run0_eq : (box27034_14_gram103_right.bind (run row27034Orientation.signs 29 0x90b693b4b964906252b0b45092b6b964504165b054b0b450504154b0504154b0b450b350504154b0504154b0504154b093645061b26063406140)) = box27034_14_gram105_run0 := by decide +kernel

private theorem box27034_14_gram105_run : box27034_14_gram103_right.bind (run row27034Orientation.signs 29 0x90b693b4b964906252b0b45092b6b964504165b054b0b450504154b0504154b0b450b350504154b0504154b0504154b093645061b26063406140) = box27034_14_gram105_run0 :=
  box27034_14_gram105_run0_eq

private def box27034_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram105_run0 0 0 0 11 (256595715014) false).map Grid.toRows)
private def box27034_14_gram105_left : Option (Grid 12) := box27034_14_gram105_leftRows.map Grid.ofRows
private theorem box27034_14_gram105_left_eq : splitChild? row27034Orientation.signs box27034_14_gram105_run0 0 0 0 11 (256595715014) false = box27034_14_gram105_left := by decide +kernel

private def box27034_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram105_run0 0 0 0 11 (256595715014) true).map Grid.toRows)
private def box27034_14_gram105_right : Option (Grid 12) := box27034_14_gram105_rightRows.map Grid.ofRows
private theorem box27034_14_gram105_right_eq : splitChild? row27034Orientation.signs box27034_14_gram105_run0 0 0 0 11 (256595715014) true = box27034_14_gram105_right := by decide +kernel

private def box27034_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram105_left.bind (run row27034Orientation.signs 24 0x4210429692b4b96421433250524021306420429692b35341504154b052b042b032b0b2605260b450b350b9406540b340))).map Grid.toRows)
private def box27034_14_gram106_run0 : Option (Grid 12) := box27034_14_gram106_run0Rows.map Grid.ofRows
private theorem box27034_14_gram106_run0_eq : (box27034_14_gram105_left.bind (run row27034Orientation.signs 24 0x4210429692b4b96421433250524021306420429692b35341504154b052b042b032b0b2605260b450b350b9406540b340)) = box27034_14_gram106_run0 := by decide +kernel

private theorem box27034_14_gram106_run : box27034_14_gram105_left.bind (run row27034Orientation.signs 24 0x4210429692b4b96421433250524021306420429692b35341504154b052b042b032b0b2605260b450b350b9406540b340) = box27034_14_gram106_run0 :=
  box27034_14_gram106_run0_eq

def box27034_14_gram106 : Tree 12 := .close 24 0x4210429692b4b96421433250524021306420429692b35341504154b052b042b032b0b2605260b450b350b9406540b340
private theorem box27034_14_gram106_checked : box27034_14_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram105_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram106_run (by decide +kernel)

private def box27034_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram105_right.bind (run row27034Orientation.signs 11 0x429692b4b96492b364b042b032b0b460b260b450b340))).map Grid.toRows)
private def box27034_14_gram107_run0 : Option (Grid 12) := box27034_14_gram107_run0Rows.map Grid.ofRows
private theorem box27034_14_gram107_run0_eq : (box27034_14_gram105_right.bind (run row27034Orientation.signs 11 0x429692b4b96492b364b042b032b0b460b260b450b340)) = box27034_14_gram107_run0 := by decide +kernel

private theorem box27034_14_gram107_run : box27034_14_gram105_right.bind (run row27034Orientation.signs 11 0x429692b4b96492b364b042b032b0b460b260b450b340) = box27034_14_gram107_run0 :=
  box27034_14_gram107_run0_eq

def box27034_14_gram107 : Tree 12 := .close 11 0x429692b4b96492b364b042b032b0b460b260b450b340
private theorem box27034_14_gram107_checked : box27034_14_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram105_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram107_run (by decide +kernel)

def box27034_14_gram105 : Tree 12 := .split 29 0x90b693b4b964906252b0b45092b6b964504165b054b0b450504154b0504154b0b450b350504154b0504154b0504154b093645061b26063406140 0 11 (256595715014) box27034_14_gram106 box27034_14_gram107
private theorem box27034_14_gram105_checked : box27034_14_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram103_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram105_run box27034_14_gram105_left_eq box27034_14_gram105_right_eq box27034_14_gram106_checked box27034_14_gram107_checked

def box27034_14_gram103 : Tree 12 := .split 9 0x614365b06340631050b161b0b140b496b460 0 6 (61281497608461) box27034_14_gram104 box27034_14_gram105
private theorem box27034_14_gram103_checked : box27034_14_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram102_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram103_run box27034_14_gram103_left_eq box27034_14_gram103_right_eq box27034_14_gram104_checked box27034_14_gram105_checked

private def box27034_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram102_right.bind (run row27034Orientation.signs 16 0x40b5b451504154b05061b45165b0546050b1b1406140618484b36143b4606340))).map Grid.toRows)
private def box27034_14_gram108_run0 : Option (Grid 12) := box27034_14_gram108_run0Rows.map Grid.ofRows
private theorem box27034_14_gram108_run0_eq : (box27034_14_gram102_right.bind (run row27034Orientation.signs 16 0x40b5b451504154b05061b45165b0546050b1b1406140618484b36143b4606340)) = box27034_14_gram108_run0 := by decide +kernel

private theorem box27034_14_gram108_run : box27034_14_gram102_right.bind (run row27034Orientation.signs 16 0x40b5b451504154b05061b45165b0546050b1b1406140618484b36143b4606340) = box27034_14_gram108_run0 :=
  box27034_14_gram108_run0_eq

def box27034_14_gram108 : Tree 12 := .close 16 0x40b5b451504154b05061b45165b0546050b1b1406140618484b36143b4606340
private theorem box27034_14_gram108_checked : box27034_14_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram108_run (by decide +kernel)

def box27034_14_gram102 : Tree 12 := .split 8 0x65b0631050b161b0b430b130b410b310 4 6 (-73916127129659) box27034_14_gram103 box27034_14_gram108
private theorem box27034_14_gram102_checked : box27034_14_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram86_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram102_run box27034_14_gram102_left_eq box27034_14_gram102_right_eq box27034_14_gram103_checked box27034_14_gram108_checked

def box27034_14_gram86 : Tree 12 := .split 1 0x6140 0 11 (-22973718288040) box27034_14_gram87 box27034_14_gram102
private theorem box27034_14_gram86_checked : box27034_14_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram85_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram86_run box27034_14_gram86_left_eq box27034_14_gram86_right_eq box27034_14_gram87_checked box27034_14_gram102_checked

private theorem box27034_14_gram109_run : box27034_14_gram85_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram85_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram85_right

private def box27034_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram85_right 0 0 0 11 (-22973718288040) false).map Grid.toRows)
private def box27034_14_gram109_left : Option (Grid 12) := box27034_14_gram109_leftRows.map Grid.ofRows
private theorem box27034_14_gram109_left_eq : splitChild? row27034Orientation.signs box27034_14_gram85_right 0 0 0 11 (-22973718288040) false = box27034_14_gram109_left := by decide +kernel

private def box27034_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram85_right 0 0 0 11 (-22973718288040) true).map Grid.toRows)
private def box27034_14_gram109_right : Option (Grid 12) := box27034_14_gram109_rightRows.map Grid.ofRows
private theorem box27034_14_gram109_right_eq : splitChild? row27034Orientation.signs box27034_14_gram85_right 0 0 0 11 (-22973718288040) true = box27034_14_gram109_right := by decide +kernel

private def box27034_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram109_left.bind (run row27034Orientation.signs 8 0x4231423021306310321060b261b021b0))).map Grid.toRows)
private def box27034_14_gram110_run0 : Option (Grid 12) := box27034_14_gram110_run0Rows.map Grid.ofRows
private theorem box27034_14_gram110_run0_eq : (box27034_14_gram109_left.bind (run row27034Orientation.signs 8 0x4231423021306310321060b261b021b0)) = box27034_14_gram110_run0 := by decide +kernel

private theorem box27034_14_gram110_run : box27034_14_gram109_left.bind (run row27034Orientation.signs 8 0x4231423021306310321060b261b021b0) = box27034_14_gram110_run0 :=
  box27034_14_gram110_run0_eq

private def box27034_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram110_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27034_14_gram110_left : Option (Grid 12) := box27034_14_gram110_leftRows.map Grid.ofRows
private theorem box27034_14_gram110_left_eq : splitChild? row27034Orientation.signs box27034_14_gram110_run0 0 0 4 6 (-73916127129659) false = box27034_14_gram110_left := by decide +kernel

private def box27034_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram110_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27034_14_gram110_right : Option (Grid 12) := box27034_14_gram110_rightRows.map Grid.ofRows
private theorem box27034_14_gram110_right_eq : splitChild? row27034Orientation.signs box27034_14_gram110_run0 0 0 4 6 (-73916127129659) true = box27034_14_gram110_right := by decide +kernel

private def box27034_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram110_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_14_gram111_run0 : Option (Grid 12) := box27034_14_gram111_run0Rows.map Grid.ofRows
private theorem box27034_14_gram111_run0_eq : (box27034_14_gram110_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_14_gram111_run0 := by decide +kernel

private theorem box27034_14_gram111_run : box27034_14_gram110_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_14_gram111_run0 :=
  box27034_14_gram111_run0_eq

private def box27034_14_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram111_run0 0 0 0 11 (-46204032291095) false).map Grid.toRows)
private def box27034_14_gram111_left : Option (Grid 12) := box27034_14_gram111_leftRows.map Grid.ofRows
private theorem box27034_14_gram111_left_eq : splitChild? row27034Orientation.signs box27034_14_gram111_run0 0 0 0 11 (-46204032291095) false = box27034_14_gram111_left := by decide +kernel

private def box27034_14_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram111_run0 0 0 0 11 (-46204032291095) true).map Grid.toRows)
private def box27034_14_gram111_right : Option (Grid 12) := box27034_14_gram111_rightRows.map Grid.ofRows
private theorem box27034_14_gram111_right_eq : splitChild? row27034Orientation.signs box27034_14_gram111_run0 0 0 0 11 (-46204032291095) true = box27034_14_gram111_right := by decide +kernel

private def box27034_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram111_left.bind (run row27034Orientation.signs 12 0x429692b6b260b96460b2b26060b2b460b26060b2b410b210))).map Grid.toRows)
private def box27034_14_gram112_run0 : Option (Grid 12) := box27034_14_gram112_run0Rows.map Grid.ofRows
private theorem box27034_14_gram112_run0_eq : (box27034_14_gram111_left.bind (run row27034Orientation.signs 12 0x429692b6b260b96460b2b26060b2b460b26060b2b410b210)) = box27034_14_gram112_run0 := by decide +kernel

private theorem box27034_14_gram112_run : box27034_14_gram111_left.bind (run row27034Orientation.signs 12 0x429692b6b260b96460b2b26060b2b460b26060b2b410b210) = box27034_14_gram112_run0 :=
  box27034_14_gram112_run0_eq

private def box27034_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram112_run0 0 0 4 6 (-96485009565134) false).map Grid.toRows)
private def box27034_14_gram112_left : Option (Grid 12) := box27034_14_gram112_leftRows.map Grid.ofRows
private theorem box27034_14_gram112_left_eq : splitChild? row27034Orientation.signs box27034_14_gram112_run0 0 0 4 6 (-96485009565134) false = box27034_14_gram112_left := by decide +kernel

private def box27034_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram112_run0 0 0 4 6 (-96485009565134) true).map Grid.toRows)
private def box27034_14_gram112_right : Option (Grid 12) := box27034_14_gram112_rightRows.map Grid.ofRows
private theorem box27034_14_gram112_right_eq : splitChild? row27034Orientation.signs box27034_14_gram112_run0 0 0 4 6 (-96485009565134) true = box27034_14_gram112_right := by decide +kernel

private def box27034_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram112_left.bind (run row27034Orientation.signs 6 0x429692b4b9649264b4604260))).map Grid.toRows)
private def box27034_14_gram113_run0 : Option (Grid 12) := box27034_14_gram113_run0Rows.map Grid.ofRows
private theorem box27034_14_gram113_run0_eq : (box27034_14_gram112_left.bind (run row27034Orientation.signs 6 0x429692b4b9649264b4604260)) = box27034_14_gram113_run0 := by decide +kernel

private theorem box27034_14_gram113_run : box27034_14_gram112_left.bind (run row27034Orientation.signs 6 0x429692b4b9649264b4604260) = box27034_14_gram113_run0 :=
  box27034_14_gram113_run0_eq

def box27034_14_gram113 : Tree 12 := .close 6 0x429692b4b9649264b4604260
private theorem box27034_14_gram113_checked : box27034_14_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram112_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram113_run (by decide +kernel)

private def box27034_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram112_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_14_gram114_run0 : Option (Grid 12) := box27034_14_gram114_run0Rows.map Grid.ofRows
private theorem box27034_14_gram114_run0_eq : (box27034_14_gram112_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_14_gram114_run0 := by decide +kernel

private theorem box27034_14_gram114_run : box27034_14_gram112_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_14_gram114_run0 :=
  box27034_14_gram114_run0_eq

def box27034_14_gram114 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_14_gram114_checked : box27034_14_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram112_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram114_run (by decide +kernel)

def box27034_14_gram112 : Tree 12 := .split 12 0x429692b6b260b96460b2b26060b2b460b26060b2b410b210 4 6 (-96485009565134) box27034_14_gram113 box27034_14_gram114
private theorem box27034_14_gram112_checked : box27034_14_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram111_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram112_run box27034_14_gram112_left_eq box27034_14_gram112_right_eq box27034_14_gram113_checked box27034_14_gram114_checked

private def box27034_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram111_right.bind (run row27034Orientation.signs 5 0x60b2b26060b2b260b410))).map Grid.toRows)
private def box27034_14_gram115_run0 : Option (Grid 12) := box27034_14_gram115_run0Rows.map Grid.ofRows
private theorem box27034_14_gram115_run0_eq : (box27034_14_gram111_right.bind (run row27034Orientation.signs 5 0x60b2b26060b2b260b410)) = box27034_14_gram115_run0 := by decide +kernel

private theorem box27034_14_gram115_run : box27034_14_gram111_right.bind (run row27034Orientation.signs 5 0x60b2b26060b2b260b410) = box27034_14_gram115_run0 :=
  box27034_14_gram115_run0_eq

private def box27034_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram115_run0 0 0 4 6 (-96485009565134) false).map Grid.toRows)
private def box27034_14_gram115_left : Option (Grid 12) := box27034_14_gram115_leftRows.map Grid.ofRows
private theorem box27034_14_gram115_left_eq : splitChild? row27034Orientation.signs box27034_14_gram115_run0 0 0 4 6 (-96485009565134) false = box27034_14_gram115_left := by decide +kernel

private def box27034_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram115_run0 0 0 4 6 (-96485009565134) true).map Grid.toRows)
private def box27034_14_gram115_right : Option (Grid 12) := box27034_14_gram115_rightRows.map Grid.ofRows
private theorem box27034_14_gram115_right_eq : splitChild? row27034Orientation.signs box27034_14_gram115_run0 0 0 4 6 (-96485009565134) true = box27034_14_gram115_right := by decide +kernel

private def box27034_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram115_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260))).map Grid.toRows)
private def box27034_14_gram116_run0 : Option (Grid 12) := box27034_14_gram116_run0Rows.map Grid.ofRows
private theorem box27034_14_gram116_run0_eq : (box27034_14_gram115_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260)) = box27034_14_gram116_run0 := by decide +kernel

private theorem box27034_14_gram116_run : box27034_14_gram115_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260) = box27034_14_gram116_run0 :=
  box27034_14_gram116_run0_eq

def box27034_14_gram116 : Tree 12 := .close 6 0x6420429692b6b964b4604260
private theorem box27034_14_gram116_checked : box27034_14_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram115_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram116_run (by decide +kernel)

private def box27034_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram115_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_14_gram117_run0 : Option (Grid 12) := box27034_14_gram117_run0Rows.map Grid.ofRows
private theorem box27034_14_gram117_run0_eq : (box27034_14_gram115_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_14_gram117_run0 := by decide +kernel

private theorem box27034_14_gram117_run : box27034_14_gram115_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_14_gram117_run0 :=
  box27034_14_gram117_run0_eq

def box27034_14_gram117 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_14_gram117_checked : box27034_14_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram115_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram117_run (by decide +kernel)

def box27034_14_gram115 : Tree 12 := .split 5 0x60b2b26060b2b260b410 4 6 (-96485009565134) box27034_14_gram116 box27034_14_gram117
private theorem box27034_14_gram115_checked : box27034_14_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram111_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram115_run box27034_14_gram115_left_eq box27034_14_gram115_right_eq box27034_14_gram116_checked box27034_14_gram117_checked

def box27034_14_gram111 : Tree 12 := .split 1 0x4296 0 11 (-46204032291095) box27034_14_gram112 box27034_14_gram115
private theorem box27034_14_gram111_checked : box27034_14_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram110_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram111_run box27034_14_gram111_left_eq box27034_14_gram111_right_eq box27034_14_gram112_checked box27034_14_gram115_checked

private theorem box27034_14_gram118_run : box27034_14_gram110_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram110_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram110_right

private def box27034_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram110_right 0 0 0 11 (-46204032291095) false).map Grid.toRows)
private def box27034_14_gram118_left : Option (Grid 12) := box27034_14_gram118_leftRows.map Grid.ofRows
private theorem box27034_14_gram118_left_eq : splitChild? row27034Orientation.signs box27034_14_gram110_right 0 0 0 11 (-46204032291095) false = box27034_14_gram118_left := by decide +kernel

private def box27034_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram110_right 0 0 0 11 (-46204032291095) true).map Grid.toRows)
private def box27034_14_gram118_right : Option (Grid 12) := box27034_14_gram118_rightRows.map Grid.ofRows
private theorem box27034_14_gram118_right_eq : splitChild? row27034Orientation.signs box27034_14_gram110_right 0 0 0 11 (-46204032291095) true = box27034_14_gram118_right := by decide +kernel

private def box27034_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram118_left.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260))).map Grid.toRows)
private def box27034_14_gram119_run0 : Option (Grid 12) := box27034_14_gram119_run0Rows.map Grid.ofRows
private theorem box27034_14_gram119_run0_eq : (box27034_14_gram118_left.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260)) = box27034_14_gram119_run0 := by decide +kernel

private theorem box27034_14_gram119_run : box27034_14_gram118_left.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260) = box27034_14_gram119_run0 :=
  box27034_14_gram119_run0_eq

private def box27034_14_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram119_run0 0 0 4 6 (-51347244694185) false).map Grid.toRows)
private def box27034_14_gram119_left : Option (Grid 12) := box27034_14_gram119_leftRows.map Grid.ofRows
private theorem box27034_14_gram119_left_eq : splitChild? row27034Orientation.signs box27034_14_gram119_run0 0 0 4 6 (-51347244694185) false = box27034_14_gram119_left := by decide +kernel

private def box27034_14_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram119_run0 0 0 4 6 (-51347244694185) true).map Grid.toRows)
private def box27034_14_gram119_right : Option (Grid 12) := box27034_14_gram119_rightRows.map Grid.ofRows
private theorem box27034_14_gram119_right_eq : splitChild? row27034Orientation.signs box27034_14_gram119_run0 0 0 4 6 (-51347244694185) true = box27034_14_gram119_right := by decide +kernel

private def box27034_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram119_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_14_gram120_run0 : Option (Grid 12) := box27034_14_gram120_run0Rows.map Grid.ofRows
private theorem box27034_14_gram120_run0_eq : (box27034_14_gram119_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_14_gram120_run0 := by decide +kernel

private theorem box27034_14_gram120_run : box27034_14_gram119_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_14_gram120_run0 :=
  box27034_14_gram120_run0_eq

def box27034_14_gram120 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_14_gram120_checked : box27034_14_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram119_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram120_run (by decide +kernel)

private def box27034_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram119_right.bind (run row27034Orientation.signs 20 0x91309310914390439062934190319264914360b290629341b2604296936492649164426063406140))).map Grid.toRows)
private def box27034_14_gram121_run0 : Option (Grid 12) := box27034_14_gram121_run0Rows.map Grid.ofRows
private theorem box27034_14_gram121_run0_eq : (box27034_14_gram119_right.bind (run row27034Orientation.signs 20 0x91309310914390439062934190319264914360b290629341b2604296936492649164426063406140)) = box27034_14_gram121_run0 := by decide +kernel

private theorem box27034_14_gram121_run : box27034_14_gram119_right.bind (run row27034Orientation.signs 20 0x91309310914390439062934190319264914360b290629341b2604296936492649164426063406140) = box27034_14_gram121_run0 :=
  box27034_14_gram121_run0_eq

def box27034_14_gram121 : Tree 12 := .close 20 0x91309310914390439062934190319264914360b290629341b2604296936492649164426063406140
private theorem box27034_14_gram121_checked : box27034_14_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram119_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram121_run (by decide +kernel)

def box27034_14_gram119 : Tree 12 := .split 4 0x60b2b26060b2b260 4 6 (-51347244694185) box27034_14_gram120 box27034_14_gram121
private theorem box27034_14_gram119_checked : box27034_14_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram118_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram119_run box27034_14_gram119_left_eq box27034_14_gram119_right_eq box27034_14_gram120_checked box27034_14_gram121_checked

private def box27034_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram118_right.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260))).map Grid.toRows)
private def box27034_14_gram122_run0 : Option (Grid 12) := box27034_14_gram122_run0Rows.map Grid.ofRows
private theorem box27034_14_gram122_run0_eq : (box27034_14_gram118_right.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260)) = box27034_14_gram122_run0 := by decide +kernel

private theorem box27034_14_gram122_run : box27034_14_gram118_right.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260) = box27034_14_gram122_run0 :=
  box27034_14_gram122_run0_eq

private def box27034_14_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram122_run0 0 0 4 6 (-51347244694185) false).map Grid.toRows)
private def box27034_14_gram122_left : Option (Grid 12) := box27034_14_gram122_leftRows.map Grid.ofRows
private theorem box27034_14_gram122_left_eq : splitChild? row27034Orientation.signs box27034_14_gram122_run0 0 0 4 6 (-51347244694185) false = box27034_14_gram122_left := by decide +kernel

private def box27034_14_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram122_run0 0 0 4 6 (-51347244694185) true).map Grid.toRows)
private def box27034_14_gram122_right : Option (Grid 12) := box27034_14_gram122_rightRows.map Grid.ofRows
private theorem box27034_14_gram122_right_eq : splitChild? row27034Orientation.signs box27034_14_gram122_run0 0 0 4 6 (-51347244694185) true = box27034_14_gram122_right := by decide +kernel

private def box27034_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram122_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_14_gram123_run0 : Option (Grid 12) := box27034_14_gram123_run0Rows.map Grid.ofRows
private theorem box27034_14_gram123_run0_eq : (box27034_14_gram122_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_14_gram123_run0 := by decide +kernel

private theorem box27034_14_gram123_run : box27034_14_gram122_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_14_gram123_run0 :=
  box27034_14_gram123_run0_eq

def box27034_14_gram123 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_14_gram123_checked : box27034_14_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram122_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram123_run (by decide +kernel)

private def box27034_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram122_right.bind (run row27034Orientation.signs 16 0x9341934091409043906293419031926491439341936491649064426063406140))).map Grid.toRows)
private def box27034_14_gram124_run0 : Option (Grid 12) := box27034_14_gram124_run0Rows.map Grid.ofRows
private theorem box27034_14_gram124_run0_eq : (box27034_14_gram122_right.bind (run row27034Orientation.signs 16 0x9341934091409043906293419031926491439341936491649064426063406140)) = box27034_14_gram124_run0 := by decide +kernel

private theorem box27034_14_gram124_run : box27034_14_gram122_right.bind (run row27034Orientation.signs 16 0x9341934091409043906293419031926491439341936491649064426063406140) = box27034_14_gram124_run0 :=
  box27034_14_gram124_run0_eq

def box27034_14_gram124 : Tree 12 := .close 16 0x9341934091409043906293419031926491439341936491649064426063406140
private theorem box27034_14_gram124_checked : box27034_14_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram122_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram124_run (by decide +kernel)

def box27034_14_gram122 : Tree 12 := .split 4 0x60b2b26060b2b260 4 6 (-51347244694185) box27034_14_gram123 box27034_14_gram124
private theorem box27034_14_gram122_checked : box27034_14_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram118_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram122_run box27034_14_gram122_left_eq box27034_14_gram122_right_eq box27034_14_gram123_checked box27034_14_gram124_checked

def box27034_14_gram118 : Tree 12 := .split 0 0x0 0 11 (-46204032291095) box27034_14_gram119 box27034_14_gram122
private theorem box27034_14_gram118_checked : box27034_14_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram110_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram118_run box27034_14_gram118_left_eq box27034_14_gram118_right_eq box27034_14_gram119_checked box27034_14_gram122_checked

def box27034_14_gram110 : Tree 12 := .split 8 0x4231423021306310321060b261b021b0 4 6 (-73916127129659) box27034_14_gram111 box27034_14_gram118
private theorem box27034_14_gram110_checked : box27034_14_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram109_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram110_run box27034_14_gram110_left_eq box27034_14_gram110_right_eq box27034_14_gram111_checked box27034_14_gram118_checked

private def box27034_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram109_right.bind (run row27034Orientation.signs 3 0x60b261b0b410))).map Grid.toRows)
private def box27034_14_gram125_run0 : Option (Grid 12) := box27034_14_gram125_run0Rows.map Grid.ofRows
private theorem box27034_14_gram125_run0_eq : (box27034_14_gram109_right.bind (run row27034Orientation.signs 3 0x60b261b0b410)) = box27034_14_gram125_run0 := by decide +kernel

private theorem box27034_14_gram125_run : box27034_14_gram109_right.bind (run row27034Orientation.signs 3 0x60b261b0b410) = box27034_14_gram125_run0 :=
  box27034_14_gram125_run0_eq

private def box27034_14_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram125_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27034_14_gram125_left : Option (Grid 12) := box27034_14_gram125_leftRows.map Grid.ofRows
private theorem box27034_14_gram125_left_eq : splitChild? row27034Orientation.signs box27034_14_gram125_run0 0 0 4 6 (-73916127129659) false = box27034_14_gram125_left := by decide +kernel

private def box27034_14_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram125_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27034_14_gram125_right : Option (Grid 12) := box27034_14_gram125_rightRows.map Grid.ofRows
private theorem box27034_14_gram125_right_eq : splitChild? row27034Orientation.signs box27034_14_gram125_run0 0 0 4 6 (-73916127129659) true = box27034_14_gram125_right := by decide +kernel

private def box27034_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram125_left.bind (run row27034Orientation.signs 2 0x42966140))).map Grid.toRows)
private def box27034_14_gram126_run0 : Option (Grid 12) := box27034_14_gram126_run0Rows.map Grid.ofRows
private theorem box27034_14_gram126_run0_eq : (box27034_14_gram125_left.bind (run row27034Orientation.signs 2 0x42966140)) = box27034_14_gram126_run0 := by decide +kernel

private theorem box27034_14_gram126_run : box27034_14_gram125_left.bind (run row27034Orientation.signs 2 0x42966140) = box27034_14_gram126_run0 :=
  box27034_14_gram126_run0_eq

private def box27034_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram126_run0 0 0 0 6 (125740906364309) false).map Grid.toRows)
private def box27034_14_gram126_left : Option (Grid 12) := box27034_14_gram126_leftRows.map Grid.ofRows
private theorem box27034_14_gram126_left_eq : splitChild? row27034Orientation.signs box27034_14_gram126_run0 0 0 0 6 (125740906364309) false = box27034_14_gram126_left := by decide +kernel

private def box27034_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram126_run0 0 0 0 6 (125740906364309) true).map Grid.toRows)
private def box27034_14_gram126_right : Option (Grid 12) := box27034_14_gram126_rightRows.map Grid.ofRows
private theorem box27034_14_gram126_right_eq : splitChild? row27034Orientation.signs box27034_14_gram126_run0 0 0 0 6 (125740906364309) true = box27034_14_gram126_right := by decide +kernel

private def box27034_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram126_left.bind (run row27034Orientation.signs 3 0x936463406310))).map Grid.toRows)
private def box27034_14_gram127_run0 : Option (Grid 12) := box27034_14_gram127_run0Rows.map Grid.ofRows
private theorem box27034_14_gram127_run0_eq : (box27034_14_gram126_left.bind (run row27034Orientation.signs 3 0x936463406310)) = box27034_14_gram127_run0 := by decide +kernel

private theorem box27034_14_gram127_run : box27034_14_gram126_left.bind (run row27034Orientation.signs 3 0x936463406310) = box27034_14_gram127_run0 :=
  box27034_14_gram127_run0_eq

private def box27034_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram127_run0 0 0 0 11 (256595715014) false).map Grid.toRows)
private def box27034_14_gram127_left : Option (Grid 12) := box27034_14_gram127_leftRows.map Grid.ofRows
private theorem box27034_14_gram127_left_eq : splitChild? row27034Orientation.signs box27034_14_gram127_run0 0 0 0 11 (256595715014) false = box27034_14_gram127_left := by decide +kernel

private def box27034_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram127_run0 0 0 0 11 (256595715014) true).map Grid.toRows)
private def box27034_14_gram127_right : Option (Grid 12) := box27034_14_gram127_rightRows.map Grid.ofRows
private theorem box27034_14_gram127_right_eq : splitChild? row27034Orientation.signs box27034_14_gram127_run0 0 0 0 11 (256595715014) true = box27034_14_gram127_right := by decide +kernel

private def box27034_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram127_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_14_gram128_run0 : Option (Grid 12) := box27034_14_gram128_run0Rows.map Grid.ofRows
private theorem box27034_14_gram128_run0_eq : (box27034_14_gram127_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_14_gram128_run0 := by decide +kernel

private theorem box27034_14_gram128_run : box27034_14_gram127_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_14_gram128_run0 :=
  box27034_14_gram128_run0_eq

private def box27034_14_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram128_run0 0 0 4 6 (-96485009565134) false).map Grid.toRows)
private def box27034_14_gram128_left : Option (Grid 12) := box27034_14_gram128_leftRows.map Grid.ofRows
private theorem box27034_14_gram128_left_eq : splitChild? row27034Orientation.signs box27034_14_gram128_run0 0 0 4 6 (-96485009565134) false = box27034_14_gram128_left := by decide +kernel

private def box27034_14_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram128_run0 0 0 4 6 (-96485009565134) true).map Grid.toRows)
private def box27034_14_gram128_right : Option (Grid 12) := box27034_14_gram128_rightRows.map Grid.ofRows
private theorem box27034_14_gram128_right_eq : splitChild? row27034Orientation.signs box27034_14_gram128_run0 0 0 4 6 (-96485009565134) true = box27034_14_gram128_right := by decide +kernel

private def box27034_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram128_left.bind (run row27034Orientation.signs 11 0x609490649062903192b690b6b96493649164b4606140))).map Grid.toRows)
private def box27034_14_gram129_run0 : Option (Grid 12) := box27034_14_gram129_run0Rows.map Grid.ofRows
private theorem box27034_14_gram129_run0_eq : (box27034_14_gram128_left.bind (run row27034Orientation.signs 11 0x609490649062903192b690b6b96493649164b4606140)) = box27034_14_gram129_run0 := by decide +kernel

private theorem box27034_14_gram129_run : box27034_14_gram128_left.bind (run row27034Orientation.signs 11 0x609490649062903192b690b6b96493649164b4606140) = box27034_14_gram129_run0 :=
  box27034_14_gram129_run0_eq

def box27034_14_gram129 : Tree 12 := .close 11 0x609490649062903192b690b6b96493649164b4606140
private theorem box27034_14_gram129_checked : box27034_14_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram128_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram129_run (by decide +kernel)

private def box27034_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram128_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_14_gram130_run0 : Option (Grid 12) := box27034_14_gram130_run0Rows.map Grid.ofRows
private theorem box27034_14_gram130_run0_eq : (box27034_14_gram128_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_14_gram130_run0 := by decide +kernel

private theorem box27034_14_gram130_run : box27034_14_gram128_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_14_gram130_run0 :=
  box27034_14_gram130_run0_eq

def box27034_14_gram130 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_14_gram130_checked : box27034_14_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram128_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram130_run (by decide +kernel)

def box27034_14_gram128 : Tree 12 := .split 1 0xb260 4 6 (-96485009565134) box27034_14_gram129 box27034_14_gram130
private theorem box27034_14_gram128_checked : box27034_14_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram127_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram128_run box27034_14_gram128_left_eq box27034_14_gram128_right_eq box27034_14_gram129_checked box27034_14_gram130_checked

private def box27034_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram127_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96342b032b0b340b460b260))).map Grid.toRows)
private def box27034_14_gram131_run0 : Option (Grid 12) := box27034_14_gram131_run0Rows.map Grid.ofRows
private theorem box27034_14_gram131_run0_eq : (box27034_14_gram127_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96342b032b0b340b460b260)) = box27034_14_gram131_run0 := by decide +kernel

private theorem box27034_14_gram131_run : box27034_14_gram127_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96342b032b0b340b460b260) = box27034_14_gram131_run0 :=
  box27034_14_gram131_run0_eq

def box27034_14_gram131 : Tree 12 := .close 9 0x6420429692b3b96342b032b0b340b460b260
private theorem box27034_14_gram131_checked : box27034_14_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram127_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram131_run (by decide +kernel)

def box27034_14_gram127 : Tree 12 := .split 3 0x936463406310 0 11 (256595715014) box27034_14_gram128 box27034_14_gram131
private theorem box27034_14_gram127_checked : box27034_14_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram126_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram127_run box27034_14_gram127_left_eq box27034_14_gram127_right_eq box27034_14_gram128_checked box27034_14_gram131_checked

private def box27034_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram126_right.bind (run row27034Orientation.signs 9 0x42b0b460b26042102160614060b261b0b260))).map Grid.toRows)
private def box27034_14_gram132_run0 : Option (Grid 12) := box27034_14_gram132_run0Rows.map Grid.ofRows
private theorem box27034_14_gram132_run0_eq : (box27034_14_gram126_right.bind (run row27034Orientation.signs 9 0x42b0b460b26042102160614060b261b0b260)) = box27034_14_gram132_run0 := by decide +kernel

private theorem box27034_14_gram132_run : box27034_14_gram126_right.bind (run row27034Orientation.signs 9 0x42b0b460b26042102160614060b261b0b260) = box27034_14_gram132_run0 :=
  box27034_14_gram132_run0_eq

private def box27034_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram132_run0 0 0 0 11 (256595715014) false).map Grid.toRows)
private def box27034_14_gram132_left : Option (Grid 12) := box27034_14_gram132_leftRows.map Grid.ofRows
private theorem box27034_14_gram132_left_eq : splitChild? row27034Orientation.signs box27034_14_gram132_run0 0 0 0 11 (256595715014) false = box27034_14_gram132_left := by decide +kernel

private def box27034_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram132_run0 0 0 0 11 (256595715014) true).map Grid.toRows)
private def box27034_14_gram132_right : Option (Grid 12) := box27034_14_gram132_rightRows.map Grid.ofRows
private theorem box27034_14_gram132_right_eq : splitChild? row27034Orientation.signs box27034_14_gram132_run0 0 0 0 11 (256595715014) true = box27034_14_gram132_right := by decide +kernel

private def box27034_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram132_left.bind (run row27034Orientation.signs 1 0x60b2))).map Grid.toRows)
private def box27034_14_gram133_run0 : Option (Grid 12) := box27034_14_gram133_run0Rows.map Grid.ofRows
private theorem box27034_14_gram133_run0_eq : (box27034_14_gram132_left.bind (run row27034Orientation.signs 1 0x60b2)) = box27034_14_gram133_run0 := by decide +kernel

private theorem box27034_14_gram133_run : box27034_14_gram132_left.bind (run row27034Orientation.signs 1 0x60b2) = box27034_14_gram133_run0 :=
  box27034_14_gram133_run0_eq

private def box27034_14_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram133_run0 0 0 4 6 (-96485009565134) false).map Grid.toRows)
private def box27034_14_gram133_left : Option (Grid 12) := box27034_14_gram133_leftRows.map Grid.ofRows
private theorem box27034_14_gram133_left_eq : splitChild? row27034Orientation.signs box27034_14_gram133_run0 0 0 4 6 (-96485009565134) false = box27034_14_gram133_left := by decide +kernel

private def box27034_14_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram133_run0 0 0 4 6 (-96485009565134) true).map Grid.toRows)
private def box27034_14_gram133_right : Option (Grid 12) := box27034_14_gram133_rightRows.map Grid.ofRows
private theorem box27034_14_gram133_right_eq : splitChild? row27034Orientation.signs box27034_14_gram133_run0 0 0 4 6 (-96485009565134) true = box27034_14_gram133_right := by decide +kernel

private def box27034_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram133_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_14_gram134_run0 : Option (Grid 12) := box27034_14_gram134_run0Rows.map Grid.ofRows
private theorem box27034_14_gram134_run0_eq : (box27034_14_gram133_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_14_gram134_run0 := by decide +kernel

private theorem box27034_14_gram134_run : box27034_14_gram133_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_14_gram134_run0 :=
  box27034_14_gram134_run0_eq

def box27034_14_gram134 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_14_gram134_checked : box27034_14_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram133_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram134_run (by decide +kernel)

private def box27034_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram133_right.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_14_gram135_run0 : Option (Grid 12) := box27034_14_gram135_run0Rows.map Grid.ofRows
private theorem box27034_14_gram135_run0_eq : (box27034_14_gram133_right.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_14_gram135_run0 := by decide +kernel

private theorem box27034_14_gram135_run : box27034_14_gram133_right.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_14_gram135_run0 :=
  box27034_14_gram135_run0_eq

def box27034_14_gram135 : Tree 12 := .close 3 0x429692644260
private theorem box27034_14_gram135_checked : box27034_14_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram133_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram135_run (by decide +kernel)

def box27034_14_gram133 : Tree 12 := .split 1 0x60b2 4 6 (-96485009565134) box27034_14_gram134 box27034_14_gram135
private theorem box27034_14_gram133_checked : box27034_14_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram132_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram133_run box27034_14_gram133_left_eq box27034_14_gram133_right_eq box27034_14_gram134_checked box27034_14_gram135_checked

private def box27034_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram132_right.bind (run row27034Orientation.signs 2 0xb26060b2))).map Grid.toRows)
private def box27034_14_gram136_run0 : Option (Grid 12) := box27034_14_gram136_run0Rows.map Grid.ofRows
private theorem box27034_14_gram136_run0_eq : (box27034_14_gram132_right.bind (run row27034Orientation.signs 2 0xb26060b2)) = box27034_14_gram136_run0 := by decide +kernel

private theorem box27034_14_gram136_run : box27034_14_gram132_right.bind (run row27034Orientation.signs 2 0xb26060b2) = box27034_14_gram136_run0 :=
  box27034_14_gram136_run0_eq

private def box27034_14_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram136_run0 0 0 4 6 (-96485009565134) false).map Grid.toRows)
private def box27034_14_gram136_left : Option (Grid 12) := box27034_14_gram136_leftRows.map Grid.ofRows
private theorem box27034_14_gram136_left_eq : splitChild? row27034Orientation.signs box27034_14_gram136_run0 0 0 4 6 (-96485009565134) false = box27034_14_gram136_left := by decide +kernel

private def box27034_14_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram136_run0 0 0 4 6 (-96485009565134) true).map Grid.toRows)
private def box27034_14_gram136_right : Option (Grid 12) := box27034_14_gram136_rightRows.map Grid.ofRows
private theorem box27034_14_gram136_right_eq : splitChild? row27034Orientation.signs box27034_14_gram136_run0 0 0 4 6 (-96485009565134) true = box27034_14_gram136_right := by decide +kernel

private def box27034_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram136_left.bind (run row27034Orientation.signs 8 0x604242b0b46064204296926442b0b460))).map Grid.toRows)
private def box27034_14_gram137_run0 : Option (Grid 12) := box27034_14_gram137_run0Rows.map Grid.ofRows
private theorem box27034_14_gram137_run0_eq : (box27034_14_gram136_left.bind (run row27034Orientation.signs 8 0x604242b0b46064204296926442b0b460)) = box27034_14_gram137_run0 := by decide +kernel

private theorem box27034_14_gram137_run : box27034_14_gram136_left.bind (run row27034Orientation.signs 8 0x604242b0b46064204296926442b0b460) = box27034_14_gram137_run0 :=
  box27034_14_gram137_run0_eq

def box27034_14_gram137 : Tree 12 := .close 8 0x604242b0b46064204296926442b0b460
private theorem box27034_14_gram137_checked : box27034_14_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram136_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram137_run (by decide +kernel)

private def box27034_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram136_right.bind (run row27034Orientation.signs 4 0x64204296926442b0))).map Grid.toRows)
private def box27034_14_gram138_run0 : Option (Grid 12) := box27034_14_gram138_run0Rows.map Grid.ofRows
private theorem box27034_14_gram138_run0_eq : (box27034_14_gram136_right.bind (run row27034Orientation.signs 4 0x64204296926442b0)) = box27034_14_gram138_run0 := by decide +kernel

private theorem box27034_14_gram138_run : box27034_14_gram136_right.bind (run row27034Orientation.signs 4 0x64204296926442b0) = box27034_14_gram138_run0 :=
  box27034_14_gram138_run0_eq

def box27034_14_gram138 : Tree 12 := .close 4 0x64204296926442b0
private theorem box27034_14_gram138_checked : box27034_14_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram136_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram138_run (by decide +kernel)

def box27034_14_gram136 : Tree 12 := .split 2 0xb26060b2 4 6 (-96485009565134) box27034_14_gram137 box27034_14_gram138
private theorem box27034_14_gram136_checked : box27034_14_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram132_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram136_run box27034_14_gram136_left_eq box27034_14_gram136_right_eq box27034_14_gram137_checked box27034_14_gram138_checked

def box27034_14_gram132 : Tree 12 := .split 9 0x42b0b460b26042102160614060b261b0b260 0 11 (256595715014) box27034_14_gram133 box27034_14_gram136
private theorem box27034_14_gram132_checked : box27034_14_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram126_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram132_run box27034_14_gram132_left_eq box27034_14_gram132_right_eq box27034_14_gram133_checked box27034_14_gram136_checked

def box27034_14_gram126 : Tree 12 := .split 2 0x42966140 0 6 (125740906364309) box27034_14_gram127 box27034_14_gram132
private theorem box27034_14_gram126_checked : box27034_14_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram125_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram126_run box27034_14_gram126_left_eq box27034_14_gram126_right_eq box27034_14_gram127_checked box27034_14_gram132_checked

private def box27034_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram125_right.bind (run row27034Orientation.signs 1 0x9064))).map Grid.toRows)
private def box27034_14_gram139_run0 : Option (Grid 12) := box27034_14_gram139_run0Rows.map Grid.ofRows
private theorem box27034_14_gram139_run0_eq : (box27034_14_gram125_right.bind (run row27034Orientation.signs 1 0x9064)) = box27034_14_gram139_run0 := by decide +kernel

private theorem box27034_14_gram139_run : box27034_14_gram125_right.bind (run row27034Orientation.signs 1 0x9064) = box27034_14_gram139_run0 :=
  box27034_14_gram139_run0_eq

private def box27034_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram139_run0 0 0 0 6 (125740906364309) false).map Grid.toRows)
private def box27034_14_gram139_left : Option (Grid 12) := box27034_14_gram139_leftRows.map Grid.ofRows
private theorem box27034_14_gram139_left_eq : splitChild? row27034Orientation.signs box27034_14_gram139_run0 0 0 0 6 (125740906364309) false = box27034_14_gram139_left := by decide +kernel

private def box27034_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram139_run0 0 0 0 6 (125740906364309) true).map Grid.toRows)
private def box27034_14_gram139_right : Option (Grid 12) := box27034_14_gram139_rightRows.map Grid.ofRows
private theorem box27034_14_gram139_right_eq : splitChild? row27034Orientation.signs box27034_14_gram139_run0 0 0 0 6 (125740906364309) true = box27034_14_gram139_right := by decide +kernel

private def box27034_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram139_left.bind (run row27034Orientation.signs 12 0x916450b14260b14061409364614342b0b460b26063406310))).map Grid.toRows)
private def box27034_14_gram140_run0 : Option (Grid 12) := box27034_14_gram140_run0Rows.map Grid.ofRows
private theorem box27034_14_gram140_run0_eq : (box27034_14_gram139_left.bind (run row27034Orientation.signs 12 0x916450b14260b14061409364614342b0b460b26063406310)) = box27034_14_gram140_run0 := by decide +kernel

private theorem box27034_14_gram140_run : box27034_14_gram139_left.bind (run row27034Orientation.signs 12 0x916450b14260b14061409364614342b0b460b26063406310) = box27034_14_gram140_run0 :=
  box27034_14_gram140_run0_eq

private def box27034_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram140_run0 0 0 0 11 (256595715014) false).map Grid.toRows)
private def box27034_14_gram140_left : Option (Grid 12) := box27034_14_gram140_leftRows.map Grid.ofRows
private theorem box27034_14_gram140_left_eq : splitChild? row27034Orientation.signs box27034_14_gram140_run0 0 0 0 11 (256595715014) false = box27034_14_gram140_left := by decide +kernel

private def box27034_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram140_run0 0 0 0 11 (256595715014) true).map Grid.toRows)
private def box27034_14_gram140_right : Option (Grid 12) := box27034_14_gram140_rightRows.map Grid.ofRows
private theorem box27034_14_gram140_right_eq : splitChild? row27034Orientation.signs box27034_14_gram140_run0 0 0 0 11 (256595715014) true = box27034_14_gram140_right := by decide +kernel

private def box27034_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram140_left.bind (run row27034Orientation.signs 32 0x609490439062934164b0b45093509250954091409054905391439062954193415341504195b054b093b052b0b450b350b94090b6b9649264914390629341504154b093b042b0b450b350b940b964926491439341504154b093b042b0b450b350b964b451504154b054639062506165b0926450b142b0b260b340b140b430b130))).map Grid.toRows)
private def box27034_14_gram141_run0 : Option (Grid 12) := box27034_14_gram141_run0Rows.map Grid.ofRows
private theorem box27034_14_gram141_run0_eq : (box27034_14_gram140_left.bind (run row27034Orientation.signs 32 0x609490439062934164b0b45093509250954091409054905391439062954193415341504195b054b093b052b0b450b350b94090b6b9649264914390629341504154b093b042b0b450b350b940b964926491439341504154b093b042b0b450b350b964b451504154b054639062506165b0926450b142b0b260b340b140b430b130)) = box27034_14_gram141_run0 := by decide +kernel

private def box27034_14_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram141_run0.bind (run row27034Orientation.signs 32 0x609490439062934164b0b45093509250954091409054905391439062954193415341504195b054b093b052b0b450b350b94090b6b96492649143906293415041))).map Grid.toRows)
private def box27034_14_gram141_run32 : Option (Grid 12) := box27034_14_gram141_run32Rows.map Grid.ofRows
private theorem box27034_14_gram141_run32_eq : (box27034_14_gram141_run0.bind (run row27034Orientation.signs 32 0x609490439062934164b0b45093509250954091409054905391439062954193415341504195b054b093b052b0b450b350b94090b6b96492649143906293415041)) = box27034_14_gram141_run32 := by decide +kernel

private theorem box27034_14_gram141_run : box27034_14_gram140_left.bind (run row27034Orientation.signs 64 0x609490439062934164b0b45093509250954091409054905391439062954193415341504195b054b093b052b0b450b350b94090b6b9649264914390629341504154b093b042b0b450b350b940b964926491439341504154b093b042b0b450b350b964b451504154b054639062506165b0926450b142b0b260b340b140b430b130) = box27034_14_gram141_run32 :=
  run_from_eq row27034Orientation.signs 32 32 0x609490439062934164b0b45093509250954091409054905391439062954193415341504195b054b093b052b0b450b350b94090b6b9649264914390629341504154b093b042b0b450b350b940b964926491439341504154b093b042b0b450b350b964b451504154b054639062506165b0926450b142b0b260b340b140b430b130 box27034_14_gram141_run0_eq (box27034_14_gram141_run32_eq)

def box27034_14_gram141 : Tree 12 := .close 64 0x609490439062934164b0b45093509250954091409054905391439062954193415341504195b054b093b052b0b450b350b94090b6b9649264914390629341504154b093b042b0b450b350b940b964926491439341504154b093b042b0b450b350b964b451504154b054639062506165b0926450b142b0b260b340b140b430b130
private theorem box27034_14_gram141_checked : box27034_14_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram140_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram141_run (by decide +kernel)

private def box27034_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram140_right.bind (run row27034Orientation.signs 10 0x4296926464b042b0b450504154b0b460b260b430))).map Grid.toRows)
private def box27034_14_gram142_run0 : Option (Grid 12) := box27034_14_gram142_run0Rows.map Grid.ofRows
private theorem box27034_14_gram142_run0_eq : (box27034_14_gram140_right.bind (run row27034Orientation.signs 10 0x4296926464b042b0b450504154b0b460b260b430)) = box27034_14_gram142_run0 := by decide +kernel

private theorem box27034_14_gram142_run : box27034_14_gram140_right.bind (run row27034Orientation.signs 10 0x4296926464b042b0b450504154b0b460b260b430) = box27034_14_gram142_run0 :=
  box27034_14_gram142_run0_eq

def box27034_14_gram142 : Tree 12 := .close 10 0x4296926464b042b0b450504154b0b460b260b430
private theorem box27034_14_gram142_checked : box27034_14_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram140_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram142_run (by decide +kernel)

def box27034_14_gram140 : Tree 12 := .split 12 0x916450b14260b14061409364614342b0b460b26063406310 0 11 (256595715014) box27034_14_gram141 box27034_14_gram142
private theorem box27034_14_gram140_checked : box27034_14_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram139_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram140_run box27034_14_gram140_left_eq box27034_14_gram140_right_eq box27034_14_gram141_checked box27034_14_gram142_checked

private def box27034_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram139_right.bind (run row27034Orientation.signs 9 0x63406140614360b2631061b0b26063406140))).map Grid.toRows)
private def box27034_14_gram143_run0 : Option (Grid 12) := box27034_14_gram143_run0Rows.map Grid.ofRows
private theorem box27034_14_gram143_run0_eq : (box27034_14_gram139_right.bind (run row27034Orientation.signs 9 0x63406140614360b2631061b0b26063406140)) = box27034_14_gram143_run0 := by decide +kernel

private theorem box27034_14_gram143_run : box27034_14_gram139_right.bind (run row27034Orientation.signs 9 0x63406140614360b2631061b0b26063406140) = box27034_14_gram143_run0 :=
  box27034_14_gram143_run0_eq

private def box27034_14_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram143_run0 0 0 0 11 (256595715014) false).map Grid.toRows)
private def box27034_14_gram143_left : Option (Grid 12) := box27034_14_gram143_leftRows.map Grid.ofRows
private theorem box27034_14_gram143_left_eq : splitChild? row27034Orientation.signs box27034_14_gram143_run0 0 0 0 11 (256595715014) false = box27034_14_gram143_left := by decide +kernel

private def box27034_14_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram143_run0 0 0 0 11 (256595715014) true).map Grid.toRows)
private def box27034_14_gram143_right : Option (Grid 12) := box27034_14_gram143_rightRows.map Grid.ofRows
private theorem box27034_14_gram143_right_eq : splitChild? row27034Orientation.signs box27034_14_gram143_run0 0 0 0 11 (256595715014) true = box27034_14_gram143_right := by decide +kernel

private def box27034_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram143_left.bind (run row27034Orientation.signs 25 0x504154b0b450504154b0504154b09062504154b09264504154b04260504154b042b050b1b460b140546360b2b460b26060b2))).map Grid.toRows)
private def box27034_14_gram144_run0 : Option (Grid 12) := box27034_14_gram144_run0Rows.map Grid.ofRows
private theorem box27034_14_gram144_run0_eq : (box27034_14_gram143_left.bind (run row27034Orientation.signs 25 0x504154b0b450504154b0504154b09062504154b09264504154b04260504154b042b050b1b460b140546360b2b460b26060b2)) = box27034_14_gram144_run0 := by decide +kernel

private theorem box27034_14_gram144_run : box27034_14_gram143_left.bind (run row27034Orientation.signs 25 0x504154b0b450504154b0504154b09062504154b09264504154b04260504154b042b050b1b460b140546360b2b460b26060b2) = box27034_14_gram144_run0 :=
  box27034_14_gram144_run0_eq

private def box27034_14_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram144_run0 0 0 4 6 (-51347244694185) false).map Grid.toRows)
private def box27034_14_gram144_left : Option (Grid 12) := box27034_14_gram144_leftRows.map Grid.ofRows
private theorem box27034_14_gram144_left_eq : splitChild? row27034Orientation.signs box27034_14_gram144_run0 0 0 4 6 (-51347244694185) false = box27034_14_gram144_left := by decide +kernel

private def box27034_14_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram144_run0 0 0 4 6 (-51347244694185) true).map Grid.toRows)
private def box27034_14_gram144_right : Option (Grid 12) := box27034_14_gram144_rightRows.map Grid.ofRows
private theorem box27034_14_gram144_right_eq : splitChild? row27034Orientation.signs box27034_14_gram144_run0 0 0 4 6 (-51347244694185) true = box27034_14_gram144_right := by decide +kernel

private def box27034_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram144_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_14_gram145_run0 : Option (Grid 12) := box27034_14_gram145_run0Rows.map Grid.ofRows
private theorem box27034_14_gram145_run0_eq : (box27034_14_gram144_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_14_gram145_run0 := by decide +kernel

private theorem box27034_14_gram145_run : box27034_14_gram144_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_14_gram145_run0 :=
  box27034_14_gram145_run0_eq

def box27034_14_gram145 : Tree 12 := .close 1 0x4296
private theorem box27034_14_gram145_checked : box27034_14_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram144_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram145_run (by decide +kernel)

private def box27034_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram144_right.bind (run row27034Orientation.signs 12 0x3194935095409564906495415341504165b054b0b460b450))).map Grid.toRows)
private def box27034_14_gram146_run0 : Option (Grid 12) := box27034_14_gram146_run0Rows.map Grid.ofRows
private theorem box27034_14_gram146_run0_eq : (box27034_14_gram144_right.bind (run row27034Orientation.signs 12 0x3194935095409564906495415341504165b054b0b460b450)) = box27034_14_gram146_run0 := by decide +kernel

private theorem box27034_14_gram146_run : box27034_14_gram144_right.bind (run row27034Orientation.signs 12 0x3194935095409564906495415341504165b054b0b460b450) = box27034_14_gram146_run0 :=
  box27034_14_gram146_run0_eq

def box27034_14_gram146 : Tree 12 := .close 12 0x3194935095409564906495415341504165b054b0b460b450
private theorem box27034_14_gram146_checked : box27034_14_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram144_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram146_run (by decide +kernel)

def box27034_14_gram144 : Tree 12 := .split 25 0x504154b0b450504154b0504154b09062504154b09264504154b04260504154b042b050b1b460b140546360b2b460b26060b2 4 6 (-51347244694185) box27034_14_gram145 box27034_14_gram146
private theorem box27034_14_gram144_checked : box27034_14_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram143_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram144_run box27034_14_gram144_left_eq box27034_14_gram144_right_eq box27034_14_gram145_checked box27034_14_gram146_checked

private def box27034_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram143_right.bind (run row27034Orientation.signs 32 0x90439062934192b09340914091439043935095409053906295415341504195b054b0b940926493629062504154b042b032b0b450b34093649264504154b042b0b450504154b0504154b0b460546350b1b260b160b430b130b410))).map Grid.toRows)
private def box27034_14_gram147_run0 : Option (Grid 12) := box27034_14_gram147_run0Rows.map Grid.ofRows
private theorem box27034_14_gram147_run0_eq : (box27034_14_gram143_right.bind (run row27034Orientation.signs 32 0x90439062934192b09340914091439043935095409053906295415341504195b054b0b940926493629062504154b042b032b0b450b34093649264504154b042b0b450504154b0504154b0b460546350b1b260b160b430b130b410)) = box27034_14_gram147_run0 := by decide +kernel

private def box27034_14_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram147_run0.bind (run row27034Orientation.signs 13 0x90439062934192b0934091409143904393509540905390629541))).map Grid.toRows)
private def box27034_14_gram147_run32 : Option (Grid 12) := box27034_14_gram147_run32Rows.map Grid.ofRows
private theorem box27034_14_gram147_run32_eq : (box27034_14_gram147_run0.bind (run row27034Orientation.signs 13 0x90439062934192b0934091409143904393509540905390629541)) = box27034_14_gram147_run32 := by decide +kernel

private theorem box27034_14_gram147_run : box27034_14_gram143_right.bind (run row27034Orientation.signs 45 0x90439062934192b09340914091439043935095409053906295415341504195b054b0b940926493629062504154b042b032b0b450b34093649264504154b042b0b450504154b0504154b0b460546350b1b260b160b430b130b410) = box27034_14_gram147_run32 :=
  run_from_eq row27034Orientation.signs 32 13 0x90439062934192b09340914091439043935095409053906295415341504195b054b0b940926493629062504154b042b032b0b450b34093649264504154b042b0b450504154b0504154b0b460546350b1b260b160b430b130b410 box27034_14_gram147_run0_eq (box27034_14_gram147_run32_eq)

def box27034_14_gram147 : Tree 12 := .close 45 0x90439062934192b09340914091439043935095409053906295415341504195b054b0b940926493629062504154b042b032b0b450b34093649264504154b042b0b450504154b0504154b0b460546350b1b260b160b430b130b410
private theorem box27034_14_gram147_checked : box27034_14_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram143_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram147_run (by decide +kernel)

def box27034_14_gram143 : Tree 12 := .split 9 0x63406140614360b2631061b0b26063406140 0 11 (256595715014) box27034_14_gram144 box27034_14_gram147
private theorem box27034_14_gram143_checked : box27034_14_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram139_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram143_run box27034_14_gram143_left_eq box27034_14_gram143_right_eq box27034_14_gram144_checked box27034_14_gram147_checked

def box27034_14_gram139 : Tree 12 := .split 1 0x9064 0 6 (125740906364309) box27034_14_gram140 box27034_14_gram143
private theorem box27034_14_gram139_checked : box27034_14_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram125_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram139_run box27034_14_gram139_left_eq box27034_14_gram139_right_eq box27034_14_gram140_checked box27034_14_gram143_checked

def box27034_14_gram125 : Tree 12 := .split 3 0x60b261b0b410 4 6 (-73916127129659) box27034_14_gram126 box27034_14_gram139
private theorem box27034_14_gram125_checked : box27034_14_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram109_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram125_run box27034_14_gram125_left_eq box27034_14_gram125_right_eq box27034_14_gram126_checked box27034_14_gram139_checked

def box27034_14_gram109 : Tree 12 := .split 0 0x0 0 11 (-22973718288040) box27034_14_gram110 box27034_14_gram125
private theorem box27034_14_gram109_checked : box27034_14_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram109_run box27034_14_gram109_left_eq box27034_14_gram109_right_eq box27034_14_gram110_checked box27034_14_gram125_checked

def box27034_14_gram85 : Tree 12 := .split 0 0x0 0 6 (93784632958212) box27034_14_gram86 box27034_14_gram109
theorem box27034_14_gram85_checked : box27034_14_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram85_run box27034_14_gram85_left_eq box27034_14_gram85_right_eq box27034_14_gram86_checked box27034_14_gram109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
