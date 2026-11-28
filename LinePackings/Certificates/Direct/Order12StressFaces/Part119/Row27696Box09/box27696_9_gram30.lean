module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box09.Bounds

/-! # Gram checks for row 27696 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram2_right.bind (run row27696Orientation.signs 1 0x7186))).map Grid.toRows)
private def box27696_9_gram30_run0 : Option (Grid 12) := box27696_9_gram30_run0Rows.map Grid.ofRows
private theorem box27696_9_gram30_run0_eq : (box27696_9_gram2_right.bind (run row27696Orientation.signs 1 0x7186)) = box27696_9_gram30_run0 := by decide +kernel

private theorem box27696_9_gram30_run : box27696_9_gram2_right.bind (run row27696Orientation.signs 1 0x7186) = box27696_9_gram30_run0 :=
  box27696_9_gram30_run0_eq

private def box27696_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram30_run0 0 0 7 11 (-67976630207033) false).map Grid.toRows)
private def box27696_9_gram30_left : Option (Grid 12) := box27696_9_gram30_leftRows.map Grid.ofRows
private theorem box27696_9_gram30_left_eq : splitChild? row27696Orientation.signs box27696_9_gram30_run0 0 0 7 11 (-67976630207033) false = box27696_9_gram30_left := by decide +kernel

private def box27696_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram30_run0 0 0 7 11 (-67976630207033) true).map Grid.toRows)
private def box27696_9_gram30_right : Option (Grid 12) := box27696_9_gram30_rightRows.map Grid.ofRows
private theorem box27696_9_gram30_right_eq : splitChild? row27696Orientation.signs box27696_9_gram30_run0 0 0 7 11 (-67976630207033) true = box27696_9_gram30_right := by decide +kernel

private def box27696_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram30_left.bind (run row27696Orientation.signs 4 0xb36585baa8b7b576))).map Grid.toRows)
private def box27696_9_gram31_run0 : Option (Grid 12) := box27696_9_gram31_run0Rows.map Grid.ofRows
private theorem box27696_9_gram31_run0_eq : (box27696_9_gram30_left.bind (run row27696Orientation.signs 4 0xb36585baa8b7b576)) = box27696_9_gram31_run0 := by decide +kernel

private theorem box27696_9_gram31_run : box27696_9_gram30_left.bind (run row27696Orientation.signs 4 0xb36585baa8b7b576) = box27696_9_gram31_run0 :=
  box27696_9_gram31_run0_eq

private def box27696_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram31_run0 0 0 6 7 (130842627626140) false).map Grid.toRows)
private def box27696_9_gram31_left : Option (Grid 12) := box27696_9_gram31_leftRows.map Grid.ofRows
private theorem box27696_9_gram31_left_eq : splitChild? row27696Orientation.signs box27696_9_gram31_run0 0 0 6 7 (130842627626140) false = box27696_9_gram31_left := by decide +kernel

private def box27696_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram31_run0 0 0 6 7 (130842627626140) true).map Grid.toRows)
private def box27696_9_gram31_right : Option (Grid 12) := box27696_9_gram31_rightRows.map Grid.ofRows
private theorem box27696_9_gram31_right_eq : splitChild? row27696Orientation.signs box27696_9_gram31_run0 0 0 6 7 (130842627626140) true = box27696_9_gram31_right := by decide +kernel

private def box27696_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram31_left.bind (run row27696Orientation.signs 9 0x32102130321021303276738575bab5768576))).map Grid.toRows)
private def box27696_9_gram32_run0 : Option (Grid 12) := box27696_9_gram32_run0Rows.map Grid.ofRows
private theorem box27696_9_gram32_run0_eq : (box27696_9_gram31_left.bind (run row27696Orientation.signs 9 0x32102130321021303276738575bab5768576)) = box27696_9_gram32_run0 := by decide +kernel

private theorem box27696_9_gram32_run : box27696_9_gram31_left.bind (run row27696Orientation.signs 9 0x32102130321021303276738575bab5768576) = box27696_9_gram32_run0 :=
  box27696_9_gram32_run0_eq

private def box27696_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram32_run0 0 0 7 11 (-89762085878425) false).map Grid.toRows)
private def box27696_9_gram32_left : Option (Grid 12) := box27696_9_gram32_leftRows.map Grid.ofRows
private theorem box27696_9_gram32_left_eq : splitChild? row27696Orientation.signs box27696_9_gram32_run0 0 0 7 11 (-89762085878425) false = box27696_9_gram32_left := by decide +kernel

private def box27696_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram32_run0 0 0 7 11 (-89762085878425) true).map Grid.toRows)
private def box27696_9_gram32_right : Option (Grid 12) := box27696_9_gram32_rightRows.map Grid.ofRows
private theorem box27696_9_gram32_right_eq : splitChild? row27696Orientation.signs box27696_9_gram32_run0 0 0 7 11 (-89762085878425) true = box27696_9_gram32_right := by decide +kernel

private def box27696_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram32_left.bind (run row27696Orientation.signs 32 0x61722130321032b9b3a7a3867186927692a39753867153717351b3212130321032a9a287b176b18471628261213032a9a3869276a695a395618585ba75baa3b8a8b7a6b782b797b695b6b576))).map Grid.toRows)
private def box27696_9_gram33_run0 : Option (Grid 12) := box27696_9_gram33_run0Rows.map Grid.ofRows
private theorem box27696_9_gram33_run0_eq : (box27696_9_gram32_left.bind (run row27696Orientation.signs 32 0x61722130321032b9b3a7a3867186927692a39753867153717351b3212130321032a9a287b176b18471628261213032a9a3869276a695a395618585ba75baa3b8a8b7a6b782b797b695b6b576)) = box27696_9_gram33_run0 := by decide +kernel

private def box27696_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram33_run0.bind (run row27696Orientation.signs 6 0x61722130321032b9b3a7a386))).map Grid.toRows)
private def box27696_9_gram33_run32 : Option (Grid 12) := box27696_9_gram33_run32Rows.map Grid.ofRows
private theorem box27696_9_gram33_run32_eq : (box27696_9_gram33_run0.bind (run row27696Orientation.signs 6 0x61722130321032b9b3a7a386)) = box27696_9_gram33_run32 := by decide +kernel

private theorem box27696_9_gram33_run : box27696_9_gram32_left.bind (run row27696Orientation.signs 38 0x61722130321032b9b3a7a3867186927692a39753867153717351b3212130321032a9a287b176b18471628261213032a9a3869276a695a395618585ba75baa3b8a8b7a6b782b797b695b6b576) = box27696_9_gram33_run32 :=
  run_from_eq row27696Orientation.signs 32 6 0x61722130321032b9b3a7a3867186927692a39753867153717351b3212130321032a9a287b176b18471628261213032a9a3869276a695a395618585ba75baa3b8a8b7a6b782b797b695b6b576 box27696_9_gram33_run0_eq (box27696_9_gram33_run32_eq)

def box27696_9_gram33 : Tree 12 := .close 38 0x61722130321032b9b3a7a3867186927692a39753867153717351b3212130321032a9a287b176b18471628261213032a9a3869276a695a395618585ba75baa3b8a8b7a6b782b797b695b6b576
private theorem box27696_9_gram33_checked : box27696_9_gram33.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box27696_9_gram33_run (by decide +kernel)

private def box27696_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram32_right.bind (run row27696Orientation.signs 8 0x3210213032767385618585baa3b8a8b7))).map Grid.toRows)
private def box27696_9_gram34_run0 : Option (Grid 12) := box27696_9_gram34_run0Rows.map Grid.ofRows
private theorem box27696_9_gram34_run0_eq : (box27696_9_gram32_right.bind (run row27696Orientation.signs 8 0x3210213032767385618585baa3b8a8b7)) = box27696_9_gram34_run0 := by decide +kernel

private theorem box27696_9_gram34_run : box27696_9_gram32_right.bind (run row27696Orientation.signs 8 0x3210213032767385618585baa3b8a8b7) = box27696_9_gram34_run0 :=
  box27696_9_gram34_run0_eq

private def box27696_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram34_run0 0 0 6 7 (114495758565815) false).map Grid.toRows)
private def box27696_9_gram34_left : Option (Grid 12) := box27696_9_gram34_leftRows.map Grid.ofRows
private theorem box27696_9_gram34_left_eq : splitChild? row27696Orientation.signs box27696_9_gram34_run0 0 0 6 7 (114495758565815) false = box27696_9_gram34_left := by decide +kernel

private def box27696_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram34_run0 0 0 6 7 (114495758565815) true).map Grid.toRows)
private def box27696_9_gram34_right : Option (Grid 12) := box27696_9_gram34_rightRows.map Grid.ofRows
private theorem box27696_9_gram34_right_eq : splitChild? row27696Orientation.signs box27696_9_gram34_run0 0 0 6 7 (114495758565815) true = box27696_9_gram34_right := by decide +kernel

private def box27696_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram34_left.bind (run row27696Orientation.signs 32 0x321032b9b39692762176975492a39753b3a26372617254715371b26173515431b32121303210a287b1876187718632764395b174637271628671547173512130321082b761873276a395738571628261213075bab5763276b176))).map Grid.toRows)
private def box27696_9_gram35_run0 : Option (Grid 12) := box27696_9_gram35_run0Rows.map Grid.ofRows
private theorem box27696_9_gram35_run0_eq : (box27696_9_gram34_left.bind (run row27696Orientation.signs 32 0x321032b9b39692762176975492a39753b3a26372617254715371b26173515431b32121303210a287b1876187718632764395b174637271628671547173512130321082b761873276a395738571628261213075bab5763276b176)) = box27696_9_gram35_run0 := by decide +kernel

private def box27696_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram35_run0.bind (run row27696Orientation.signs 13 0x321032b9b39692762176975492a39753b3a26372617254715371))).map Grid.toRows)
private def box27696_9_gram35_run32 : Option (Grid 12) := box27696_9_gram35_run32Rows.map Grid.ofRows
private theorem box27696_9_gram35_run32_eq : (box27696_9_gram35_run0.bind (run row27696Orientation.signs 13 0x321032b9b39692762176975492a39753b3a26372617254715371)) = box27696_9_gram35_run32 := by decide +kernel

private theorem box27696_9_gram35_run : box27696_9_gram34_left.bind (run row27696Orientation.signs 45 0x321032b9b39692762176975492a39753b3a26372617254715371b26173515431b32121303210a287b1876187718632764395b174637271628671547173512130321082b761873276a395738571628261213075bab5763276b176) = box27696_9_gram35_run32 :=
  run_from_eq row27696Orientation.signs 32 13 0x321032b9b39692762176975492a39753b3a26372617254715371b26173515431b32121303210a287b1876187718632764395b174637271628671547173512130321082b761873276a395738571628261213075bab5763276b176 box27696_9_gram35_run0_eq (box27696_9_gram35_run32_eq)

def box27696_9_gram35 : Tree 12 := .close 45 0x321032b9b39692762176975492a39753b3a26372617254715371b26173515431b32121303210a287b1876187718632764395b174637271628671547173512130321082b761873276a395738571628261213075bab5763276b176
private theorem box27696_9_gram35_checked : box27696_9_gram35.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box27696_9_gram35_run (by decide +kernel)

private def box27696_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram34_right.bind (run row27696Orientation.signs 6 0x762121307186327686756372))).map Grid.toRows)
private def box27696_9_gram36_run0 : Option (Grid 12) := box27696_9_gram36_run0Rows.map Grid.ofRows
private theorem box27696_9_gram36_run0_eq : (box27696_9_gram34_right.bind (run row27696Orientation.signs 6 0x762121307186327686756372)) = box27696_9_gram36_run0 := by decide +kernel

private theorem box27696_9_gram36_run : box27696_9_gram34_right.bind (run row27696Orientation.signs 6 0x762121307186327686756372) = box27696_9_gram36_run0 :=
  box27696_9_gram36_run0_eq

def box27696_9_gram36 : Tree 12 := .close 6 0x762121307186327686756372
private theorem box27696_9_gram36_checked : box27696_9_gram36.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box27696_9_gram36_run (by decide +kernel)

def box27696_9_gram34 : Tree 12 := .split 8 0x3210213032767385618585baa3b8a8b7 6 7 (114495758565815) box27696_9_gram35 box27696_9_gram36
private theorem box27696_9_gram34_checked : box27696_9_gram34.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box27696_9_gram34_run box27696_9_gram34_left_eq box27696_9_gram34_right_eq box27696_9_gram35_checked box27696_9_gram36_checked

def box27696_9_gram32 : Tree 12 := .split 9 0x32102130321021303276738575bab5768576 7 11 (-89762085878425) box27696_9_gram33 box27696_9_gram34
private theorem box27696_9_gram32_checked : box27696_9_gram32.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box27696_9_gram32_run box27696_9_gram32_left_eq box27696_9_gram32_right_eq box27696_9_gram33_checked box27696_9_gram34_checked

private def box27696_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram31_right.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_9_gram37_run0 : Option (Grid 12) := box27696_9_gram37_run0Rows.map Grid.ofRows
private theorem box27696_9_gram37_run0_eq : (box27696_9_gram31_right.bind (run row27696Orientation.signs 1 0xb576)) = box27696_9_gram37_run0 := by decide +kernel

private theorem box27696_9_gram37_run : box27696_9_gram31_right.bind (run row27696Orientation.signs 1 0xb576) = box27696_9_gram37_run0 :=
  box27696_9_gram37_run0_eq

def box27696_9_gram37 : Tree 12 := .close 1 0xb576
private theorem box27696_9_gram37_checked : box27696_9_gram37.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box27696_9_gram37_run (by decide +kernel)

def box27696_9_gram31 : Tree 12 := .split 4 0xb36585baa8b7b576 6 7 (130842627626140) box27696_9_gram32 box27696_9_gram37
private theorem box27696_9_gram31_checked : box27696_9_gram31.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box27696_9_gram31_run box27696_9_gram31_left_eq box27696_9_gram31_right_eq box27696_9_gram32_checked box27696_9_gram37_checked

private def box27696_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram30_right.bind (run row27696Orientation.signs 3 0x87baa7b8a8b7))).map Grid.toRows)
private def box27696_9_gram38_run0 : Option (Grid 12) := box27696_9_gram38_run0Rows.map Grid.ofRows
private theorem box27696_9_gram38_run0_eq : (box27696_9_gram30_right.bind (run row27696Orientation.signs 3 0x87baa7b8a8b7)) = box27696_9_gram38_run0 := by decide +kernel

private theorem box27696_9_gram38_run : box27696_9_gram30_right.bind (run row27696Orientation.signs 3 0x87baa7b8a8b7) = box27696_9_gram38_run0 :=
  box27696_9_gram38_run0_eq

def box27696_9_gram38 : Tree 12 := .close 3 0x87baa7b8a8b7
private theorem box27696_9_gram38_checked : box27696_9_gram38.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box27696_9_gram38_run (by decide +kernel)

def box27696_9_gram30 : Tree 12 := .split 1 0x7186 7 11 (-67976630207033) box27696_9_gram31 box27696_9_gram38
theorem box27696_9_gram30_checked : box27696_9_gram30.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27696_9_gram30_run box27696_9_gram30_left_eq box27696_9_gram30_right_eq box27696_9_gram31_checked box27696_9_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
