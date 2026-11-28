module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box15.Bounds

/-! # Gram checks for row 11395 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11395_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram0_right.bind (run row11395Orientation.signs 5 0x32414031213032412130))).map Grid.toRows)
private def box11395_15_gram32_run0 : Option (Grid 12) := box11395_15_gram32_run0Rows.map Grid.ofRows
private theorem box11395_15_gram32_run0_eq : (box11395_15_gram0_right.bind (run row11395Orientation.signs 5 0x32414031213032412130)) = box11395_15_gram32_run0 := by decide +kernel

private theorem box11395_15_gram32_run : box11395_15_gram0_right.bind (run row11395Orientation.signs 5 0x32414031213032412130) = box11395_15_gram32_run0 :=
  box11395_15_gram32_run0_eq

private def box11395_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram32_run0 0 0 3 6 (142466675048307) false).map Grid.toRows)
private def box11395_15_gram32_left : Option (Grid 12) := box11395_15_gram32_leftRows.map Grid.ofRows
private theorem box11395_15_gram32_left_eq : splitChild? row11395Orientation.signs box11395_15_gram32_run0 0 0 3 6 (142466675048307) false = box11395_15_gram32_left := by decide +kernel

private def box11395_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram32_run0 0 0 3 6 (142466675048307) true).map Grid.toRows)
private def box11395_15_gram32_right : Option (Grid 12) := box11395_15_gram32_rightRows.map Grid.ofRows
private theorem box11395_15_gram32_right_eq : splitChild? row11395Orientation.signs box11395_15_gram32_run0 0 0 3 6 (142466675048307) true = box11395_15_gram32_right := by decide +kernel

private def box11395_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram32_left.bind (run row11395Orientation.signs 16 0x4031432070814031432081434031432040314320403143204031432040314320))).map Grid.toRows)
private def box11395_15_gram33_run0 : Option (Grid 12) := box11395_15_gram33_run0Rows.map Grid.ofRows
private theorem box11395_15_gram33_run0_eq : (box11395_15_gram32_left.bind (run row11395Orientation.signs 16 0x4031432070814031432081434031432040314320403143204031432040314320)) = box11395_15_gram33_run0 := by decide +kernel

private theorem box11395_15_gram33_run : box11395_15_gram32_left.bind (run row11395Orientation.signs 16 0x4031432070814031432081434031432040314320403143204031432040314320) = box11395_15_gram33_run0 :=
  box11395_15_gram33_run0_eq

private def box11395_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram33_run0 0 0 2 3 (80107499390045) false).map Grid.toRows)
private def box11395_15_gram33_left : Option (Grid 12) := box11395_15_gram33_leftRows.map Grid.ofRows
private theorem box11395_15_gram33_left_eq : splitChild? row11395Orientation.signs box11395_15_gram33_run0 0 0 2 3 (80107499390045) false = box11395_15_gram33_left := by decide +kernel

private def box11395_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram33_run0 0 0 2 3 (80107499390045) true).map Grid.toRows)
private def box11395_15_gram33_right : Option (Grid 12) := box11395_15_gram33_rightRows.map Grid.ofRows
private theorem box11395_15_gram33_right_eq : splitChild? row11395Orientation.signs box11395_15_gram33_run0 0 0 2 3 (80107499390045) true = box11395_15_gram33_right := by decide +kernel

private def box11395_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram33_left.bind (run row11395Orientation.signs 5 0x82534210827372532130))).map Grid.toRows)
private def box11395_15_gram34_run0 : Option (Grid 12) := box11395_15_gram34_run0Rows.map Grid.ofRows
private theorem box11395_15_gram34_run0_eq : (box11395_15_gram33_left.bind (run row11395Orientation.signs 5 0x82534210827372532130)) = box11395_15_gram34_run0 := by decide +kernel

private theorem box11395_15_gram34_run : box11395_15_gram33_left.bind (run row11395Orientation.signs 5 0x82534210827372532130) = box11395_15_gram34_run0 :=
  box11395_15_gram34_run0_eq

private def box11395_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram34_run0 0 0 3 6 (108850583747741) false).map Grid.toRows)
private def box11395_15_gram34_left : Option (Grid 12) := box11395_15_gram34_leftRows.map Grid.ofRows
private theorem box11395_15_gram34_left_eq : splitChild? row11395Orientation.signs box11395_15_gram34_run0 0 0 3 6 (108850583747741) false = box11395_15_gram34_left := by decide +kernel

private def box11395_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram34_run0 0 0 3 6 (108850583747741) true).map Grid.toRows)
private def box11395_15_gram34_right : Option (Grid 12) := box11395_15_gram34_rightRows.map Grid.ofRows
private theorem box11395_15_gram34_right_eq : splitChild? row11395Orientation.signs box11395_15_gram34_run0 0 0 3 6 (108850583747741) true = box11395_15_gram34_right := by decide +kernel

private def box11395_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram34_left.bind (run row11395Orientation.signs 2 0xb2767653))).map Grid.toRows)
private def box11395_15_gram35_run0 : Option (Grid 12) := box11395_15_gram35_run0Rows.map Grid.ofRows
private theorem box11395_15_gram35_run0_eq : (box11395_15_gram34_left.bind (run row11395Orientation.signs 2 0xb2767653)) = box11395_15_gram35_run0 := by decide +kernel

private theorem box11395_15_gram35_run : box11395_15_gram34_left.bind (run row11395Orientation.signs 2 0xb2767653) = box11395_15_gram35_run0 :=
  box11395_15_gram35_run0_eq

private def box11395_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram35_run0 0 0 2 3 (54991935671823) false).map Grid.toRows)
private def box11395_15_gram35_left : Option (Grid 12) := box11395_15_gram35_leftRows.map Grid.ofRows
private theorem box11395_15_gram35_left_eq : splitChild? row11395Orientation.signs box11395_15_gram35_run0 0 0 2 3 (54991935671823) false = box11395_15_gram35_left := by decide +kernel

private def box11395_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram35_run0 0 0 2 3 (54991935671823) true).map Grid.toRows)
private def box11395_15_gram35_right : Option (Grid 12) := box11395_15_gram35_rightRows.map Grid.ofRows
private theorem box11395_15_gram35_right_eq : splitChild? row11395Orientation.signs box11395_15_gram35_run0 0 0 2 3 (54991935671823) true = box11395_15_gram35_right := by decide +kernel

private def box11395_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram35_left.bind (run row11395Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b263b372728582532130))).map Grid.toRows)
private def box11395_15_gram36_run0 : Option (Grid 12) := box11395_15_gram36_run0Rows.map Grid.ofRows
private theorem box11395_15_gram36_run0_eq : (box11395_15_gram35_left.bind (run row11395Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b263b372728582532130)) = box11395_15_gram36_run0 := by decide +kernel

private theorem box11395_15_gram36_run : box11395_15_gram35_left.bind (run row11395Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b263b372728582532130) = box11395_15_gram36_run0 :=
  box11395_15_gram36_run0_eq

private def box11395_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram36_run0 0 0 3 6 (92042538097458) false).map Grid.toRows)
private def box11395_15_gram36_left : Option (Grid 12) := box11395_15_gram36_leftRows.map Grid.ofRows
private theorem box11395_15_gram36_left_eq : splitChild? row11395Orientation.signs box11395_15_gram36_run0 0 0 3 6 (92042538097458) false = box11395_15_gram36_left := by decide +kernel

private def box11395_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram36_run0 0 0 3 6 (92042538097458) true).map Grid.toRows)
private def box11395_15_gram36_right : Option (Grid 12) := box11395_15_gram36_rightRows.map Grid.ofRows
private theorem box11395_15_gram36_right_eq : splitChild? row11395Orientation.signs box11395_15_gram36_run0 0 0 3 6 (92042538097458) true = box11395_15_gram36_right := by decide +kernel

private def box11395_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram36_left.bind (run row11395Orientation.signs 19 0xb263b06397b2b37297b692b692a6b26376b2b37296a7a276b084b263765376b2b372b0726532))).map Grid.toRows)
private def box11395_15_gram37_run0 : Option (Grid 12) := box11395_15_gram37_run0Rows.map Grid.ofRows
private theorem box11395_15_gram37_run0_eq : (box11395_15_gram36_left.bind (run row11395Orientation.signs 19 0xb263b06397b2b37297b692b692a6b26376b2b37296a7a276b084b263765376b2b372b0726532)) = box11395_15_gram37_run0 := by decide +kernel

private theorem box11395_15_gram37_run : box11395_15_gram36_left.bind (run row11395Orientation.signs 19 0xb263b06397b2b37297b692b692a6b26376b2b37296a7a276b084b263765376b2b372b0726532) = box11395_15_gram37_run0 :=
  box11395_15_gram37_run0_eq

private def box11395_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram37_run0 0 0 2 3 (42434153812712) false).map Grid.toRows)
private def box11395_15_gram37_left : Option (Grid 12) := box11395_15_gram37_leftRows.map Grid.ofRows
private theorem box11395_15_gram37_left_eq : splitChild? row11395Orientation.signs box11395_15_gram37_run0 0 0 2 3 (42434153812712) false = box11395_15_gram37_left := by decide +kernel

private def box11395_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram37_run0 0 0 2 3 (42434153812712) true).map Grid.toRows)
private def box11395_15_gram37_right : Option (Grid 12) := box11395_15_gram37_rightRows.map Grid.ofRows
private theorem box11395_15_gram37_right_eq : splitChild? row11395Orientation.signs box11395_15_gram37_run0 0 0 2 3 (42434153812712) true = box11395_15_gram37_right := by decide +kernel

private def box11395_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram37_left.bind (run row11395Orientation.signs 32 0xb321213032b6b19421b3b263b453b372431040b832b6b19480b3b873b573b563b26391b2b372b072b362b132703240314321b480421092a6a2867285b875b084b15480b3b573b563b263b06386538253b3729172b3626532713251326032b4802130))).map Grid.toRows)
private def box11395_15_gram38_run0 : Option (Grid 12) := box11395_15_gram38_run0Rows.map Grid.ofRows
private theorem box11395_15_gram38_run0_eq : (box11395_15_gram37_left.bind (run row11395Orientation.signs 32 0xb321213032b6b19421b3b263b453b372431040b832b6b19480b3b873b573b563b26391b2b372b072b362b132703240314321b480421092a6a2867285b875b084b15480b3b573b563b263b06386538253b3729172b3626532713251326032b4802130)) = box11395_15_gram38_run0 := by decide +kernel

private def box11395_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram38_run0.bind (run row11395Orientation.signs 17 0xb321213032b6b19421b3b263b453b372431040b832b6b19480b3b873b573b563b263))).map Grid.toRows)
private def box11395_15_gram38_run32 : Option (Grid 12) := box11395_15_gram38_run32Rows.map Grid.ofRows
private theorem box11395_15_gram38_run32_eq : (box11395_15_gram38_run0.bind (run row11395Orientation.signs 17 0xb321213032b6b19421b3b263b453b372431040b832b6b19480b3b873b573b563b263)) = box11395_15_gram38_run32 := by decide +kernel

private theorem box11395_15_gram38_run : box11395_15_gram37_left.bind (run row11395Orientation.signs 49 0xb321213032b6b19421b3b263b453b372431040b832b6b19480b3b873b573b563b26391b2b372b072b362b132703240314321b480421092a6a2867285b875b084b15480b3b573b563b263b06386538253b3729172b3626532713251326032b4802130) = box11395_15_gram38_run32 :=
  run_from_eq row11395Orientation.signs 32 17 0xb321213032b6b19421b3b263b453b372431040b832b6b19480b3b873b573b563b26391b2b372b072b362b132703240314321b480421092a6a2867285b875b084b15480b3b573b563b263b06386538253b3729172b3626532713251326032b4802130 box11395_15_gram38_run0_eq (box11395_15_gram38_run32_eq)

def box11395_15_gram38 : Tree 12 := .close 49 0xb321213032b6b19421b3b263b453b372431040b832b6b19480b3b873b573b563b26391b2b372b072b362b132703240314321b480421092a6a2867285b875b084b15480b3b573b563b263b06386538253b3729172b3626532713251326032b4802130
private theorem box11395_15_gram38_checked : box11395_15_gram38.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box11395_15_gram38_run (by decide +kernel)

private def box11395_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram37_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_15_gram39_run0 : Option (Grid 12) := box11395_15_gram39_run0Rows.map Grid.ofRows
private theorem box11395_15_gram39_run0_eq : (box11395_15_gram37_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_15_gram39_run0 := by decide +kernel

private theorem box11395_15_gram39_run : box11395_15_gram37_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_15_gram39_run0 :=
  box11395_15_gram39_run0_eq

def box11395_15_gram39 : Tree 12 := .close 3 0x304140212130
private theorem box11395_15_gram39_checked : box11395_15_gram39.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram39_run (by decide +kernel)

def box11395_15_gram37 : Tree 12 := .split 19 0xb263b06397b2b37297b692b692a6b26376b2b37296a7a276b084b263765376b2b372b0726532 2 3 (42434153812712) box11395_15_gram38 box11395_15_gram39
private theorem box11395_15_gram37_checked : box11395_15_gram37.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram37_run box11395_15_gram37_left_eq box11395_15_gram37_right_eq box11395_15_gram38_checked box11395_15_gram39_checked

private def box11395_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram36_right.bind (run row11395Orientation.signs 25 0xb273b2637253b372b362324121304320421040b832b680b3b873b263b063b372b362b480b084b873b263b063b372b072b362))).map Grid.toRows)
private def box11395_15_gram40_run0 : Option (Grid 12) := box11395_15_gram40_run0Rows.map Grid.ofRows
private theorem box11395_15_gram40_run0_eq : (box11395_15_gram36_right.bind (run row11395Orientation.signs 25 0xb273b2637253b372b362324121304320421040b832b680b3b873b263b063b372b362b480b084b873b263b063b372b072b362)) = box11395_15_gram40_run0 := by decide +kernel

private theorem box11395_15_gram40_run : box11395_15_gram36_right.bind (run row11395Orientation.signs 25 0xb273b2637253b372b362324121304320421040b832b680b3b873b263b063b372b362b480b084b873b263b063b372b072b362) = box11395_15_gram40_run0 :=
  box11395_15_gram40_run0_eq

def box11395_15_gram40 : Tree 12 := .close 25 0xb273b2637253b372b362324121304320421040b832b680b3b873b263b063b372b362b480b084b873b263b063b372b072b362
private theorem box11395_15_gram40_checked : box11395_15_gram40.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram40_run (by decide +kernel)

def box11395_15_gram36 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b372b263b372728582532130 3 6 (92042538097458) box11395_15_gram37 box11395_15_gram40
private theorem box11395_15_gram36_checked : box11395_15_gram36.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram36_run box11395_15_gram36_left_eq box11395_15_gram36_right_eq box11395_15_gram37_checked box11395_15_gram40_checked

private def box11395_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram35_right.bind (run row11395Orientation.signs 5 0x20414031432121304320))).map Grid.toRows)
private def box11395_15_gram41_run0 : Option (Grid 12) := box11395_15_gram41_run0Rows.map Grid.ofRows
private theorem box11395_15_gram41_run0_eq : (box11395_15_gram35_right.bind (run row11395Orientation.signs 5 0x20414031432121304320)) = box11395_15_gram41_run0 := by decide +kernel

private theorem box11395_15_gram41_run : box11395_15_gram35_right.bind (run row11395Orientation.signs 5 0x20414031432121304320) = box11395_15_gram41_run0 :=
  box11395_15_gram41_run0_eq

def box11395_15_gram41 : Tree 12 := .close 5 0x20414031432121304320
private theorem box11395_15_gram41_checked : box11395_15_gram41.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram41_run (by decide +kernel)

def box11395_15_gram35 : Tree 12 := .split 2 0xb2767653 2 3 (54991935671823) box11395_15_gram36 box11395_15_gram41
private theorem box11395_15_gram35_checked : box11395_15_gram35.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram35_run box11395_15_gram35_left_eq box11395_15_gram35_right_eq box11395_15_gram36_checked box11395_15_gram41_checked

private def box11395_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram34_right.bind (run row11395Orientation.signs 2 0x65828673))).map Grid.toRows)
private def box11395_15_gram42_run0 : Option (Grid 12) := box11395_15_gram42_run0Rows.map Grid.ofRows
private theorem box11395_15_gram42_run0_eq : (box11395_15_gram34_right.bind (run row11395Orientation.signs 2 0x65828673)) = box11395_15_gram42_run0 := by decide +kernel

private theorem box11395_15_gram42_run : box11395_15_gram34_right.bind (run row11395Orientation.signs 2 0x65828673) = box11395_15_gram42_run0 :=
  box11395_15_gram42_run0_eq

private def box11395_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram42_run0 0 0 2 3 (54991935671823) false).map Grid.toRows)
private def box11395_15_gram42_left : Option (Grid 12) := box11395_15_gram42_leftRows.map Grid.ofRows
private theorem box11395_15_gram42_left_eq : splitChild? row11395Orientation.signs box11395_15_gram42_run0 0 0 2 3 (54991935671823) false = box11395_15_gram42_left := by decide +kernel

private def box11395_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram42_run0 0 0 2 3 (54991935671823) true).map Grid.toRows)
private def box11395_15_gram42_right : Option (Grid 12) := box11395_15_gram42_rightRows.map Grid.ofRows
private theorem box11395_15_gram42_right_eq : splitChild? row11395Orientation.signs box11395_15_gram42_run0 0 0 2 3 (54991935671823) true = box11395_15_gram42_right := by decide +kernel

private def box11395_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram42_left.bind (run row11395Orientation.signs 26 0x326565b3b573b563b372b3626532324121304320421032b6b263b372b36240314310b286b2767685728586538253653240212130))).map Grid.toRows)
private def box11395_15_gram43_run0 : Option (Grid 12) := box11395_15_gram43_run0Rows.map Grid.ofRows
private theorem box11395_15_gram43_run0_eq : (box11395_15_gram42_left.bind (run row11395Orientation.signs 26 0x326565b3b573b563b372b3626532324121304320421032b6b263b372b36240314310b286b2767685728586538253653240212130)) = box11395_15_gram43_run0 := by decide +kernel

private theorem box11395_15_gram43_run : box11395_15_gram42_left.bind (run row11395Orientation.signs 26 0x326565b3b573b563b372b3626532324121304320421032b6b263b372b36240314310b286b2767685728586538253653240212130) = box11395_15_gram43_run0 :=
  box11395_15_gram43_run0_eq

def box11395_15_gram43 : Tree 12 := .close 26 0x326565b3b573b563b372b3626532324121304320421032b6b263b372b36240314310b286b2767685728586538253653240212130
private theorem box11395_15_gram43_checked : box11395_15_gram43.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box11395_15_gram43_run (by decide +kernel)

private def box11395_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram42_right.bind (run row11395Orientation.signs 5 0x20414031432121304320))).map Grid.toRows)
private def box11395_15_gram44_run0 : Option (Grid 12) := box11395_15_gram44_run0Rows.map Grid.ofRows
private theorem box11395_15_gram44_run0_eq : (box11395_15_gram42_right.bind (run row11395Orientation.signs 5 0x20414031432121304320)) = box11395_15_gram44_run0 := by decide +kernel

private theorem box11395_15_gram44_run : box11395_15_gram42_right.bind (run row11395Orientation.signs 5 0x20414031432121304320) = box11395_15_gram44_run0 :=
  box11395_15_gram44_run0_eq

def box11395_15_gram44 : Tree 12 := .close 5 0x20414031432121304320
private theorem box11395_15_gram44_checked : box11395_15_gram44.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram44_run (by decide +kernel)

def box11395_15_gram42 : Tree 12 := .split 2 0x65828673 2 3 (54991935671823) box11395_15_gram43 box11395_15_gram44
private theorem box11395_15_gram42_checked : box11395_15_gram42.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box11395_15_gram42_run box11395_15_gram42_left_eq box11395_15_gram42_right_eq box11395_15_gram43_checked box11395_15_gram44_checked

def box11395_15_gram34 : Tree 12 := .split 5 0x82534210827372532130 3 6 (108850583747741) box11395_15_gram35 box11395_15_gram42
private theorem box11395_15_gram34_checked : box11395_15_gram34.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram34_run box11395_15_gram34_left_eq box11395_15_gram34_right_eq box11395_15_gram35_checked box11395_15_gram42_checked

private def box11395_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram33_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_15_gram45_run0 : Option (Grid 12) := box11395_15_gram45_run0Rows.map Grid.ofRows
private theorem box11395_15_gram45_run0_eq : (box11395_15_gram33_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_15_gram45_run0 := by decide +kernel

private theorem box11395_15_gram45_run : box11395_15_gram33_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_15_gram45_run0 :=
  box11395_15_gram45_run0_eq

def box11395_15_gram45 : Tree 12 := .close 1 0x7230
private theorem box11395_15_gram45_checked : box11395_15_gram45.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram45_run (by decide +kernel)

def box11395_15_gram33 : Tree 12 := .split 16 0x4031432070814031432081434031432040314320403143204031432040314320 2 3 (80107499390045) box11395_15_gram34 box11395_15_gram45
private theorem box11395_15_gram33_checked : box11395_15_gram33.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram33_run box11395_15_gram33_left_eq box11395_15_gram33_right_eq box11395_15_gram34_checked box11395_15_gram45_checked

private def box11395_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram32_right.bind (run row11395Orientation.signs 3 0x708161838143))).map Grid.toRows)
private def box11395_15_gram46_run0 : Option (Grid 12) := box11395_15_gram46_run0Rows.map Grid.ofRows
private theorem box11395_15_gram46_run0_eq : (box11395_15_gram32_right.bind (run row11395Orientation.signs 3 0x708161838143)) = box11395_15_gram46_run0 := by decide +kernel

private theorem box11395_15_gram46_run : box11395_15_gram32_right.bind (run row11395Orientation.signs 3 0x708161838143) = box11395_15_gram46_run0 :=
  box11395_15_gram46_run0_eq

private def box11395_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram46_run0 0 0 2 3 (80107499390045) false).map Grid.toRows)
private def box11395_15_gram46_left : Option (Grid 12) := box11395_15_gram46_leftRows.map Grid.ofRows
private theorem box11395_15_gram46_left_eq : splitChild? row11395Orientation.signs box11395_15_gram46_run0 0 0 2 3 (80107499390045) false = box11395_15_gram46_left := by decide +kernel

private def box11395_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram46_run0 0 0 2 3 (80107499390045) true).map Grid.toRows)
private def box11395_15_gram46_right : Option (Grid 12) := box11395_15_gram46_rightRows.map Grid.ofRows
private theorem box11395_15_gram46_right_eq : splitChild? row11395Orientation.signs box11395_15_gram46_run0 0 0 2 3 (80107499390045) true = box11395_15_gram46_right := by decide +kernel

private def box11395_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram46_left.bind (run row11395Orientation.signs 6 0x728586738253827372536032))).map Grid.toRows)
private def box11395_15_gram47_run0 : Option (Grid 12) := box11395_15_gram47_run0Rows.map Grid.ofRows
private theorem box11395_15_gram47_run0_eq : (box11395_15_gram46_left.bind (run row11395Orientation.signs 6 0x728586738253827372536032)) = box11395_15_gram47_run0 := by decide +kernel

private theorem box11395_15_gram47_run : box11395_15_gram46_left.bind (run row11395Orientation.signs 6 0x728586738253827372536032) = box11395_15_gram47_run0 :=
  box11395_15_gram47_run0_eq

private def box11395_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram47_run0 0 0 3 6 (176082766348873) false).map Grid.toRows)
private def box11395_15_gram47_left : Option (Grid 12) := box11395_15_gram47_leftRows.map Grid.ofRows
private theorem box11395_15_gram47_left_eq : splitChild? row11395Orientation.signs box11395_15_gram47_run0 0 0 3 6 (176082766348873) false = box11395_15_gram47_left := by decide +kernel

private def box11395_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram47_run0 0 0 3 6 (176082766348873) true).map Grid.toRows)
private def box11395_15_gram47_right : Option (Grid 12) := box11395_15_gram47_rightRows.map Grid.ofRows
private theorem box11395_15_gram47_right_eq : splitChild? row11395Orientation.signs box11395_15_gram47_run0 0 0 3 6 (176082766348873) true = box11395_15_gram47_right := by decide +kernel

private def box11395_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram47_left.bind (run row11395Orientation.signs 26 0x3041402121502130508732b651838163706380538143b37250626031613043a8a386b286b2767683658386736582763260316130))).map Grid.toRows)
private def box11395_15_gram48_run0 : Option (Grid 12) := box11395_15_gram48_run0Rows.map Grid.ofRows
private theorem box11395_15_gram48_run0_eq : (box11395_15_gram47_left.bind (run row11395Orientation.signs 26 0x3041402121502130508732b651838163706380538143b37250626031613043a8a386b286b2767683658386736582763260316130)) = box11395_15_gram48_run0 := by decide +kernel

private theorem box11395_15_gram48_run : box11395_15_gram47_left.bind (run row11395Orientation.signs 26 0x3041402121502130508732b651838163706380538143b37250626031613043a8a386b286b2767683658386736582763260316130) = box11395_15_gram48_run0 :=
  box11395_15_gram48_run0_eq

def box11395_15_gram48 : Tree 12 := .close 26 0x3041402121502130508732b651838163706380538143b37250626031613043a8a386b286b2767683658386736582763260316130
private theorem box11395_15_gram48_checked : box11395_15_gram48.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box11395_15_gram48_run (by decide +kernel)

private def box11395_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram47_right.bind (run row11395Orientation.signs 1 0x8063))).map Grid.toRows)
private def box11395_15_gram49_run0 : Option (Grid 12) := box11395_15_gram49_run0Rows.map Grid.ofRows
private theorem box11395_15_gram49_run0_eq : (box11395_15_gram47_right.bind (run row11395Orientation.signs 1 0x8063)) = box11395_15_gram49_run0 := by decide +kernel

private theorem box11395_15_gram49_run : box11395_15_gram47_right.bind (run row11395Orientation.signs 1 0x8063) = box11395_15_gram49_run0 :=
  box11395_15_gram49_run0_eq

def box11395_15_gram49 : Tree 12 := .close 1 0x8063
private theorem box11395_15_gram49_checked : box11395_15_gram49.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram49_run (by decide +kernel)

def box11395_15_gram47 : Tree 12 := .split 6 0x728586738253827372536032 3 6 (176082766348873) box11395_15_gram48 box11395_15_gram49
private theorem box11395_15_gram47_checked : box11395_15_gram47.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram47_run box11395_15_gram47_left_eq box11395_15_gram47_right_eq box11395_15_gram48_checked box11395_15_gram49_checked

private def box11395_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram46_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_15_gram50_run0 : Option (Grid 12) := box11395_15_gram50_run0Rows.map Grid.ofRows
private theorem box11395_15_gram50_run0_eq : (box11395_15_gram46_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_15_gram50_run0 := by decide +kernel

private theorem box11395_15_gram50_run : box11395_15_gram46_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_15_gram50_run0 :=
  box11395_15_gram50_run0_eq

def box11395_15_gram50 : Tree 12 := .close 1 0x7230
private theorem box11395_15_gram50_checked : box11395_15_gram50.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram50_run (by decide +kernel)

def box11395_15_gram46 : Tree 12 := .split 3 0x708161838143 2 3 (80107499390045) box11395_15_gram47 box11395_15_gram50
private theorem box11395_15_gram46_checked : box11395_15_gram46.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box11395_15_gram46_run box11395_15_gram46_left_eq box11395_15_gram46_right_eq box11395_15_gram47_checked box11395_15_gram50_checked

def box11395_15_gram32 : Tree 12 := .split 5 0x32414031213032412130 3 6 (142466675048307) box11395_15_gram33 box11395_15_gram46
theorem box11395_15_gram32_checked : box11395_15_gram32.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_15_gram32_run box11395_15_gram32_left_eq box11395_15_gram32_right_eq box11395_15_gram33_checked box11395_15_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
