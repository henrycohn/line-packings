module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box05.Bounds

/-! # Gram checks for row 26365 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_5_gram39_run : box26365_5_gram1_right.bind (run row26365Orientation.signs 0 0x0) = box26365_5_gram1_right :=
  run_from_zero row26365Orientation.signs 0 box26365_5_gram1_right

private def box26365_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram1_right 0 0 2 9 (-159249262494504) false).map Grid.toRows)
private def box26365_5_gram39_left : Option (Grid 12) := box26365_5_gram39_leftRows.map Grid.ofRows
private theorem box26365_5_gram39_left_eq : splitChild? row26365Orientation.signs box26365_5_gram1_right 0 0 2 9 (-159249262494504) false = box26365_5_gram39_left := by decide +kernel

private def box26365_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram1_right 0 0 2 9 (-159249262494504) true).map Grid.toRows)
private def box26365_5_gram39_right : Option (Grid 12) := box26365_5_gram39_rightRows.map Grid.ofRows
private theorem box26365_5_gram39_right_eq : splitChild? row26365Orientation.signs box26365_5_gram1_right 0 0 2 9 (-159249262494504) true = box26365_5_gram39_right := by decide +kernel

private theorem box26365_5_gram40_run : box26365_5_gram39_left.bind (run row26365Orientation.signs 0 0x0) = box26365_5_gram39_left :=
  run_from_zero row26365Orientation.signs 0 box26365_5_gram39_left

private def box26365_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram39_left 0 0 2 4 (-66724951143955) false).map Grid.toRows)
private def box26365_5_gram40_left : Option (Grid 12) := box26365_5_gram40_leftRows.map Grid.ofRows
private theorem box26365_5_gram40_left_eq : splitChild? row26365Orientation.signs box26365_5_gram39_left 0 0 2 4 (-66724951143955) false = box26365_5_gram40_left := by decide +kernel

private def box26365_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram39_left 0 0 2 4 (-66724951143955) true).map Grid.toRows)
private def box26365_5_gram40_right : Option (Grid 12) := box26365_5_gram40_rightRows.map Grid.ofRows
private theorem box26365_5_gram40_right_eq : splitChild? row26365Orientation.signs box26365_5_gram39_left 0 0 2 4 (-66724951143955) true = box26365_5_gram40_right := by decide +kernel

private def box26365_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram40_left.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_5_gram41_run0 : Option (Grid 12) := box26365_5_gram41_run0Rows.map Grid.ofRows
private theorem box26365_5_gram41_run0_eq : (box26365_5_gram40_left.bind (run row26365Orientation.signs 1 0x8462)) = box26365_5_gram41_run0 := by decide +kernel

private theorem box26365_5_gram41_run : box26365_5_gram40_left.bind (run row26365Orientation.signs 1 0x8462) = box26365_5_gram41_run0 :=
  box26365_5_gram41_run0_eq

private def box26365_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram41_run0 0 0 2 9 (-182626880537307) false).map Grid.toRows)
private def box26365_5_gram41_left : Option (Grid 12) := box26365_5_gram41_leftRows.map Grid.ofRows
private theorem box26365_5_gram41_left_eq : splitChild? row26365Orientation.signs box26365_5_gram41_run0 0 0 2 9 (-182626880537307) false = box26365_5_gram41_left := by decide +kernel

private def box26365_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram41_run0 0 0 2 9 (-182626880537307) true).map Grid.toRows)
private def box26365_5_gram41_right : Option (Grid 12) := box26365_5_gram41_rightRows.map Grid.ofRows
private theorem box26365_5_gram41_right_eq : splitChild? row26365Orientation.signs box26365_5_gram41_run0 0 0 2 9 (-182626880537307) true = box26365_5_gram41_right := by decide +kernel

private def box26365_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram41_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_5_gram42_run0 : Option (Grid 12) := box26365_5_gram42_run0Rows.map Grid.ofRows
private theorem box26365_5_gram42_run0_eq : (box26365_5_gram41_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_5_gram42_run0 := by decide +kernel

private theorem box26365_5_gram42_run : box26365_5_gram41_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_5_gram42_run0 :=
  box26365_5_gram42_run0_eq

private def box26365_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram42_run0 0 0 2 4 (-88333387019273) false).map Grid.toRows)
private def box26365_5_gram42_left : Option (Grid 12) := box26365_5_gram42_leftRows.map Grid.ofRows
private theorem box26365_5_gram42_left_eq : splitChild? row26365Orientation.signs box26365_5_gram42_run0 0 0 2 4 (-88333387019273) false = box26365_5_gram42_left := by decide +kernel

private def box26365_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram42_run0 0 0 2 4 (-88333387019273) true).map Grid.toRows)
private def box26365_5_gram42_right : Option (Grid 12) := box26365_5_gram42_rightRows.map Grid.ofRows
private theorem box26365_5_gram42_right_eq : splitChild? row26365Orientation.signs box26365_5_gram42_run0 0 0 2 4 (-88333387019273) true = box26365_5_gram42_right := by decide +kernel

private def box26365_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram42_left.bind (run row26365Orientation.signs 32 0xb1a5a165b182b542813265a152a1a261526142315421b48032406140214042303210b287b1a6a186a1655293b483b382b082813265a13241a821602187408240214087208420b287a18680428061a821846021608740612060428061607476427042a165a2647492))).map Grid.toRows)
private def box26365_5_gram43_run0 : Option (Grid 12) := box26365_5_gram43_run0Rows.map Grid.ofRows
private theorem box26365_5_gram43_run0_eq : (box26365_5_gram42_left.bind (run row26365Orientation.signs 32 0xb1a5a165b182b542813265a152a1a261526142315421b48032406140214042303210b287b1a6a186a1655293b483b382b082813265a13241a821602187408240214087208420b287a18680428061a821846021608740612060428061607476427042a165a2647492)) = box26365_5_gram43_run0 := by decide +kernel

private def box26365_5_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram43_run0.bind (run row26365Orientation.signs 20 0xb1a5a165b182b542813265a152a1a261526142315421b48032406140214042303210b287b1a6a186))).map Grid.toRows)
private def box26365_5_gram43_run32 : Option (Grid 12) := box26365_5_gram43_run32Rows.map Grid.ofRows
private theorem box26365_5_gram43_run32_eq : (box26365_5_gram43_run0.bind (run row26365Orientation.signs 20 0xb1a5a165b182b542813265a152a1a261526142315421b48032406140214042303210b287b1a6a186)) = box26365_5_gram43_run32 := by decide +kernel

private theorem box26365_5_gram43_run : box26365_5_gram42_left.bind (run row26365Orientation.signs 52 0xb1a5a165b182b542813265a152a1a261526142315421b48032406140214042303210b287b1a6a186a1655293b483b382b082813265a13241a821602187408240214087208420b287a18680428061a821846021608740612060428061607476427042a165a2647492) = box26365_5_gram43_run32 :=
  run_from_eq row26365Orientation.signs 32 20 0xb1a5a165b182b542813265a152a1a261526142315421b48032406140214042303210b287b1a6a186a1655293b483b382b082813265a13241a821602187408240214087208420b287a18680428061a821846021608740612060428061607476427042a165a2647492 box26365_5_gram43_run0_eq (box26365_5_gram43_run32_eq)

def box26365_5_gram43 : Tree 12 := .close 52 0xb1a5a165b182b542813265a152a1a261526142315421b48032406140214042303210b287b1a6a186a1655293b483b382b082813265a13241a821602187408240214087208420b287a18680428061a821846021608740612060428061607476427042a165a2647492
private theorem box26365_5_gram43_checked : box26365_5_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram43_run (by decide +kernel)

private def box26365_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram42_right.bind (run row26365Orientation.signs 9 0x827087408240843080437492846280427042))).map Grid.toRows)
private def box26365_5_gram44_run0 : Option (Grid 12) := box26365_5_gram44_run0Rows.map Grid.ofRows
private theorem box26365_5_gram44_run0_eq : (box26365_5_gram42_right.bind (run row26365Orientation.signs 9 0x827087408240843080437492846280427042)) = box26365_5_gram44_run0 := by decide +kernel

private theorem box26365_5_gram44_run : box26365_5_gram42_right.bind (run row26365Orientation.signs 9 0x827087408240843080437492846280427042) = box26365_5_gram44_run0 :=
  box26365_5_gram44_run0_eq

def box26365_5_gram44 : Tree 12 := .close 9 0x827087408240843080437492846280427042
private theorem box26365_5_gram44_checked : box26365_5_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram44_run (by decide +kernel)

def box26365_5_gram42 : Tree 12 := .split 1 0x7492 2 4 (-88333387019273) box26365_5_gram43 box26365_5_gram44
private theorem box26365_5_gram42_checked : box26365_5_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram42_run box26365_5_gram42_left_eq box26365_5_gram42_right_eq box26365_5_gram43_checked box26365_5_gram44_checked

private def box26365_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram41_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_5_gram45_run0 : Option (Grid 12) := box26365_5_gram45_run0Rows.map Grid.ofRows
private theorem box26365_5_gram45_run0_eq : (box26365_5_gram41_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_5_gram45_run0 := by decide +kernel

private theorem box26365_5_gram45_run : box26365_5_gram41_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_5_gram45_run0 :=
  box26365_5_gram45_run0_eq

private def box26365_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram45_run0 0 0 2 4 (-88333387019273) false).map Grid.toRows)
private def box26365_5_gram45_left : Option (Grid 12) := box26365_5_gram45_leftRows.map Grid.ofRows
private theorem box26365_5_gram45_left_eq : splitChild? row26365Orientation.signs box26365_5_gram45_run0 0 0 2 4 (-88333387019273) false = box26365_5_gram45_left := by decide +kernel

private def box26365_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram45_run0 0 0 2 4 (-88333387019273) true).map Grid.toRows)
private def box26365_5_gram45_right : Option (Grid 12) := box26365_5_gram45_rightRows.map Grid.ofRows
private theorem box26365_5_gram45_right_eq : splitChild? row26365Orientation.signs box26365_5_gram45_run0 0 0 2 4 (-88333387019273) true = box26365_5_gram45_right := by decide +kernel

private def box26365_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram45_left.bind (run row26365Orientation.signs 32 0xb182b152b54252415421b48021303210b297b1a5a16554935293b483b382b082b9809840824032402140b0a43294219480428061846093409140a064b4839042604291306074907276427042b2877492))).map Grid.toRows)
private def box26365_5_gram46_run0 : Option (Grid 12) := box26365_5_gram46_run0Rows.map Grid.ofRows
private theorem box26365_5_gram46_run0_eq : (box26365_5_gram45_left.bind (run row26365Orientation.signs 32 0xb182b152b54252415421b48021303210b297b1a5a16554935293b483b382b082b9809840824032402140b0a43294219480428061846093409140a064b4839042604291306074907276427042b2877492)) = box26365_5_gram46_run0 := by decide +kernel

private def box26365_5_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram46_run0.bind (run row26365Orientation.signs 8 0xb182b152b54252415421b48021303210))).map Grid.toRows)
private def box26365_5_gram46_run32 : Option (Grid 12) := box26365_5_gram46_run32Rows.map Grid.ofRows
private theorem box26365_5_gram46_run32_eq : (box26365_5_gram46_run0.bind (run row26365Orientation.signs 8 0xb182b152b54252415421b48021303210)) = box26365_5_gram46_run32 := by decide +kernel

private theorem box26365_5_gram46_run : box26365_5_gram45_left.bind (run row26365Orientation.signs 40 0xb182b152b54252415421b48021303210b297b1a5a16554935293b483b382b082b9809840824032402140b0a43294219480428061846093409140a064b4839042604291306074907276427042b2877492) = box26365_5_gram46_run32 :=
  run_from_eq row26365Orientation.signs 32 8 0xb182b152b54252415421b48021303210b297b1a5a16554935293b483b382b082b9809840824032402140b0a43294219480428061846093409140a064b4839042604291306074907276427042b2877492 box26365_5_gram46_run0_eq (box26365_5_gram46_run32_eq)

def box26365_5_gram46 : Tree 12 := .close 40 0xb182b152b54252415421b48021303210b297b1a5a16554935293b483b382b082b9809840824032402140b0a43294219480428061846093409140a064b4839042604291306074907276427042b2877492
private theorem box26365_5_gram46_checked : box26365_5_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram46_run (by decide +kernel)

private def box26365_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram45_right.bind (run row26365Orientation.signs 8 0x87408430872080437492846280427042))).map Grid.toRows)
private def box26365_5_gram47_run0 : Option (Grid 12) := box26365_5_gram47_run0Rows.map Grid.ofRows
private theorem box26365_5_gram47_run0_eq : (box26365_5_gram45_right.bind (run row26365Orientation.signs 8 0x87408430872080437492846280427042)) = box26365_5_gram47_run0 := by decide +kernel

private theorem box26365_5_gram47_run : box26365_5_gram45_right.bind (run row26365Orientation.signs 8 0x87408430872080437492846280427042) = box26365_5_gram47_run0 :=
  box26365_5_gram47_run0_eq

def box26365_5_gram47 : Tree 12 := .close 8 0x87408430872080437492846280427042
private theorem box26365_5_gram47_checked : box26365_5_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram47_run (by decide +kernel)

def box26365_5_gram45 : Tree 12 := .split 1 0x7492 2 4 (-88333387019273) box26365_5_gram46 box26365_5_gram47
private theorem box26365_5_gram45_checked : box26365_5_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram45_run box26365_5_gram45_left_eq box26365_5_gram45_right_eq box26365_5_gram46_checked box26365_5_gram47_checked

def box26365_5_gram41 : Tree 12 := .split 1 0x8462 2 9 (-182626880537307) box26365_5_gram42 box26365_5_gram45
private theorem box26365_5_gram41_checked : box26365_5_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram41_run box26365_5_gram41_left_eq box26365_5_gram41_right_eq box26365_5_gram42_checked box26365_5_gram45_checked

private def box26365_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram40_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_5_gram48_run0 : Option (Grid 12) := box26365_5_gram48_run0Rows.map Grid.ofRows
private theorem box26365_5_gram48_run0_eq : (box26365_5_gram40_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_5_gram48_run0 := by decide +kernel

private theorem box26365_5_gram48_run : box26365_5_gram40_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_5_gram48_run0 :=
  box26365_5_gram48_run0_eq

def box26365_5_gram48 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_5_gram48_checked : box26365_5_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram48_run (by decide +kernel)

def box26365_5_gram40 : Tree 12 := .split 0 0x0 2 4 (-66724951143955) box26365_5_gram41 box26365_5_gram48
private theorem box26365_5_gram40_checked : box26365_5_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram40_run box26365_5_gram40_left_eq box26365_5_gram40_right_eq box26365_5_gram41_checked box26365_5_gram48_checked

private theorem box26365_5_gram49_run : box26365_5_gram39_right.bind (run row26365Orientation.signs 0 0x0) = box26365_5_gram39_right :=
  run_from_zero row26365Orientation.signs 0 box26365_5_gram39_right

private def box26365_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram39_right 0 0 2 4 (-66724951143955) false).map Grid.toRows)
private def box26365_5_gram49_left : Option (Grid 12) := box26365_5_gram49_leftRows.map Grid.ofRows
private theorem box26365_5_gram49_left_eq : splitChild? row26365Orientation.signs box26365_5_gram39_right 0 0 2 4 (-66724951143955) false = box26365_5_gram49_left := by decide +kernel

private def box26365_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram39_right 0 0 2 4 (-66724951143955) true).map Grid.toRows)
private def box26365_5_gram49_right : Option (Grid 12) := box26365_5_gram49_rightRows.map Grid.ofRows
private theorem box26365_5_gram49_right_eq : splitChild? row26365Orientation.signs box26365_5_gram39_right 0 0 2 4 (-66724951143955) true = box26365_5_gram49_right := by decide +kernel

private def box26365_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram49_left.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_5_gram50_run0 : Option (Grid 12) := box26365_5_gram50_run0Rows.map Grid.ofRows
private theorem box26365_5_gram50_run0_eq : (box26365_5_gram49_left.bind (run row26365Orientation.signs 1 0x8462)) = box26365_5_gram50_run0 := by decide +kernel

private theorem box26365_5_gram50_run : box26365_5_gram49_left.bind (run row26365Orientation.signs 1 0x8462) = box26365_5_gram50_run0 :=
  box26365_5_gram50_run0_eq

private def box26365_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram50_run0 0 0 2 9 (-135871644451701) false).map Grid.toRows)
private def box26365_5_gram50_left : Option (Grid 12) := box26365_5_gram50_leftRows.map Grid.ofRows
private theorem box26365_5_gram50_left_eq : splitChild? row26365Orientation.signs box26365_5_gram50_run0 0 0 2 9 (-135871644451701) false = box26365_5_gram50_left := by decide +kernel

private def box26365_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram50_run0 0 0 2 9 (-135871644451701) true).map Grid.toRows)
private def box26365_5_gram50_right : Option (Grid 12) := box26365_5_gram50_rightRows.map Grid.ofRows
private theorem box26365_5_gram50_right_eq : splitChild? row26365Orientation.signs box26365_5_gram50_run0 0 0 2 9 (-135871644451701) true = box26365_5_gram50_right := by decide +kernel

private def box26365_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram50_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_5_gram51_run0 : Option (Grid 12) := box26365_5_gram51_run0Rows.map Grid.ofRows
private theorem box26365_5_gram51_run0_eq : (box26365_5_gram50_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_5_gram51_run0 := by decide +kernel

private theorem box26365_5_gram51_run : box26365_5_gram50_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_5_gram51_run0 :=
  box26365_5_gram51_run0_eq

private def box26365_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram51_run0 0 0 2 4 (-88333387019273) false).map Grid.toRows)
private def box26365_5_gram51_left : Option (Grid 12) := box26365_5_gram51_leftRows.map Grid.ofRows
private theorem box26365_5_gram51_left_eq : splitChild? row26365Orientation.signs box26365_5_gram51_run0 0 0 2 4 (-88333387019273) false = box26365_5_gram51_left := by decide +kernel

private def box26365_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram51_run0 0 0 2 4 (-88333387019273) true).map Grid.toRows)
private def box26365_5_gram51_right : Option (Grid 12) := box26365_5_gram51_rightRows.map Grid.ofRows
private theorem box26365_5_gram51_right_eq : splitChild? row26365Orientation.signs box26365_5_gram51_run0 0 0 2 4 (-88333387019273) true = box26365_5_gram51_right := by decide +kernel

private def box26365_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram51_left.bind (run row26365Orientation.signs 6 0x942090429240907270427492))).map Grid.toRows)
private def box26365_5_gram52_run0 : Option (Grid 12) := box26365_5_gram52_run0Rows.map Grid.ofRows
private theorem box26365_5_gram52_run0_eq : (box26365_5_gram51_left.bind (run row26365Orientation.signs 6 0x942090429240907270427492)) = box26365_5_gram52_run0 := by decide +kernel

private theorem box26365_5_gram52_run : box26365_5_gram51_left.bind (run row26365Orientation.signs 6 0x942090429240907270427492) = box26365_5_gram52_run0 :=
  box26365_5_gram52_run0_eq

def box26365_5_gram52 : Tree 12 := .close 6 0x942090429240907270427492
private theorem box26365_5_gram52_checked : box26365_5_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram51_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram52_run (by decide +kernel)

private def box26365_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram51_right.bind (run row26365Orientation.signs 9 0x827087408240843080437492846280427042))).map Grid.toRows)
private def box26365_5_gram53_run0 : Option (Grid 12) := box26365_5_gram53_run0Rows.map Grid.ofRows
private theorem box26365_5_gram53_run0_eq : (box26365_5_gram51_right.bind (run row26365Orientation.signs 9 0x827087408240843080437492846280427042)) = box26365_5_gram53_run0 := by decide +kernel

private theorem box26365_5_gram53_run : box26365_5_gram51_right.bind (run row26365Orientation.signs 9 0x827087408240843080437492846280427042) = box26365_5_gram53_run0 :=
  box26365_5_gram53_run0_eq

def box26365_5_gram53 : Tree 12 := .close 9 0x827087408240843080437492846280427042
private theorem box26365_5_gram53_checked : box26365_5_gram53.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram53_run (by decide +kernel)

def box26365_5_gram51 : Tree 12 := .split 1 0x7492 2 4 (-88333387019273) box26365_5_gram52 box26365_5_gram53
private theorem box26365_5_gram51_checked : box26365_5_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram51_run box26365_5_gram51_left_eq box26365_5_gram51_right_eq box26365_5_gram52_checked box26365_5_gram53_checked

private def box26365_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram50_right.bind (run row26365Orientation.signs 4 0x7492609290729642))).map Grid.toRows)
private def box26365_5_gram54_run0 : Option (Grid 12) := box26365_5_gram54_run0Rows.map Grid.ofRows
private theorem box26365_5_gram54_run0_eq : (box26365_5_gram50_right.bind (run row26365Orientation.signs 4 0x7492609290729642)) = box26365_5_gram54_run0 := by decide +kernel

private theorem box26365_5_gram54_run : box26365_5_gram50_right.bind (run row26365Orientation.signs 4 0x7492609290729642) = box26365_5_gram54_run0 :=
  box26365_5_gram54_run0_eq

private def box26365_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram54_run0 0 0 2 4 (-88333387019273) false).map Grid.toRows)
private def box26365_5_gram54_left : Option (Grid 12) := box26365_5_gram54_leftRows.map Grid.ofRows
private theorem box26365_5_gram54_left_eq : splitChild? row26365Orientation.signs box26365_5_gram54_run0 0 0 2 4 (-88333387019273) false = box26365_5_gram54_left := by decide +kernel

private def box26365_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram54_run0 0 0 2 4 (-88333387019273) true).map Grid.toRows)
private def box26365_5_gram54_right : Option (Grid 12) := box26365_5_gram54_rightRows.map Grid.ofRows
private theorem box26365_5_gram54_right_eq : splitChild? row26365Orientation.signs box26365_5_gram54_run0 0 0 2 4 (-88333387019273) true = box26365_5_gram54_right := by decide +kernel

private def box26365_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram54_left.bind (run row26365Orientation.signs 7 0x7420709676927492609296429042))).map Grid.toRows)
private def box26365_5_gram55_run0 : Option (Grid 12) := box26365_5_gram55_run0Rows.map Grid.ofRows
private theorem box26365_5_gram55_run0_eq : (box26365_5_gram54_left.bind (run row26365Orientation.signs 7 0x7420709676927492609296429042)) = box26365_5_gram55_run0 := by decide +kernel

private theorem box26365_5_gram55_run : box26365_5_gram54_left.bind (run row26365Orientation.signs 7 0x7420709676927492609296429042) = box26365_5_gram55_run0 :=
  box26365_5_gram55_run0_eq

def box26365_5_gram55 : Tree 12 := .close 7 0x7420709676927492609296429042
private theorem box26365_5_gram55_checked : box26365_5_gram55.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram55_run (by decide +kernel)

private def box26365_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram54_right.bind (run row26365Orientation.signs 4 0x7062764270426042))).map Grid.toRows)
private def box26365_5_gram56_run0 : Option (Grid 12) := box26365_5_gram56_run0Rows.map Grid.ofRows
private theorem box26365_5_gram56_run0_eq : (box26365_5_gram54_right.bind (run row26365Orientation.signs 4 0x7062764270426042)) = box26365_5_gram56_run0 := by decide +kernel

private theorem box26365_5_gram56_run : box26365_5_gram54_right.bind (run row26365Orientation.signs 4 0x7062764270426042) = box26365_5_gram56_run0 :=
  box26365_5_gram56_run0_eq

def box26365_5_gram56 : Tree 12 := .close 4 0x7062764270426042
private theorem box26365_5_gram56_checked : box26365_5_gram56.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram56_run (by decide +kernel)

def box26365_5_gram54 : Tree 12 := .split 4 0x7492609290729642 2 4 (-88333387019273) box26365_5_gram55 box26365_5_gram56
private theorem box26365_5_gram54_checked : box26365_5_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram54_run box26365_5_gram54_left_eq box26365_5_gram54_right_eq box26365_5_gram55_checked box26365_5_gram56_checked

def box26365_5_gram50 : Tree 12 := .split 1 0x8462 2 9 (-135871644451701) box26365_5_gram51 box26365_5_gram54
private theorem box26365_5_gram50_checked : box26365_5_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram50_run box26365_5_gram50_left_eq box26365_5_gram50_right_eq box26365_5_gram51_checked box26365_5_gram54_checked

private def box26365_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram49_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_5_gram57_run0 : Option (Grid 12) := box26365_5_gram57_run0Rows.map Grid.ofRows
private theorem box26365_5_gram57_run0_eq : (box26365_5_gram49_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_5_gram57_run0 := by decide +kernel

private theorem box26365_5_gram57_run : box26365_5_gram49_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_5_gram57_run0 :=
  box26365_5_gram57_run0_eq

def box26365_5_gram57 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_5_gram57_checked : box26365_5_gram57.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram57_run (by decide +kernel)

def box26365_5_gram49 : Tree 12 := .split 0 0x0 2 4 (-66724951143955) box26365_5_gram50 box26365_5_gram57
private theorem box26365_5_gram49_checked : box26365_5_gram49.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram49_run box26365_5_gram49_left_eq box26365_5_gram49_right_eq box26365_5_gram50_checked box26365_5_gram57_checked

def box26365_5_gram39 : Tree 12 := .split 0 0x0 2 9 (-159249262494504) box26365_5_gram40 box26365_5_gram49
theorem box26365_5_gram39_checked : box26365_5_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram39_run box26365_5_gram39_left_eq box26365_5_gram39_right_eq box26365_5_gram40_checked box26365_5_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
