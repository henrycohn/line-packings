module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box5125_11_start : Option (Grid 12) := box5125_11_startRows.map Grid.ofRows
private theorem box5125_11_start_eq : (some (angleStart row5125Pattern row5125Cuts (207851678114774, 208221114021707))) = box5125_11_start := by decide +kernel

private def box5125_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_start.bind (run row5125Orientation.signs 8 0x326121303210326121303261403121303210437121303210714343713261217021303210a374a174516371434371))).map Grid.toRows)
private def box5125_11_gram0_run0 : Option (Grid 12) := box5125_11_gram0_run0Rows.map Grid.ofRows
private theorem box5125_11_gram0_run0_eq : (box5125_11_start.bind (run row5125Orientation.signs 8 0x326121303210326121303261403121303210437121303210714343713261217021303210a374a174516371434371)) = box5125_11_gram0_run0 := by decide +kernel

private def box5125_11_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram0_run0.bind (run row5125Orientation.signs 8 0x326121303210326121303261403121303210437121303210714343713261))).map Grid.toRows)
private def box5125_11_gram0_run8 : Option (Grid 12) := box5125_11_gram0_run8Rows.map Grid.ofRows
private theorem box5125_11_gram0_run8_eq : (box5125_11_gram0_run0.bind (run row5125Orientation.signs 8 0x326121303210326121303261403121303210437121303210714343713261)) = box5125_11_gram0_run8 := by decide +kernel

private def box5125_11_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram0_run8.bind (run row5125Orientation.signs 7 0x3261213032103261213032614031))).map Grid.toRows)
private def box5125_11_gram0_run16 : Option (Grid 12) := box5125_11_gram0_run16Rows.map Grid.ofRows
private theorem box5125_11_gram0_run16_eq : (box5125_11_gram0_run8.bind (run row5125Orientation.signs 7 0x3261213032103261213032614031)) = box5125_11_gram0_run16 := by decide +kernel

private theorem box5125_11_gram0_run : box5125_11_start.bind (run row5125Orientation.signs 23 0x326121303210326121303261403121303210437121303210714343713261217021303210a374a174516371434371) = box5125_11_gram0_run16 :=
  run_from_eq row5125Orientation.signs 8 15 0x326121303210326121303261403121303210437121303210714343713261217021303210a374a174516371434371 box5125_11_gram0_run0_eq (run_from_eq row5125Orientation.signs 8 7 0x326121303210326121303261403121303210437121303210714343713261 box5125_11_gram0_run8_eq (box5125_11_gram0_run16_eq))

private def box5125_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram0_run16 0 0 6 9 (-116858542213403) false).map Grid.toRows)
private def box5125_11_gram0_left : Option (Grid 12) := box5125_11_gram0_leftRows.map Grid.ofRows
private theorem box5125_11_gram0_left_eq : splitChild? row5125Orientation.signs box5125_11_gram0_run16 0 0 6 9 (-116858542213403) false = box5125_11_gram0_left := by decide +kernel

private def box5125_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram0_run16 0 0 6 9 (-116858542213403) true).map Grid.toRows)
private def box5125_11_gram0_right : Option (Grid 12) := box5125_11_gram0_rightRows.map Grid.ofRows
private theorem box5125_11_gram0_right_eq : splitChild? row5125Orientation.signs box5125_11_gram0_run16 0 0 6 9 (-116858542213403) true = box5125_11_gram0_right := by decide +kernel

private def box5125_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram0_left.bind (run row5125Orientation.signs 8 0x2130421032109321213032103261213032103261213032109261326121303210a695326121303210))).map Grid.toRows)
private def box5125_11_gram1_run0 : Option (Grid 12) := box5125_11_gram1_run0Rows.map Grid.ofRows
private theorem box5125_11_gram1_run0_eq : (box5125_11_gram0_left.bind (run row5125Orientation.signs 8 0x2130421032109321213032103261213032103261213032109261326121303210a695326121303210)) = box5125_11_gram1_run0 := by decide +kernel

private def box5125_11_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram1_run0.bind (run row5125Orientation.signs 8 0x213042103210932121303210326121303210326121303210))).map Grid.toRows)
private def box5125_11_gram1_run8 : Option (Grid 12) := box5125_11_gram1_run8Rows.map Grid.ofRows
private theorem box5125_11_gram1_run8_eq : (box5125_11_gram1_run0.bind (run row5125Orientation.signs 8 0x213042103210932121303210326121303210326121303210)) = box5125_11_gram1_run8 := by decide +kernel

private def box5125_11_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram1_run8.bind (run row5125Orientation.signs 4 0x2130421032109321))).map Grid.toRows)
private def box5125_11_gram1_run16 : Option (Grid 12) := box5125_11_gram1_run16Rows.map Grid.ofRows
private theorem box5125_11_gram1_run16_eq : (box5125_11_gram1_run8.bind (run row5125Orientation.signs 4 0x2130421032109321)) = box5125_11_gram1_run16 := by decide +kernel

private theorem box5125_11_gram1_run : box5125_11_gram0_left.bind (run row5125Orientation.signs 20 0x2130421032109321213032103261213032103261213032109261326121303210a695326121303210) = box5125_11_gram1_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0x2130421032109321213032103261213032103261213032109261326121303210a695326121303210 box5125_11_gram1_run0_eq (run_from_eq row5125Orientation.signs 8 4 0x213042103210932121303210326121303210326121303210 box5125_11_gram1_run8_eq (box5125_11_gram1_run16_eq))

private def box5125_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram1_run16 0 0 10 11 (94509924086677) false).map Grid.toRows)
private def box5125_11_gram1_left : Option (Grid 12) := box5125_11_gram1_leftRows.map Grid.ofRows
private theorem box5125_11_gram1_left_eq : splitChild? row5125Orientation.signs box5125_11_gram1_run16 0 0 10 11 (94509924086677) false = box5125_11_gram1_left := by decide +kernel

private def box5125_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram1_run16 0 0 10 11 (94509924086677) true).map Grid.toRows)
private def box5125_11_gram1_right : Option (Grid 12) := box5125_11_gram1_rightRows.map Grid.ofRows
private theorem box5125_11_gram1_right_eq : splitChild? row5125Orientation.signs box5125_11_gram1_run16 0 0 10 11 (94509924086677) true = box5125_11_gram1_right := by decide +kernel

private def box5125_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram1_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_11_gram2_run0 : Option (Grid 12) := box5125_11_gram2_run0Rows.map Grid.ofRows
private theorem box5125_11_gram2_run0_eq : (box5125_11_gram1_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_11_gram2_run0 := by decide +kernel

private theorem box5125_11_gram2_run : box5125_11_gram1_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_11_gram2_run0 :=
  box5125_11_gram2_run0_eq

private def box5125_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram2_run0 0 0 6 9 (-162539828117555) false).map Grid.toRows)
private def box5125_11_gram2_left : Option (Grid 12) := box5125_11_gram2_leftRows.map Grid.ofRows
private theorem box5125_11_gram2_left_eq : splitChild? row5125Orientation.signs box5125_11_gram2_run0 0 0 6 9 (-162539828117555) false = box5125_11_gram2_left := by decide +kernel

private def box5125_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram2_run0 0 0 6 9 (-162539828117555) true).map Grid.toRows)
private def box5125_11_gram2_right : Option (Grid 12) := box5125_11_gram2_rightRows.map Grid.ofRows
private theorem box5125_11_gram2_right_eq : splitChild? row5125Orientation.signs box5125_11_gram2_run0 0 0 6 9 (-162539828117555) true = box5125_11_gram2_right := by decide +kernel

private def box5125_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram2_left.bind (run row5125Orientation.signs 6 0xb3a993a7b397a397b3969365))).map Grid.toRows)
private def box5125_11_gram3_run0 : Option (Grid 12) := box5125_11_gram3_run0Rows.map Grid.ofRows
private theorem box5125_11_gram3_run0_eq : (box5125_11_gram2_left.bind (run row5125Orientation.signs 6 0xb3a993a7b397a397b3969365)) = box5125_11_gram3_run0 := by decide +kernel

private theorem box5125_11_gram3_run : box5125_11_gram2_left.bind (run row5125Orientation.signs 6 0xb3a993a7b397a397b3969365) = box5125_11_gram3_run0 :=
  box5125_11_gram3_run0_eq

def box5125_11_gram3 : Tree 12 := .close 6 0xb3a993a7b397a397b3969365
private theorem box5125_11_gram3_checked : box5125_11_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_11_gram3_run (by decide +kernel)

private def box5125_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram2_right.bind (run row5125Orientation.signs 5 0x76a5659776a5659776b9))).map Grid.toRows)
private def box5125_11_gram4_run0 : Option (Grid 12) := box5125_11_gram4_run0Rows.map Grid.ofRows
private theorem box5125_11_gram4_run0_eq : (box5125_11_gram2_right.bind (run row5125Orientation.signs 5 0x76a5659776a5659776b9)) = box5125_11_gram4_run0 := by decide +kernel

private theorem box5125_11_gram4_run : box5125_11_gram2_right.bind (run row5125Orientation.signs 5 0x76a5659776a5659776b9) = box5125_11_gram4_run0 :=
  box5125_11_gram4_run0_eq

private def box5125_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram4_run0 0 0 10 11 (60002947245887) false).map Grid.toRows)
private def box5125_11_gram4_left : Option (Grid 12) := box5125_11_gram4_leftRows.map Grid.ofRows
private theorem box5125_11_gram4_left_eq : splitChild? row5125Orientation.signs box5125_11_gram4_run0 0 0 10 11 (60002947245887) false = box5125_11_gram4_left := by decide +kernel

private def box5125_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram4_run0 0 0 10 11 (60002947245887) true).map Grid.toRows)
private def box5125_11_gram4_right : Option (Grid 12) := box5125_11_gram4_rightRows.map Grid.ofRows
private theorem box5125_11_gram4_right_eq : splitChild? row5125Orientation.signs box5125_11_gram4_run0 0 0 10 11 (60002947245887) true = box5125_11_gram4_right := by decide +kernel

private def box5125_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram4_left.bind (run row5125Orientation.signs 3 0x76b9b7a9b7a5))).map Grid.toRows)
private def box5125_11_gram5_run0 : Option (Grid 12) := box5125_11_gram5_run0Rows.map Grid.ofRows
private theorem box5125_11_gram5_run0_eq : (box5125_11_gram4_left.bind (run row5125Orientation.signs 3 0x76b9b7a9b7a5)) = box5125_11_gram5_run0 := by decide +kernel

private theorem box5125_11_gram5_run : box5125_11_gram4_left.bind (run row5125Orientation.signs 3 0x76b9b7a9b7a5) = box5125_11_gram5_run0 :=
  box5125_11_gram5_run0_eq

def box5125_11_gram5 : Tree 12 := .close 3 0x76b9b7a9b7a5
private theorem box5125_11_gram5_checked : box5125_11_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_11_gram5_run (by decide +kernel)

private def box5125_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram4_right.bind (run row5125Orientation.signs 8 0x937593655362324143b993b765974296b37676a5b365657376b964b9b7a9b4a9))).map Grid.toRows)
private def box5125_11_gram6_run0 : Option (Grid 12) := box5125_11_gram6_run0Rows.map Grid.ofRows
private theorem box5125_11_gram6_run0_eq : (box5125_11_gram4_right.bind (run row5125Orientation.signs 8 0x937593655362324143b993b765974296b37676a5b365657376b964b9b7a9b4a9)) = box5125_11_gram6_run0 := by decide +kernel

private def box5125_11_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram6_run0.bind (run row5125Orientation.signs 8 0x937593655362324143b993b765974296))).map Grid.toRows)
private def box5125_11_gram6_run8 : Option (Grid 12) := box5125_11_gram6_run8Rows.map Grid.ofRows
private theorem box5125_11_gram6_run8_eq : (box5125_11_gram6_run0.bind (run row5125Orientation.signs 8 0x937593655362324143b993b765974296)) = box5125_11_gram6_run8 := by decide +kernel

private theorem box5125_11_gram6_run : box5125_11_gram4_right.bind (run row5125Orientation.signs 16 0x937593655362324143b993b765974296b37676a5b365657376b964b9b7a9b4a9) = box5125_11_gram6_run8 :=
  run_from_eq row5125Orientation.signs 8 8 0x937593655362324143b993b765974296b37676a5b365657376b964b9b7a9b4a9 box5125_11_gram6_run0_eq (box5125_11_gram6_run8_eq)

def box5125_11_gram6 : Tree 12 := .close 16 0x937593655362324143b993b765974296b37676a5b365657376b964b9b7a9b4a9
private theorem box5125_11_gram6_checked : box5125_11_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_11_gram6_run (by decide +kernel)

def box5125_11_gram4 : Tree 12 := .split 5 0x76a5659776a5659776b9 10 11 (60002947245887) box5125_11_gram5 box5125_11_gram6
private theorem box5125_11_gram4_checked : box5125_11_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_11_gram4_run box5125_11_gram4_left_eq box5125_11_gram4_right_eq box5125_11_gram5_checked box5125_11_gram6_checked

def box5125_11_gram2 : Tree 12 := .split 1 0xb7a5 6 9 (-162539828117555) box5125_11_gram3 box5125_11_gram4
private theorem box5125_11_gram2_checked : box5125_11_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_11_gram2_run box5125_11_gram2_left_eq box5125_11_gram2_right_eq box5125_11_gram3_checked box5125_11_gram4_checked

private def box5125_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram1_right.bind (run row5125Orientation.signs 8 0x4321427021304210321021a992a591a4a274a1742163a192437291727132324140314021432092a54295a2749154425374a954a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_11_gram7_run0 : Option (Grid 12) := box5125_11_gram7_run0Rows.map Grid.ofRows
private theorem box5125_11_gram7_run0_eq : (box5125_11_gram1_right.bind (run row5125Orientation.signs 8 0x4321427021304210321021a992a591a4a274a1742163a192437291727132324140314021432092a54295a2749154425374a954a9a4b854b7ba75b7a9b4a9)) = box5125_11_gram7_run0 := by decide +kernel

private def box5125_11_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram7_run0.bind (run row5125Orientation.signs 8 0x4321427021304210321021a992a591a4a274a1742163a192437291727132324140314021432092a54295a2749154))).map Grid.toRows)
private def box5125_11_gram7_run8 : Option (Grid 12) := box5125_11_gram7_run8Rows.map Grid.ofRows
private theorem box5125_11_gram7_run8_eq : (box5125_11_gram7_run0.bind (run row5125Orientation.signs 8 0x4321427021304210321021a992a591a4a274a1742163a192437291727132324140314021432092a54295a2749154)) = box5125_11_gram7_run8 := by decide +kernel

private def box5125_11_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram7_run8.bind (run row5125Orientation.signs 8 0x4321427021304210321021a992a591a4a274a1742163a192437291727132))).map Grid.toRows)
private def box5125_11_gram7_run16 : Option (Grid 12) := box5125_11_gram7_run16Rows.map Grid.ofRows
private theorem box5125_11_gram7_run16_eq : (box5125_11_gram7_run8.bind (run row5125Orientation.signs 8 0x4321427021304210321021a992a591a4a274a1742163a192437291727132)) = box5125_11_gram7_run16 := by decide +kernel

private def box5125_11_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram7_run16.bind (run row5125Orientation.signs 7 0x4321427021304210321021a992a5))).map Grid.toRows)
private def box5125_11_gram7_run24 : Option (Grid 12) := box5125_11_gram7_run24Rows.map Grid.ofRows
private theorem box5125_11_gram7_run24_eq : (box5125_11_gram7_run16.bind (run row5125Orientation.signs 7 0x4321427021304210321021a992a5)) = box5125_11_gram7_run24 := by decide +kernel

private theorem box5125_11_gram7_run : box5125_11_gram1_right.bind (run row5125Orientation.signs 31 0x4321427021304210321021a992a591a4a274a1742163a192437291727132324140314021432092a54295a2749154425374a954a9a4b854b7ba75b7a9b4a9) = box5125_11_gram7_run24 :=
  run_from_eq row5125Orientation.signs 8 23 0x4321427021304210321021a992a591a4a274a1742163a192437291727132324140314021432092a54295a2749154425374a954a9a4b854b7ba75b7a9b4a9 box5125_11_gram7_run0_eq (run_from_eq row5125Orientation.signs 8 15 0x4321427021304210321021a992a591a4a274a1742163a192437291727132324140314021432092a54295a2749154 box5125_11_gram7_run8_eq (run_from_eq row5125Orientation.signs 8 7 0x4321427021304210321021a992a591a4a274a1742163a192437291727132 box5125_11_gram7_run16_eq (box5125_11_gram7_run24_eq)))

def box5125_11_gram7 : Tree 12 := .close 31 0x4321427021304210321021a992a591a4a274a1742163a192437291727132324140314021432092a54295a2749154425374a954a9a4b854b7ba75b7a9b4a9
private theorem box5125_11_gram7_checked : box5125_11_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_11_gram7_run (by decide +kernel)

def box5125_11_gram1 : Tree 12 := .split 20 0x2130421032109321213032103261213032103261213032109261326121303210a695326121303210 10 11 (94509924086677) box5125_11_gram2 box5125_11_gram7
private theorem box5125_11_gram1_checked : box5125_11_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_11_gram1_run box5125_11_gram1_left_eq box5125_11_gram1_right_eq box5125_11_gram2_checked box5125_11_gram7_checked

private def box5125_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram0_right.bind (run row5125Orientation.signs 8 0x4210603221303210213032103261762121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5125_11_gram8_run0 : Option (Grid 12) := box5125_11_gram8_run0Rows.map Grid.ofRows
private theorem box5125_11_gram8_run0_eq : (box5125_11_gram0_right.bind (run row5125Orientation.signs 8 0x4210603221303210213032103261762121303210326121303210326121303210326121303210)) = box5125_11_gram8_run0 := by decide +kernel

private def box5125_11_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram8_run0.bind (run row5125Orientation.signs 8 0x42106032213032102130321032617621213032103261))).map Grid.toRows)
private def box5125_11_gram8_run8 : Option (Grid 12) := box5125_11_gram8_run8Rows.map Grid.ofRows
private theorem box5125_11_gram8_run8_eq : (box5125_11_gram8_run0.bind (run row5125Orientation.signs 8 0x42106032213032102130321032617621213032103261)) = box5125_11_gram8_run8 := by decide +kernel

private def box5125_11_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram8_run8.bind (run row5125Orientation.signs 3 0x421060322130))).map Grid.toRows)
private def box5125_11_gram8_run16 : Option (Grid 12) := box5125_11_gram8_run16Rows.map Grid.ofRows
private theorem box5125_11_gram8_run16_eq : (box5125_11_gram8_run8.bind (run row5125Orientation.signs 3 0x421060322130)) = box5125_11_gram8_run16 := by decide +kernel

private theorem box5125_11_gram8_run : box5125_11_gram0_right.bind (run row5125Orientation.signs 19 0x4210603221303210213032103261762121303210326121303210326121303210326121303210) = box5125_11_gram8_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0x4210603221303210213032103261762121303210326121303210326121303210326121303210 box5125_11_gram8_run0_eq (run_from_eq row5125Orientation.signs 8 3 0x42106032213032102130321032617621213032103261 box5125_11_gram8_run8_eq (box5125_11_gram8_run16_eq))

private def box5125_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram8_run16 0 0 10 11 (94509924086677) false).map Grid.toRows)
private def box5125_11_gram8_left : Option (Grid 12) := box5125_11_gram8_leftRows.map Grid.ofRows
private theorem box5125_11_gram8_left_eq : splitChild? row5125Orientation.signs box5125_11_gram8_run16 0 0 10 11 (94509924086677) false = box5125_11_gram8_left := by decide +kernel

private def box5125_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram8_run16 0 0 10 11 (94509924086677) true).map Grid.toRows)
private def box5125_11_gram8_right : Option (Grid 12) := box5125_11_gram8_rightRows.map Grid.ofRows
private theorem box5125_11_gram8_right_eq : splitChild? row5125Orientation.signs box5125_11_gram8_run16 0 0 10 11 (94509924086677) true = box5125_11_gram8_right := by decide +kernel

private def box5125_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_11_gram9_run0 : Option (Grid 12) := box5125_11_gram9_run0Rows.map Grid.ofRows
private theorem box5125_11_gram9_run0_eq : (box5125_11_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_11_gram9_run0 := by decide +kernel

private theorem box5125_11_gram9_run : box5125_11_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_11_gram9_run0 :=
  box5125_11_gram9_run0_eq

private def box5125_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram9_run0 0 0 6 9 (-71177256309251) false).map Grid.toRows)
private def box5125_11_gram9_left : Option (Grid 12) := box5125_11_gram9_leftRows.map Grid.ofRows
private theorem box5125_11_gram9_left_eq : splitChild? row5125Orientation.signs box5125_11_gram9_run0 0 0 6 9 (-71177256309251) false = box5125_11_gram9_left := by decide +kernel

private def box5125_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram9_run0 0 0 6 9 (-71177256309251) true).map Grid.toRows)
private def box5125_11_gram9_right : Option (Grid 12) := box5125_11_gram9_rightRows.map Grid.ofRows
private theorem box5125_11_gram9_right_eq : splitChild? row5125Orientation.signs box5125_11_gram9_run0 0 0 6 9 (-71177256309251) true = box5125_11_gram9_right := by decide +kernel

private def box5125_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695))).map Grid.toRows)
private def box5125_11_gram10_run0 : Option (Grid 12) := box5125_11_gram10_run0Rows.map Grid.ofRows
private theorem box5125_11_gram10_run0_eq : (box5125_11_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695)) = box5125_11_gram10_run0 := by decide +kernel

private theorem box5125_11_gram10_run : box5125_11_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695) = box5125_11_gram10_run0 :=
  box5125_11_gram10_run0_eq

private def box5125_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram10_run0 0 0 10 11 (60002947245887) false).map Grid.toRows)
private def box5125_11_gram10_left : Option (Grid 12) := box5125_11_gram10_leftRows.map Grid.ofRows
private theorem box5125_11_gram10_left_eq : splitChild? row5125Orientation.signs box5125_11_gram10_run0 0 0 10 11 (60002947245887) false = box5125_11_gram10_left := by decide +kernel

private def box5125_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram10_run0 0 0 10 11 (60002947245887) true).map Grid.toRows)
private def box5125_11_gram10_right : Option (Grid 12) := box5125_11_gram10_rightRows.map Grid.ofRows
private theorem box5125_11_gram10_right_eq : splitChild? row5125Orientation.signs box5125_11_gram10_run0 0 0 10 11 (60002947245887) true = box5125_11_gram10_right := by decide +kernel

private def box5125_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram10_left.bind (run row5125Orientation.signs 8 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7a1b651b6b1a6b396a396b165b194519464b965a954a993a7a48791a6a396a19691746473b17396baa6b9a4b974b993b7a697b487b37687ba76b9b7a9b5a9b7a5))).map Grid.toRows)
private def box5125_11_gram11_run0 : Option (Grid 12) := box5125_11_gram11_run0Rows.map Grid.ofRows
private theorem box5125_11_gram11_run0_eq : (box5125_11_gram10_left.bind (run row5125Orientation.signs 8 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7a1b651b6b1a6b396a396b165b194519464b965a954a993a7a48791a6a396a19691746473b17396baa6b9a4b974b993b7a697b487b37687ba76b9b7a9b5a9b7a5)) = box5125_11_gram11_run0 := by decide +kernel

private def box5125_11_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram11_run0.bind (run row5125Orientation.signs 8 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7a1b651b6b1a6b396a396b165b194519464b965a954a993a7a48791a6a396a19691746473b17396baa6b9a4b974b993b7))).map Grid.toRows)
private def box5125_11_gram11_run8 : Option (Grid 12) := box5125_11_gram11_run8Rows.map Grid.ofRows
private theorem box5125_11_gram11_run8_eq : (box5125_11_gram11_run0.bind (run row5125Orientation.signs 8 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7a1b651b6b1a6b396a396b165b194519464b965a954a993a7a48791a6a396a19691746473b17396baa6b9a4b974b993b7)) = box5125_11_gram11_run8 := by decide +kernel

private def box5125_11_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram11_run8.bind (run row5125Orientation.signs 8 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7a1b651b6b1a6b396a396b165b194519464b965a954a993a7a48791a6a396a196))).map Grid.toRows)
private def box5125_11_gram11_run16 : Option (Grid 12) := box5125_11_gram11_run16Rows.map Grid.ofRows
private theorem box5125_11_gram11_run16_eq : (box5125_11_gram11_run8.bind (run row5125Orientation.signs 8 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7a1b651b6b1a6b396a396b165b194519464b965a954a993a7a48791a6a396a196)) = box5125_11_gram11_run16 := by decide +kernel

private def box5125_11_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram11_run16.bind (run row5125Orientation.signs 8 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7a1b651b6b1a6b396a396b165b1945194))).map Grid.toRows)
private def box5125_11_gram11_run24 : Option (Grid 12) := box5125_11_gram11_run24Rows.map Grid.ofRows
private theorem box5125_11_gram11_run24_eq : (box5125_11_gram11_run16.bind (run row5125Orientation.signs 8 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7a1b651b6b1a6b396a396b165b1945194)) = box5125_11_gram11_run24 := by decide +kernel

private def box5125_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram11_run24.bind (run row5125Orientation.signs 8 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7))).map Grid.toRows)
private def box5125_11_gram11_run32 : Option (Grid 12) := box5125_11_gram11_run32Rows.map Grid.ofRows
private theorem box5125_11_gram11_run32_eq : (box5125_11_gram11_run24.bind (run row5125Orientation.signs 8 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7)) = box5125_11_gram11_run32 := by decide +kernel

private def box5125_11_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram11_run32.bind (run row5125Orientation.signs 8 0x109791b6b1a691a661b571a4b194a174))).map Grid.toRows)
private def box5125_11_gram11_run40 : Option (Grid 12) := box5125_11_gram11_run40Rows.map Grid.ofRows
private theorem box5125_11_gram11_run40_eq : (box5125_11_gram11_run32.bind (run row5125Orientation.signs 8 0x109791b6b1a691a661b571a4b194a174)) = box5125_11_gram11_run40 := by decide +kernel

private theorem box5125_11_gram11_run : box5125_11_gram10_left.bind (run row5125Orientation.signs 48 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7a1b651b6b1a6b396a396b165b194519464b965a954a993a7a48791a6a396a19691746473b17396baa6b9a4b974b993b7a697b487b37687ba76b9b7a9b5a9b7a5) = box5125_11_gram11_run40 :=
  run_from_eq row5125Orientation.signs 8 40 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7a1b651b6b1a6b396a396b165b194519464b965a954a993a7a48791a6a396a19691746473b17396baa6b9a4b974b993b7a697b487b37687ba76b9b7a9b5a9b7a5 box5125_11_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 32 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7a1b651b6b1a6b396a396b165b194519464b965a954a993a7a48791a6a396a19691746473b17396baa6b9a4b974b993b7 box5125_11_gram11_run8_eq (run_from_eq row5125Orientation.signs 8 24 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7a1b651b6b1a6b396a396b165b194519464b965a954a993a7a48791a6a396a196 box5125_11_gram11_run16_eq (run_from_eq row5125Orientation.signs 8 16 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7a1b651b6b1a6b396a396b165b1945194 box5125_11_gram11_run24_eq (run_from_eq row5125Orientation.signs 8 8 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7 box5125_11_gram11_run32_eq (box5125_11_gram11_run40_eq)))))

def box5125_11_gram11 : Tree 12 := .close 48 0x109791b6b1a691a661b571a4b194a174a16491547143a461546151ba43b993a7a1b651b6b1a6b396a396b165b194519464b965a954a993a7a48791a6a396a19691746473b17396baa6b9a4b974b993b7a697b487b37687ba76b9b7a9b5a9b7a5
private theorem box5125_11_gram11_checked : box5125_11_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box5125_11_gram11_run (by decide +kernel)

private def box5125_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram10_right.bind (run row5125Orientation.signs 2 0xb7a9b4a9))).map Grid.toRows)
private def box5125_11_gram12_run0 : Option (Grid 12) := box5125_11_gram12_run0Rows.map Grid.ofRows
private theorem box5125_11_gram12_run0_eq : (box5125_11_gram10_right.bind (run row5125Orientation.signs 2 0xb7a9b4a9)) = box5125_11_gram12_run0 := by decide +kernel

private theorem box5125_11_gram12_run : box5125_11_gram10_right.bind (run row5125Orientation.signs 2 0xb7a9b4a9) = box5125_11_gram12_run0 :=
  box5125_11_gram12_run0_eq

private def box5125_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram12_run0 0 0 6 9 (-94017899261327) false).map Grid.toRows)
private def box5125_11_gram12_left : Option (Grid 12) := box5125_11_gram12_leftRows.map Grid.ofRows
private theorem box5125_11_gram12_left_eq : splitChild? row5125Orientation.signs box5125_11_gram12_run0 0 0 6 9 (-94017899261327) false = box5125_11_gram12_left := by decide +kernel

private def box5125_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram12_run0 0 0 6 9 (-94017899261327) true).map Grid.toRows)
private def box5125_11_gram12_right : Option (Grid 12) := box5125_11_gram12_rightRows.map Grid.ofRows
private theorem box5125_11_gram12_right_eq : splitChild? row5125Orientation.signs box5125_11_gram12_run0 0 0 6 9 (-94017899261327) true = box5125_11_gram12_right := by decide +kernel

private def box5125_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram12_left.bind (run row5125Orientation.signs 8 0x42616421427064306420431042104072403143b993a7b396a396429692a5b365a26565a993a7a39693767063a6b976b964b976a9a695))).map Grid.toRows)
private def box5125_11_gram13_run0 : Option (Grid 12) := box5125_11_gram13_run0Rows.map Grid.ofRows
private theorem box5125_11_gram13_run0_eq : (box5125_11_gram12_left.bind (run row5125Orientation.signs 8 0x42616421427064306420431042104072403143b993a7b396a396429692a5b365a26565a993a7a39693767063a6b976b964b976a9a695)) = box5125_11_gram13_run0 := by decide +kernel

private def box5125_11_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram13_run0.bind (run row5125Orientation.signs 8 0x42616421427064306420431042104072403143b993a7b396a396429692a5b365a26565a993a7))).map Grid.toRows)
private def box5125_11_gram13_run8 : Option (Grid 12) := box5125_11_gram13_run8Rows.map Grid.ofRows
private theorem box5125_11_gram13_run8_eq : (box5125_11_gram13_run0.bind (run row5125Orientation.signs 8 0x42616421427064306420431042104072403143b993a7b396a396429692a5b365a26565a993a7)) = box5125_11_gram13_run8 := by decide +kernel

private def box5125_11_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram13_run8.bind (run row5125Orientation.signs 8 0x42616421427064306420431042104072403143b993a7))).map Grid.toRows)
private def box5125_11_gram13_run16 : Option (Grid 12) := box5125_11_gram13_run16Rows.map Grid.ofRows
private theorem box5125_11_gram13_run16_eq : (box5125_11_gram13_run8.bind (run row5125Orientation.signs 8 0x42616421427064306420431042104072403143b993a7)) = box5125_11_gram13_run16 := by decide +kernel

private def box5125_11_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram13_run16.bind (run row5125Orientation.signs 3 0x426164214270))).map Grid.toRows)
private def box5125_11_gram13_run24 : Option (Grid 12) := box5125_11_gram13_run24Rows.map Grid.ofRows
private theorem box5125_11_gram13_run24_eq : (box5125_11_gram13_run16.bind (run row5125Orientation.signs 3 0x426164214270)) = box5125_11_gram13_run24 := by decide +kernel

private theorem box5125_11_gram13_run : box5125_11_gram12_left.bind (run row5125Orientation.signs 27 0x42616421427064306420431042104072403143b993a7b396a396429692a5b365a26565a993a7a39693767063a6b976b964b976a9a695) = box5125_11_gram13_run24 :=
  run_from_eq row5125Orientation.signs 8 19 0x42616421427064306420431042104072403143b993a7b396a396429692a5b365a26565a993a7a39693767063a6b976b964b976a9a695 box5125_11_gram13_run0_eq (run_from_eq row5125Orientation.signs 8 11 0x42616421427064306420431042104072403143b993a7b396a396429692a5b365a26565a993a7 box5125_11_gram13_run8_eq (run_from_eq row5125Orientation.signs 8 3 0x42616421427064306420431042104072403143b993a7 box5125_11_gram13_run16_eq (box5125_11_gram13_run24_eq)))

def box5125_11_gram13 : Tree 12 := .close 27 0x42616421427064306420431042104072403143b993a7b396a396429692a5b365a26565a993a7a39693767063a6b976b964b976a9a695
private theorem box5125_11_gram13_checked : box5125_11_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box5125_11_gram13_run (by decide +kernel)

private def box5125_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram12_right.bind (run row5125Orientation.signs 8 0xb173b39693b7b3967163a6b976b993b7))).map Grid.toRows)
private def box5125_11_gram14_run0 : Option (Grid 12) := box5125_11_gram14_run0Rows.map Grid.ofRows
private theorem box5125_11_gram14_run0_eq : (box5125_11_gram12_right.bind (run row5125Orientation.signs 8 0xb173b39693b7b3967163a6b976b993b7)) = box5125_11_gram14_run0 := by decide +kernel

private theorem box5125_11_gram14_run : box5125_11_gram12_right.bind (run row5125Orientation.signs 8 0xb173b39693b7b3967163a6b976b993b7) = box5125_11_gram14_run0 :=
  box5125_11_gram14_run0_eq

private def box5125_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram14_run0 0 0 10 11 (77256435666282) false).map Grid.toRows)
private def box5125_11_gram14_left : Option (Grid 12) := box5125_11_gram14_leftRows.map Grid.ofRows
private theorem box5125_11_gram14_left_eq : splitChild? row5125Orientation.signs box5125_11_gram14_run0 0 0 10 11 (77256435666282) false = box5125_11_gram14_left := by decide +kernel

private def box5125_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram14_run0 0 0 10 11 (77256435666282) true).map Grid.toRows)
private def box5125_11_gram14_right : Option (Grid 12) := box5125_11_gram14_rightRows.map Grid.ofRows
private theorem box5125_11_gram14_right_eq : splitChild? row5125Orientation.signs box5125_11_gram14_run0 0 0 10 11 (77256435666282) true = box5125_11_gram14_right := by decide +kernel

private def box5125_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram14_left.bind (run row5125Orientation.signs 8 0x81658194519498ba65a9548791a6987587ba86ba85baa6b974b9b7a9b5a9))).map Grid.toRows)
private def box5125_11_gram15_run0 : Option (Grid 12) := box5125_11_gram15_run0Rows.map Grid.ofRows
private theorem box5125_11_gram15_run0_eq : (box5125_11_gram14_left.bind (run row5125Orientation.signs 8 0x81658194519498ba65a9548791a6987587ba86ba85baa6b974b9b7a9b5a9)) = box5125_11_gram15_run0 := by decide +kernel

private def box5125_11_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram15_run0.bind (run row5125Orientation.signs 7 0x81658194519498ba65a9548791a6))).map Grid.toRows)
private def box5125_11_gram15_run8 : Option (Grid 12) := box5125_11_gram15_run8Rows.map Grid.ofRows
private theorem box5125_11_gram15_run8_eq : (box5125_11_gram15_run0.bind (run row5125Orientation.signs 7 0x81658194519498ba65a9548791a6)) = box5125_11_gram15_run8 := by decide +kernel

private theorem box5125_11_gram15_run : box5125_11_gram14_left.bind (run row5125Orientation.signs 15 0x81658194519498ba65a9548791a6987587ba86ba85baa6b974b9b7a9b5a9) = box5125_11_gram15_run8 :=
  run_from_eq row5125Orientation.signs 8 7 0x81658194519498ba65a9548791a6987587ba86ba85baa6b974b9b7a9b5a9 box5125_11_gram15_run0_eq (box5125_11_gram15_run8_eq)

def box5125_11_gram15 : Tree 12 := .close 15 0x81658194519498ba65a9548791a6987587ba86ba85baa6b974b9b7a9b5a9
private theorem box5125_11_gram15_checked : box5125_11_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box5125_11_gram15_run (by decide +kernel)

private def box5125_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram14_right.bind (run row5125Orientation.signs 8 0xa1b8b1a8b196a196819661b581945194b1849184a174516498ba64b9b4a954a9a4b854b88196b17686b598759174716398ba87ba85ba76b974b9b7a9b5a965a9b4a9a4b8))).map Grid.toRows)
private def box5125_11_gram16_run0 : Option (Grid 12) := box5125_11_gram16_run0Rows.map Grid.ofRows
private theorem box5125_11_gram16_run0_eq : (box5125_11_gram14_right.bind (run row5125Orientation.signs 8 0xa1b8b1a8b196a196819661b581945194b1849184a174516498ba64b9b4a954a9a4b854b88196b17686b598759174716398ba87ba85ba76b974b9b7a9b5a965a9b4a9a4b8)) = box5125_11_gram16_run0 := by decide +kernel

private def box5125_11_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram16_run0.bind (run row5125Orientation.signs 8 0xa1b8b1a8b196a196819661b581945194b1849184a174516498ba64b9b4a954a9a4b854b88196b17686b598759174716398ba87ba))).map Grid.toRows)
private def box5125_11_gram16_run8 : Option (Grid 12) := box5125_11_gram16_run8Rows.map Grid.ofRows
private theorem box5125_11_gram16_run8_eq : (box5125_11_gram16_run0.bind (run row5125Orientation.signs 8 0xa1b8b1a8b196a196819661b581945194b1849184a174516498ba64b9b4a954a9a4b854b88196b17686b598759174716398ba87ba)) = box5125_11_gram16_run8 := by decide +kernel

private def box5125_11_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram16_run8.bind (run row5125Orientation.signs 8 0xa1b8b1a8b196a196819661b581945194b1849184a174516498ba64b9b4a954a9a4b854b8))).map Grid.toRows)
private def box5125_11_gram16_run16 : Option (Grid 12) := box5125_11_gram16_run16Rows.map Grid.ofRows
private theorem box5125_11_gram16_run16_eq : (box5125_11_gram16_run8.bind (run row5125Orientation.signs 8 0xa1b8b1a8b196a196819661b581945194b1849184a174516498ba64b9b4a954a9a4b854b8)) = box5125_11_gram16_run16 := by decide +kernel

private def box5125_11_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram16_run16.bind (run row5125Orientation.signs 8 0xa1b8b1a8b196a196819661b581945194b1849184))).map Grid.toRows)
private def box5125_11_gram16_run24 : Option (Grid 12) := box5125_11_gram16_run24Rows.map Grid.ofRows
private theorem box5125_11_gram16_run24_eq : (box5125_11_gram16_run16.bind (run row5125Orientation.signs 8 0xa1b8b1a8b196a196819661b581945194b1849184)) = box5125_11_gram16_run24 := by decide +kernel

private def box5125_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram16_run24.bind (run row5125Orientation.signs 2 0xa1b8b1a8))).map Grid.toRows)
private def box5125_11_gram16_run32 : Option (Grid 12) := box5125_11_gram16_run32Rows.map Grid.ofRows
private theorem box5125_11_gram16_run32_eq : (box5125_11_gram16_run24.bind (run row5125Orientation.signs 2 0xa1b8b1a8)) = box5125_11_gram16_run32 := by decide +kernel

private theorem box5125_11_gram16_run : box5125_11_gram14_right.bind (run row5125Orientation.signs 34 0xa1b8b1a8b196a196819661b581945194b1849184a174516498ba64b9b4a954a9a4b854b88196b17686b598759174716398ba87ba85ba76b974b9b7a9b5a965a9b4a9a4b8) = box5125_11_gram16_run32 :=
  run_from_eq row5125Orientation.signs 8 26 0xa1b8b1a8b196a196819661b581945194b1849184a174516498ba64b9b4a954a9a4b854b88196b17686b598759174716398ba87ba85ba76b974b9b7a9b5a965a9b4a9a4b8 box5125_11_gram16_run0_eq (run_from_eq row5125Orientation.signs 8 18 0xa1b8b1a8b196a196819661b581945194b1849184a174516498ba64b9b4a954a9a4b854b88196b17686b598759174716398ba87ba box5125_11_gram16_run8_eq (run_from_eq row5125Orientation.signs 8 10 0xa1b8b1a8b196a196819661b581945194b1849184a174516498ba64b9b4a954a9a4b854b8 box5125_11_gram16_run16_eq (run_from_eq row5125Orientation.signs 8 2 0xa1b8b1a8b196a196819661b581945194b1849184 box5125_11_gram16_run24_eq (box5125_11_gram16_run32_eq))))

def box5125_11_gram16 : Tree 12 := .close 34 0xa1b8b1a8b196a196819661b581945194b1849184a174516498ba64b9b4a954a9a4b854b88196b17686b598759174716398ba87ba85ba76b974b9b7a9b5a965a9b4a9a4b8
private theorem box5125_11_gram16_checked : box5125_11_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box5125_11_gram16_run (by decide +kernel)

def box5125_11_gram14 : Tree 12 := .split 8 0xb173b39693b7b3967163a6b976b993b7 10 11 (77256435666282) box5125_11_gram15 box5125_11_gram16
private theorem box5125_11_gram14_checked : box5125_11_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box5125_11_gram14_run box5125_11_gram14_left_eq box5125_11_gram14_right_eq box5125_11_gram15_checked box5125_11_gram16_checked

def box5125_11_gram12 : Tree 12 := .split 2 0xb7a9b4a9 6 9 (-94017899261327) box5125_11_gram13 box5125_11_gram14
private theorem box5125_11_gram12_checked : box5125_11_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box5125_11_gram12_run box5125_11_gram12_left_eq box5125_11_gram12_right_eq box5125_11_gram13_checked box5125_11_gram14_checked

def box5125_11_gram10 : Tree 12 := .split 2 0xa697a695 10 11 (60002947245887) box5125_11_gram11 box5125_11_gram12
private theorem box5125_11_gram10_checked : box5125_11_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_11_gram10_run box5125_11_gram10_left_eq box5125_11_gram10_right_eq box5125_11_gram11_checked box5125_11_gram12_checked

private def box5125_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram9_right.bind (run row5125Orientation.signs 4 0xa196a6b9a6979163))).map Grid.toRows)
private def box5125_11_gram17_run0 : Option (Grid 12) := box5125_11_gram17_run0Rows.map Grid.ofRows
private theorem box5125_11_gram17_run0_eq : (box5125_11_gram9_right.bind (run row5125Orientation.signs 4 0xa196a6b9a6979163)) = box5125_11_gram17_run0 := by decide +kernel

private theorem box5125_11_gram17_run : box5125_11_gram9_right.bind (run row5125Orientation.signs 4 0xa196a6b9a6979163) = box5125_11_gram17_run0 :=
  box5125_11_gram17_run0_eq

private def box5125_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram17_run0 0 0 10 11 (60002947245887) false).map Grid.toRows)
private def box5125_11_gram17_left : Option (Grid 12) := box5125_11_gram17_leftRows.map Grid.ofRows
private theorem box5125_11_gram17_left_eq : splitChild? row5125Orientation.signs box5125_11_gram17_run0 0 0 10 11 (60002947245887) false = box5125_11_gram17_left := by decide +kernel

private def box5125_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram17_run0 0 0 10 11 (60002947245887) true).map Grid.toRows)
private def box5125_11_gram17_right : Option (Grid 12) := box5125_11_gram17_rightRows.map Grid.ofRows
private theorem box5125_11_gram17_right_eq : splitChild? row5125Orientation.signs box5125_11_gram17_run0 0 0 10 11 (60002947245887) true = box5125_11_gram17_right := by decide +kernel

private def box5125_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram17_left.bind (run row5125Orientation.signs 7 0x74b993b7b48782b5b7a9b5a9b7a5))).map Grid.toRows)
private def box5125_11_gram18_run0 : Option (Grid 12) := box5125_11_gram18_run0Rows.map Grid.ofRows
private theorem box5125_11_gram18_run0_eq : (box5125_11_gram17_left.bind (run row5125Orientation.signs 7 0x74b993b7b48782b5b7a9b5a9b7a5)) = box5125_11_gram18_run0 := by decide +kernel

private theorem box5125_11_gram18_run : box5125_11_gram17_left.bind (run row5125Orientation.signs 7 0x74b993b7b48782b5b7a9b5a9b7a5) = box5125_11_gram18_run0 :=
  box5125_11_gram18_run0_eq

private def box5125_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram18_run0 0 0 6 9 (-48336613357175) false).map Grid.toRows)
private def box5125_11_gram18_left : Option (Grid 12) := box5125_11_gram18_leftRows.map Grid.ofRows
private theorem box5125_11_gram18_left_eq : splitChild? row5125Orientation.signs box5125_11_gram18_run0 0 0 6 9 (-48336613357175) false = box5125_11_gram18_left := by decide +kernel

private def box5125_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram18_run0 0 0 6 9 (-48336613357175) true).map Grid.toRows)
private def box5125_11_gram18_right : Option (Grid 12) := box5125_11_gram18_rightRows.map Grid.ofRows
private theorem box5125_11_gram18_right_eq : splitChild? row5125Orientation.signs box5125_11_gram18_run0 0 0 6 9 (-48336613357175) true = box5125_11_gram18_right := by decide +kernel

private def box5125_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram18_left.bind (run row5125Orientation.signs 8 0xb176b173b39693a791a6a3967163a6b976b964b993b7b396))).map Grid.toRows)
private def box5125_11_gram19_run0 : Option (Grid 12) := box5125_11_gram19_run0Rows.map Grid.ofRows
private theorem box5125_11_gram19_run0_eq : (box5125_11_gram18_left.bind (run row5125Orientation.signs 8 0xb176b173b39693a791a6a3967163a6b976b964b993b7b396)) = box5125_11_gram19_run0 := by decide +kernel

private def box5125_11_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram19_run0.bind (run row5125Orientation.signs 4 0xb176b173b39693a7))).map Grid.toRows)
private def box5125_11_gram19_run8 : Option (Grid 12) := box5125_11_gram19_run8Rows.map Grid.ofRows
private theorem box5125_11_gram19_run8_eq : (box5125_11_gram19_run0.bind (run row5125Orientation.signs 4 0xb176b173b39693a7)) = box5125_11_gram19_run8 := by decide +kernel

private theorem box5125_11_gram19_run : box5125_11_gram18_left.bind (run row5125Orientation.signs 12 0xb176b173b39693a791a6a3967163a6b976b964b993b7b396) = box5125_11_gram19_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0xb176b173b39693a791a6a3967163a6b976b964b993b7b396 box5125_11_gram19_run0_eq (box5125_11_gram19_run8_eq)

private def box5125_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram19_run8 0 0 10 11 (42749458825492) false).map Grid.toRows)
private def box5125_11_gram19_left : Option (Grid 12) := box5125_11_gram19_leftRows.map Grid.ofRows
private theorem box5125_11_gram19_left_eq : splitChild? row5125Orientation.signs box5125_11_gram19_run8 0 0 10 11 (42749458825492) false = box5125_11_gram19_left := by decide +kernel

private def box5125_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram19_run8 0 0 10 11 (42749458825492) true).map Grid.toRows)
private def box5125_11_gram19_right : Option (Grid 12) := box5125_11_gram19_rightRows.map Grid.ofRows
private theorem box5125_11_gram19_right_eq : splitChild? row5125Orientation.signs box5125_11_gram19_run8 0 0 10 11 (42749458825492) true = box5125_11_gram19_right := by decide +kernel

private def box5125_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram19_left.bind (run row5125Orientation.signs 8 0x742042baa4b974b9b4a9b4a8a2b5a461b261a487a1b6b1a6b265b184817470638172827187ba65baa6b976b9b7a9b5a9))).map Grid.toRows)
private def box5125_11_gram20_run0 : Option (Grid 12) := box5125_11_gram20_run0Rows.map Grid.ofRows
private theorem box5125_11_gram20_run0_eq : (box5125_11_gram19_left.bind (run row5125Orientation.signs 8 0x742042baa4b974b9b4a9b4a8a2b5a461b261a487a1b6b1a6b265b184817470638172827187ba65baa6b976b9b7a9b5a9)) = box5125_11_gram20_run0 := by decide +kernel

private def box5125_11_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram20_run0.bind (run row5125Orientation.signs 8 0x742042baa4b974b9b4a9b4a8a2b5a461b261a487a1b6b1a6b265b18481747063))).map Grid.toRows)
private def box5125_11_gram20_run8 : Option (Grid 12) := box5125_11_gram20_run8Rows.map Grid.ofRows
private theorem box5125_11_gram20_run8_eq : (box5125_11_gram20_run0.bind (run row5125Orientation.signs 8 0x742042baa4b974b9b4a9b4a8a2b5a461b261a487a1b6b1a6b265b18481747063)) = box5125_11_gram20_run8 := by decide +kernel

private def box5125_11_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram20_run8.bind (run row5125Orientation.signs 8 0x742042baa4b974b9b4a9b4a8a2b5a461))).map Grid.toRows)
private def box5125_11_gram20_run16 : Option (Grid 12) := box5125_11_gram20_run16Rows.map Grid.ofRows
private theorem box5125_11_gram20_run16_eq : (box5125_11_gram20_run8.bind (run row5125Orientation.signs 8 0x742042baa4b974b9b4a9b4a8a2b5a461)) = box5125_11_gram20_run16 := by decide +kernel

private theorem box5125_11_gram20_run : box5125_11_gram19_left.bind (run row5125Orientation.signs 24 0x742042baa4b974b9b4a9b4a8a2b5a461b261a487a1b6b1a6b265b184817470638172827187ba65baa6b976b9b7a9b5a9) = box5125_11_gram20_run16 :=
  run_from_eq row5125Orientation.signs 8 16 0x742042baa4b974b9b4a9b4a8a2b5a461b261a487a1b6b1a6b265b184817470638172827187ba65baa6b976b9b7a9b5a9 box5125_11_gram20_run0_eq (run_from_eq row5125Orientation.signs 8 8 0x742042baa4b974b9b4a9b4a8a2b5a461b261a487a1b6b1a6b265b18481747063 box5125_11_gram20_run8_eq (box5125_11_gram20_run16_eq))

def box5125_11_gram20 : Tree 12 := .close 24 0x742042baa4b974b9b4a9b4a8a2b5a461b261a487a1b6b1a6b265b184817470638172827187ba65baa6b976b9b7a9b5a9
private theorem box5125_11_gram20_checked : box5125_11_gram20.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box5125_11_gram20_run (by decide +kernel)

private def box5125_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram19_right.bind (run row5125Orientation.signs 8 0x91868194918498ba8196987587ba86ba85baa6b9b5a9))).map Grid.toRows)
private def box5125_11_gram21_run0 : Option (Grid 12) := box5125_11_gram21_run0Rows.map Grid.ofRows
private theorem box5125_11_gram21_run0_eq : (box5125_11_gram19_right.bind (run row5125Orientation.signs 8 0x91868194918498ba8196987587ba86ba85baa6b9b5a9)) = box5125_11_gram21_run0 := by decide +kernel

private def box5125_11_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram21_run0.bind (run row5125Orientation.signs 3 0x918681949184))).map Grid.toRows)
private def box5125_11_gram21_run8 : Option (Grid 12) := box5125_11_gram21_run8Rows.map Grid.ofRows
private theorem box5125_11_gram21_run8_eq : (box5125_11_gram21_run0.bind (run row5125Orientation.signs 3 0x918681949184)) = box5125_11_gram21_run8 := by decide +kernel

private theorem box5125_11_gram21_run : box5125_11_gram19_right.bind (run row5125Orientation.signs 11 0x91868194918498ba8196987587ba86ba85baa6b9b5a9) = box5125_11_gram21_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0x91868194918498ba8196987587ba86ba85baa6b9b5a9 box5125_11_gram21_run0_eq (box5125_11_gram21_run8_eq)

def box5125_11_gram21 : Tree 12 := .close 11 0x91868194918498ba8196987587ba86ba85baa6b9b5a9
private theorem box5125_11_gram21_checked : box5125_11_gram21.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box5125_11_gram21_run (by decide +kernel)

def box5125_11_gram19 : Tree 12 := .split 12 0xb176b173b39693a791a6a3967163a6b976b964b993b7b396 10 11 (42749458825492) box5125_11_gram20 box5125_11_gram21
private theorem box5125_11_gram19_checked : box5125_11_gram19.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box5125_11_gram19_run box5125_11_gram19_left_eq box5125_11_gram19_right_eq box5125_11_gram20_checked box5125_11_gram21_checked

private def box5125_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram18_right.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a6956173b15350626052534150316521213065a951a7a697a1757143516243713261762165a951a7617371635163a6b976b965b9b1a9a697b396))).map Grid.toRows)
private def box5125_11_gram22_run0 : Option (Grid 12) := box5125_11_gram22_run0Rows.map Grid.ofRows
private theorem box5125_11_gram22_run0_eq : (box5125_11_gram18_right.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a6956173b15350626052534150316521213065a951a7a697a1757143516243713261762165a951a7617371635163a6b976b965b9b1a9a697b396)) = box5125_11_gram22_run0 := by decide +kernel

private def box5125_11_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram22_run0.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a6956173b15350626052534150316521213065a951a7a697a1757143516243713261762165a951a76173))).map Grid.toRows)
private def box5125_11_gram22_run8 : Option (Grid 12) := box5125_11_gram22_run8Rows.map Grid.ofRows
private theorem box5125_11_gram22_run8_eq : (box5125_11_gram22_run0.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a6956173b15350626052534150316521213065a951a7a697a1757143516243713261762165a951a76173)) = box5125_11_gram22_run8 := by decide +kernel

private def box5125_11_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram22_run8.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a6956173b15350626052534150316521213065a951a7a697a175))).map Grid.toRows)
private def box5125_11_gram22_run16 : Option (Grid 12) := box5125_11_gram22_run16Rows.map Grid.ofRows
private theorem box5125_11_gram22_run16_eq : (box5125_11_gram22_run8.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a6956173b15350626052534150316521213065a951a7a697a175)) = box5125_11_gram22_run16 := by decide +kernel

private def box5125_11_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram22_run16.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a6956173b15350626052))).map Grid.toRows)
private def box5125_11_gram22_run24 : Option (Grid 12) := box5125_11_gram22_run24Rows.map Grid.ofRows
private theorem box5125_11_gram22_run24_eq : (box5125_11_gram22_run16.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a6956173b15350626052)) = box5125_11_gram22_run24 := by decide +kernel

private def box5125_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram22_run24.bind (run row5125Orientation.signs 1 0x6510))).map Grid.toRows)
private def box5125_11_gram22_run32 : Option (Grid 12) := box5125_11_gram22_run32Rows.map Grid.ofRows
private theorem box5125_11_gram22_run32_eq : (box5125_11_gram22_run24.bind (run row5125Orientation.signs 1 0x6510)) = box5125_11_gram22_run32 := by decide +kernel

private theorem box5125_11_gram22_run : box5125_11_gram18_right.bind (run row5125Orientation.signs 33 0x651051ba65a9b1a6a6956173b15350626052534150316521213065a951a7a697a1757143516243713261762165a951a7617371635163a6b976b965b9b1a9a697b396) = box5125_11_gram22_run32 :=
  run_from_eq row5125Orientation.signs 8 25 0x651051ba65a9b1a6a6956173b15350626052534150316521213065a951a7a697a1757143516243713261762165a951a7617371635163a6b976b965b9b1a9a697b396 box5125_11_gram22_run0_eq (run_from_eq row5125Orientation.signs 8 17 0x651051ba65a9b1a6a6956173b15350626052534150316521213065a951a7a697a1757143516243713261762165a951a76173 box5125_11_gram22_run8_eq (run_from_eq row5125Orientation.signs 8 9 0x651051ba65a9b1a6a6956173b15350626052534150316521213065a951a7a697a175 box5125_11_gram22_run16_eq (run_from_eq row5125Orientation.signs 8 1 0x651051ba65a9b1a6a6956173b15350626052 box5125_11_gram22_run24_eq (box5125_11_gram22_run32_eq))))

def box5125_11_gram22 : Tree 12 := .close 33 0x651051ba65a9b1a6a6956173b15350626052534150316521213065a951a7a697a1757143516243713261762165a951a7617371635163a6b976b965b9b1a9a697b396
private theorem box5125_11_gram22_checked : box5125_11_gram22.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box5125_11_gram22_run (by decide +kernel)

def box5125_11_gram18 : Tree 12 := .split 7 0x74b993b7b48782b5b7a9b5a9b7a5 6 9 (-48336613357175) box5125_11_gram19 box5125_11_gram22
private theorem box5125_11_gram18_checked : box5125_11_gram18.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box5125_11_gram18_run box5125_11_gram18_left_eq box5125_11_gram18_right_eq box5125_11_gram19_checked box5125_11_gram22_checked

private def box5125_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram17_right.bind (run row5125Orientation.signs 8 0x6431403143717143437132616173716376b9b7a9b5a9b4a9b1a9))).map Grid.toRows)
private def box5125_11_gram23_run0 : Option (Grid 12) := box5125_11_gram23_run0Rows.map Grid.ofRows
private theorem box5125_11_gram23_run0_eq : (box5125_11_gram17_right.bind (run row5125Orientation.signs 8 0x6431403143717143437132616173716376b9b7a9b5a9b4a9b1a9)) = box5125_11_gram23_run0 := by decide +kernel

private def box5125_11_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram23_run0.bind (run row5125Orientation.signs 5 0x64314031437171434371))).map Grid.toRows)
private def box5125_11_gram23_run8 : Option (Grid 12) := box5125_11_gram23_run8Rows.map Grid.ofRows
private theorem box5125_11_gram23_run8_eq : (box5125_11_gram23_run0.bind (run row5125Orientation.signs 5 0x64314031437171434371)) = box5125_11_gram23_run8 := by decide +kernel

private theorem box5125_11_gram23_run : box5125_11_gram17_right.bind (run row5125Orientation.signs 13 0x6431403143717143437132616173716376b9b7a9b5a9b4a9b1a9) = box5125_11_gram23_run8 :=
  run_from_eq row5125Orientation.signs 8 5 0x6431403143717143437132616173716376b9b7a9b5a9b4a9b1a9 box5125_11_gram23_run0_eq (box5125_11_gram23_run8_eq)

private def box5125_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram23_run8 0 0 6 9 (-48336613357175) false).map Grid.toRows)
private def box5125_11_gram23_left : Option (Grid 12) := box5125_11_gram23_leftRows.map Grid.ofRows
private theorem box5125_11_gram23_left_eq : splitChild? row5125Orientation.signs box5125_11_gram23_run8 0 0 6 9 (-48336613357175) false = box5125_11_gram23_left := by decide +kernel

private def box5125_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram23_run8 0 0 6 9 (-48336613357175) true).map Grid.toRows)
private def box5125_11_gram23_right : Option (Grid 12) := box5125_11_gram23_rightRows.map Grid.ofRows
private theorem box5125_11_gram23_right_eq : splitChild? row5125Orientation.signs box5125_11_gram23_run8 0 0 6 9 (-48336613357175) true = box5125_11_gram23_right := by decide +kernel

private def box5125_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram23_left.bind (run row5125Orientation.signs 8 0x51a7a697a196b176762121303210a697326176212130321064b9916332612130))).map Grid.toRows)
private def box5125_11_gram24_run0 : Option (Grid 12) := box5125_11_gram24_run0Rows.map Grid.ofRows
private theorem box5125_11_gram24_run0_eq : (box5125_11_gram23_left.bind (run row5125Orientation.signs 8 0x51a7a697a196b176762121303210a697326176212130321064b9916332612130)) = box5125_11_gram24_run0 := by decide +kernel

private def box5125_11_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram24_run0.bind (run row5125Orientation.signs 8 0x51a7a697a196b176762121303210a697))).map Grid.toRows)
private def box5125_11_gram24_run8 : Option (Grid 12) := box5125_11_gram24_run8Rows.map Grid.ofRows
private theorem box5125_11_gram24_run8_eq : (box5125_11_gram24_run0.bind (run row5125Orientation.signs 8 0x51a7a697a196b176762121303210a697)) = box5125_11_gram24_run8 := by decide +kernel

private theorem box5125_11_gram24_run : box5125_11_gram23_left.bind (run row5125Orientation.signs 16 0x51a7a697a196b176762121303210a697326176212130321064b9916332612130) = box5125_11_gram24_run8 :=
  run_from_eq row5125Orientation.signs 8 8 0x51a7a697a196b176762121303210a697326176212130321064b9916332612130 box5125_11_gram24_run0_eq (box5125_11_gram24_run8_eq)

private def box5125_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram24_run8 0 0 10 11 (77256435666282) false).map Grid.toRows)
private def box5125_11_gram24_left : Option (Grid 12) := box5125_11_gram24_leftRows.map Grid.ofRows
private theorem box5125_11_gram24_left_eq : splitChild? row5125Orientation.signs box5125_11_gram24_run8 0 0 10 11 (77256435666282) false = box5125_11_gram24_left := by decide +kernel

private def box5125_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_11_gram24_run8 0 0 10 11 (77256435666282) true).map Grid.toRows)
private def box5125_11_gram24_right : Option (Grid 12) := box5125_11_gram24_rightRows.map Grid.ofRows
private theorem box5125_11_gram24_right_eq : splitChild? row5125Orientation.signs box5125_11_gram24_run8 0 0 10 11 (77256435666282) true = box5125_11_gram24_right := by decide +kernel

private def box5125_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram24_left.bind (run row5125Orientation.signs 8 0x964264719261426176417431643143214270421064b971b9b1a8b498b196a196407642958194918492616431403198ba5487819687b5987591747143437198ba87ba86ba85baa6b976b974b9b7a9b5a9))).map Grid.toRows)
private def box5125_11_gram25_run0 : Option (Grid 12) := box5125_11_gram25_run0Rows.map Grid.ofRows
private theorem box5125_11_gram25_run0_eq : (box5125_11_gram24_left.bind (run row5125Orientation.signs 8 0x964264719261426176417431643143214270421064b971b9b1a8b498b196a196407642958194918492616431403198ba5487819687b5987591747143437198ba87ba86ba85baa6b976b974b9b7a9b5a9)) = box5125_11_gram25_run0 := by decide +kernel

private def box5125_11_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram25_run0.bind (run row5125Orientation.signs 8 0x964264719261426176417431643143214270421064b971b9b1a8b498b196a196407642958194918492616431403198ba5487819687b5987591747143437198ba))).map Grid.toRows)
private def box5125_11_gram25_run8 : Option (Grid 12) := box5125_11_gram25_run8Rows.map Grid.ofRows
private theorem box5125_11_gram25_run8_eq : (box5125_11_gram25_run0.bind (run row5125Orientation.signs 8 0x964264719261426176417431643143214270421064b971b9b1a8b498b196a196407642958194918492616431403198ba5487819687b5987591747143437198ba)) = box5125_11_gram25_run8 := by decide +kernel

private def box5125_11_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram25_run8.bind (run row5125Orientation.signs 8 0x964264719261426176417431643143214270421064b971b9b1a8b498b196a196407642958194918492616431403198ba))).map Grid.toRows)
private def box5125_11_gram25_run16 : Option (Grid 12) := box5125_11_gram25_run16Rows.map Grid.ofRows
private theorem box5125_11_gram25_run16_eq : (box5125_11_gram25_run8.bind (run row5125Orientation.signs 8 0x964264719261426176417431643143214270421064b971b9b1a8b498b196a196407642958194918492616431403198ba)) = box5125_11_gram25_run16 := by decide +kernel

private def box5125_11_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram25_run16.bind (run row5125Orientation.signs 8 0x964264719261426176417431643143214270421064b971b9b1a8b498b196a196))).map Grid.toRows)
private def box5125_11_gram25_run24 : Option (Grid 12) := box5125_11_gram25_run24Rows.map Grid.ofRows
private theorem box5125_11_gram25_run24_eq : (box5125_11_gram25_run16.bind (run row5125Orientation.signs 8 0x964264719261426176417431643143214270421064b971b9b1a8b498b196a196)) = box5125_11_gram25_run24 := by decide +kernel

private def box5125_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram25_run24.bind (run row5125Orientation.signs 8 0x96426471926142617641743164314321))).map Grid.toRows)
private def box5125_11_gram25_run32 : Option (Grid 12) := box5125_11_gram25_run32Rows.map Grid.ofRows
private theorem box5125_11_gram25_run32_eq : (box5125_11_gram25_run24.bind (run row5125Orientation.signs 8 0x96426471926142617641743164314321)) = box5125_11_gram25_run32 := by decide +kernel

private theorem box5125_11_gram25_run : box5125_11_gram24_left.bind (run row5125Orientation.signs 40 0x964264719261426176417431643143214270421064b971b9b1a8b498b196a196407642958194918492616431403198ba5487819687b5987591747143437198ba87ba86ba85baa6b976b974b9b7a9b5a9) = box5125_11_gram25_run32 :=
  run_from_eq row5125Orientation.signs 8 32 0x964264719261426176417431643143214270421064b971b9b1a8b498b196a196407642958194918492616431403198ba5487819687b5987591747143437198ba87ba86ba85baa6b976b974b9b7a9b5a9 box5125_11_gram25_run0_eq (run_from_eq row5125Orientation.signs 8 24 0x964264719261426176417431643143214270421064b971b9b1a8b498b196a196407642958194918492616431403198ba5487819687b5987591747143437198ba box5125_11_gram25_run8_eq (run_from_eq row5125Orientation.signs 8 16 0x964264719261426176417431643143214270421064b971b9b1a8b498b196a196407642958194918492616431403198ba box5125_11_gram25_run16_eq (run_from_eq row5125Orientation.signs 8 8 0x964264719261426176417431643143214270421064b971b9b1a8b498b196a196 box5125_11_gram25_run24_eq (box5125_11_gram25_run32_eq))))

def box5125_11_gram25 : Tree 12 := .close 40 0x964264719261426176417431643143214270421064b971b9b1a8b498b196a196407642958194918492616431403198ba5487819687b5987591747143437198ba87ba86ba85baa6b976b974b9b7a9b5a9
private theorem box5125_11_gram25_checked : box5125_11_gram25.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box5125_11_gram25_run (by decide +kernel)

private def box5125_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram24_right.bind (run row5125Orientation.signs 8 0x426142516470427074b9b4a964a954a9a4b854b85187407687b581b5b1848174607461737163516385baa6b976b965b974b9b7a9b5a9b4a964a9a4b8))).map Grid.toRows)
private def box5125_11_gram26_run0 : Option (Grid 12) := box5125_11_gram26_run0Rows.map Grid.ofRows
private theorem box5125_11_gram26_run0_eq : (box5125_11_gram24_right.bind (run row5125Orientation.signs 8 0x426142516470427074b9b4a964a954a9a4b854b85187407687b581b5b1848174607461737163516385baa6b976b965b974b9b7a9b5a9b4a964a9a4b8)) = box5125_11_gram26_run0 := by decide +kernel

private def box5125_11_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram26_run0.bind (run row5125Orientation.signs 8 0x426142516470427074b9b4a964a954a9a4b854b85187407687b581b5b1848174607461737163516385baa6b9))).map Grid.toRows)
private def box5125_11_gram26_run8 : Option (Grid 12) := box5125_11_gram26_run8Rows.map Grid.ofRows
private theorem box5125_11_gram26_run8_eq : (box5125_11_gram26_run0.bind (run row5125Orientation.signs 8 0x426142516470427074b9b4a964a954a9a4b854b85187407687b581b5b1848174607461737163516385baa6b9)) = box5125_11_gram26_run8 := by decide +kernel

private def box5125_11_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram26_run8.bind (run row5125Orientation.signs 8 0x426142516470427074b9b4a964a954a9a4b854b85187407687b581b5))).map Grid.toRows)
private def box5125_11_gram26_run16 : Option (Grid 12) := box5125_11_gram26_run16Rows.map Grid.ofRows
private theorem box5125_11_gram26_run16_eq : (box5125_11_gram26_run8.bind (run row5125Orientation.signs 8 0x426142516470427074b9b4a964a954a9a4b854b85187407687b581b5)) = box5125_11_gram26_run16 := by decide +kernel

private def box5125_11_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram26_run16.bind (run row5125Orientation.signs 6 0x426142516470427074b9b4a9))).map Grid.toRows)
private def box5125_11_gram26_run24 : Option (Grid 12) := box5125_11_gram26_run24Rows.map Grid.ofRows
private theorem box5125_11_gram26_run24_eq : (box5125_11_gram26_run16.bind (run row5125Orientation.signs 6 0x426142516470427074b9b4a9)) = box5125_11_gram26_run24 := by decide +kernel

private theorem box5125_11_gram26_run : box5125_11_gram24_right.bind (run row5125Orientation.signs 30 0x426142516470427074b9b4a964a954a9a4b854b85187407687b581b5b1848174607461737163516385baa6b976b965b974b9b7a9b5a9b4a964a9a4b8) = box5125_11_gram26_run24 :=
  run_from_eq row5125Orientation.signs 8 22 0x426142516470427074b9b4a964a954a9a4b854b85187407687b581b5b1848174607461737163516385baa6b976b965b974b9b7a9b5a9b4a964a9a4b8 box5125_11_gram26_run0_eq (run_from_eq row5125Orientation.signs 8 14 0x426142516470427074b9b4a964a954a9a4b854b85187407687b581b5b1848174607461737163516385baa6b9 box5125_11_gram26_run8_eq (run_from_eq row5125Orientation.signs 8 6 0x426142516470427074b9b4a964a954a9a4b854b85187407687b581b5 box5125_11_gram26_run16_eq (box5125_11_gram26_run24_eq)))

def box5125_11_gram26 : Tree 12 := .close 30 0x426142516470427074b9b4a964a954a9a4b854b85187407687b581b5b1848174607461737163516385baa6b976b965b974b9b7a9b5a9b4a964a9a4b8
private theorem box5125_11_gram26_checked : box5125_11_gram26.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box5125_11_gram26_run (by decide +kernel)

def box5125_11_gram24 : Tree 12 := .split 16 0x51a7a697a196b176762121303210a697326176212130321064b9916332612130 10 11 (77256435666282) box5125_11_gram25 box5125_11_gram26
private theorem box5125_11_gram24_checked : box5125_11_gram24.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box5125_11_gram24_run box5125_11_gram24_left_eq box5125_11_gram24_right_eq box5125_11_gram25_checked box5125_11_gram26_checked

private def box5125_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram23_right.bind (run row5125Orientation.signs 8 0x71a5a1757163516276b965b965a951a7))).map Grid.toRows)
private def box5125_11_gram27_run0 : Option (Grid 12) := box5125_11_gram27_run0Rows.map Grid.ofRows
private theorem box5125_11_gram27_run0_eq : (box5125_11_gram23_right.bind (run row5125Orientation.signs 8 0x71a5a1757163516276b965b965a951a7)) = box5125_11_gram27_run0 := by decide +kernel

private theorem box5125_11_gram27_run : box5125_11_gram23_right.bind (run row5125Orientation.signs 8 0x71a5a1757163516276b965b965a951a7) = box5125_11_gram27_run0 :=
  box5125_11_gram27_run0_eq

def box5125_11_gram27 : Tree 12 := .close 8 0x71a5a1757163516276b965b965a951a7
private theorem box5125_11_gram27_checked : box5125_11_gram27.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box5125_11_gram27_run (by decide +kernel)

def box5125_11_gram23 : Tree 12 := .split 13 0x6431403143717143437132616173716376b9b7a9b5a9b4a9b1a9 6 9 (-48336613357175) box5125_11_gram24 box5125_11_gram27
private theorem box5125_11_gram23_checked : box5125_11_gram23.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box5125_11_gram23_run box5125_11_gram23_left_eq box5125_11_gram23_right_eq box5125_11_gram24_checked box5125_11_gram27_checked

def box5125_11_gram17 : Tree 12 := .split 4 0xa196a6b9a6979163 10 11 (60002947245887) box5125_11_gram18 box5125_11_gram23
private theorem box5125_11_gram17_checked : box5125_11_gram17.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_11_gram17_run box5125_11_gram17_left_eq box5125_11_gram17_right_eq box5125_11_gram18_checked box5125_11_gram23_checked

def box5125_11_gram9 : Tree 12 := .split 1 0xb7a5 6 9 (-71177256309251) box5125_11_gram10 box5125_11_gram17
private theorem box5125_11_gram9_checked : box5125_11_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_11_gram9_run box5125_11_gram9_left_eq box5125_11_gram9_right_eq box5125_11_gram10_checked box5125_11_gram17_checked

private def box5125_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram8_right.bind (run row5125Orientation.signs 8 0x432142702130321021a992a591a4a274a1742163a192437291724072713232414031432092a54295a2749154425374a954a9a4b854b792a7a2b5ba75b7a9b4a9))).map Grid.toRows)
private def box5125_11_gram28_run0 : Option (Grid 12) := box5125_11_gram28_run0Rows.map Grid.ofRows
private theorem box5125_11_gram28_run0_eq : (box5125_11_gram8_right.bind (run row5125Orientation.signs 8 0x432142702130321021a992a591a4a274a1742163a192437291724072713232414031432092a54295a2749154425374a954a9a4b854b792a7a2b5ba75b7a9b4a9)) = box5125_11_gram28_run0 := by decide +kernel

private def box5125_11_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram28_run0.bind (run row5125Orientation.signs 8 0x432142702130321021a992a591a4a274a1742163a192437291724072713232414031432092a54295a2749154425374a9))).map Grid.toRows)
private def box5125_11_gram28_run8 : Option (Grid 12) := box5125_11_gram28_run8Rows.map Grid.ofRows
private theorem box5125_11_gram28_run8_eq : (box5125_11_gram28_run0.bind (run row5125Orientation.signs 8 0x432142702130321021a992a591a4a274a1742163a192437291724072713232414031432092a54295a2749154425374a9)) = box5125_11_gram28_run8 := by decide +kernel

private def box5125_11_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram28_run8.bind (run row5125Orientation.signs 8 0x432142702130321021a992a591a4a274a1742163a19243729172407271323241))).map Grid.toRows)
private def box5125_11_gram28_run16 : Option (Grid 12) := box5125_11_gram28_run16Rows.map Grid.ofRows
private theorem box5125_11_gram28_run16_eq : (box5125_11_gram28_run8.bind (run row5125Orientation.signs 8 0x432142702130321021a992a591a4a274a1742163a19243729172407271323241)) = box5125_11_gram28_run16 := by decide +kernel

private def box5125_11_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_11_gram28_run16.bind (run row5125Orientation.signs 8 0x432142702130321021a992a591a4a274))).map Grid.toRows)
private def box5125_11_gram28_run24 : Option (Grid 12) := box5125_11_gram28_run24Rows.map Grid.ofRows
private theorem box5125_11_gram28_run24_eq : (box5125_11_gram28_run16.bind (run row5125Orientation.signs 8 0x432142702130321021a992a591a4a274)) = box5125_11_gram28_run24 := by decide +kernel

private theorem box5125_11_gram28_run : box5125_11_gram8_right.bind (run row5125Orientation.signs 32 0x432142702130321021a992a591a4a274a1742163a192437291724072713232414031432092a54295a2749154425374a954a9a4b854b792a7a2b5ba75b7a9b4a9) = box5125_11_gram28_run24 :=
  run_from_eq row5125Orientation.signs 8 24 0x432142702130321021a992a591a4a274a1742163a192437291724072713232414031432092a54295a2749154425374a954a9a4b854b792a7a2b5ba75b7a9b4a9 box5125_11_gram28_run0_eq (run_from_eq row5125Orientation.signs 8 16 0x432142702130321021a992a591a4a274a1742163a192437291724072713232414031432092a54295a2749154425374a9 box5125_11_gram28_run8_eq (run_from_eq row5125Orientation.signs 8 8 0x432142702130321021a992a591a4a274a1742163a19243729172407271323241 box5125_11_gram28_run16_eq (box5125_11_gram28_run24_eq)))

def box5125_11_gram28 : Tree 12 := .close 32 0x432142702130321021a992a591a4a274a1742163a192437291724072713232414031432092a54295a2749154425374a954a9a4b854b792a7a2b5ba75b7a9b4a9
private theorem box5125_11_gram28_checked : box5125_11_gram28.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_11_gram28_run (by decide +kernel)

def box5125_11_gram8 : Tree 12 := .split 19 0x4210603221303210213032103261762121303210326121303210326121303210326121303210 10 11 (94509924086677) box5125_11_gram9 box5125_11_gram28
private theorem box5125_11_gram8_checked : box5125_11_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_11_gram8_run box5125_11_gram8_left_eq box5125_11_gram8_right_eq box5125_11_gram9_checked box5125_11_gram28_checked

def box5125_11_gram0 : Tree 12 := .split 23 0x326121303210326121303261403121303210437121303210714343713261217021303210a374a174516371434371 6 9 (-116858542213403) box5125_11_gram1 box5125_11_gram8
private theorem box5125_11_gram0_checked : box5125_11_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_11_start = true :=
  Tree.checkToFrom_split_eq box5125_11_gram0_run box5125_11_gram0_left_eq box5125_11_gram0_right_eq box5125_11_gram1_checked box5125_11_gram8_checked

def box5125_11 : CoherenceTree 12 := .box box5125_11_gram0

theorem box5125_11_checked : box5125_11.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box5125_11_gram0)
    box5125_11_start_eq box5125_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
