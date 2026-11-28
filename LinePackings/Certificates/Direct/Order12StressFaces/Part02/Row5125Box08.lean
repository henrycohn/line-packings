module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box5125_8_start : Option (Grid 12) := box5125_8_startRows.map Grid.ofRows
private theorem box5125_8_start_eq : (some (angleStart row5125Pattern row5125Cuts (206743370393976, 207112806300908))) = box5125_8_start := by decide +kernel

private def box5125_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_start.bind (run row5125Orientation.signs 8 0x32614031213032107143437132612130b4a9a17451637143))).map Grid.toRows)
private def box5125_8_gram0_run0 : Option (Grid 12) := box5125_8_gram0_run0Rows.map Grid.ofRows
private theorem box5125_8_gram0_run0_eq : (box5125_8_start.bind (run row5125Orientation.signs 8 0x32614031213032107143437132612130b4a9a17451637143)) = box5125_8_gram0_run0 := by decide +kernel

private def box5125_8_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram0_run0.bind (run row5125Orientation.signs 4 0x3261403121303210))).map Grid.toRows)
private def box5125_8_gram0_run8 : Option (Grid 12) := box5125_8_gram0_run8Rows.map Grid.ofRows
private theorem box5125_8_gram0_run8_eq : (box5125_8_gram0_run0.bind (run row5125Orientation.signs 4 0x3261403121303210)) = box5125_8_gram0_run8 := by decide +kernel

private theorem box5125_8_gram0_run : box5125_8_start.bind (run row5125Orientation.signs 12 0x32614031213032107143437132612130b4a9a17451637143) = box5125_8_gram0_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x32614031213032107143437132612130b4a9a17451637143 box5125_8_gram0_run0_eq (box5125_8_gram0_run8_eq)

private def box5125_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram0_run8 0 0 6 9 (-114671920349500) false).map Grid.toRows)
private def box5125_8_gram0_left : Option (Grid 12) := box5125_8_gram0_leftRows.map Grid.ofRows
private theorem box5125_8_gram0_left_eq : splitChild? row5125Orientation.signs box5125_8_gram0_run8 0 0 6 9 (-114671920349500) false = box5125_8_gram0_left := by decide +kernel

private def box5125_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram0_run8 0 0 6 9 (-114671920349500) true).map Grid.toRows)
private def box5125_8_gram0_right : Option (Grid 12) := box5125_8_gram0_rightRows.map Grid.ofRows
private theorem box5125_8_gram0_right_eq : splitChild? row5125Orientation.signs box5125_8_gram0_run8 0 0 6 9 (-114671920349500) true = box5125_8_gram0_right := by decide +kernel

private def box5125_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram0_left.bind (run row5125Orientation.signs 8 0x932121304210321032612130321032612130321032612130321064b964a9a695326121303210))).map Grid.toRows)
private def box5125_8_gram1_run0 : Option (Grid 12) := box5125_8_gram1_run0Rows.map Grid.ofRows
private theorem box5125_8_gram1_run0_eq : (box5125_8_gram0_left.bind (run row5125Orientation.signs 8 0x932121304210321032612130321032612130321032612130321064b964a9a695326121303210)) = box5125_8_gram1_run0 := by decide +kernel

private def box5125_8_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram1_run0.bind (run row5125Orientation.signs 8 0x93212130421032103261213032103261213032103261))).map Grid.toRows)
private def box5125_8_gram1_run8 : Option (Grid 12) := box5125_8_gram1_run8Rows.map Grid.ofRows
private theorem box5125_8_gram1_run8_eq : (box5125_8_gram1_run0.bind (run row5125Orientation.signs 8 0x93212130421032103261213032103261213032103261)) = box5125_8_gram1_run8 := by decide +kernel

private def box5125_8_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram1_run8.bind (run row5125Orientation.signs 3 0x932121304210))).map Grid.toRows)
private def box5125_8_gram1_run16 : Option (Grid 12) := box5125_8_gram1_run16Rows.map Grid.ofRows
private theorem box5125_8_gram1_run16_eq : (box5125_8_gram1_run8.bind (run row5125Orientation.signs 3 0x932121304210)) = box5125_8_gram1_run16 := by decide +kernel

private theorem box5125_8_gram1_run : box5125_8_gram0_left.bind (run row5125Orientation.signs 19 0x932121304210321032612130321032612130321032612130321064b964a9a695326121303210) = box5125_8_gram1_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0x932121304210321032612130321032612130321032612130321064b964a9a695326121303210 box5125_8_gram1_run0_eq (run_from_eq row5125Orientation.signs 8 3 0x93212130421032103261213032103261213032103261 box5125_8_gram1_run8_eq (box5125_8_gram1_run16_eq))

private def box5125_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram1_run16 0 0 10 11 (94928417755673) false).map Grid.toRows)
private def box5125_8_gram1_left : Option (Grid 12) := box5125_8_gram1_leftRows.map Grid.ofRows
private theorem box5125_8_gram1_left_eq : splitChild? row5125Orientation.signs box5125_8_gram1_run16 0 0 10 11 (94928417755673) false = box5125_8_gram1_left := by decide +kernel

private def box5125_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram1_run16 0 0 10 11 (94928417755673) true).map Grid.toRows)
private def box5125_8_gram1_right : Option (Grid 12) := box5125_8_gram1_rightRows.map Grid.ofRows
private theorem box5125_8_gram1_right_eq : splitChild? row5125Orientation.signs box5125_8_gram1_run16 0 0 10 11 (94928417755673) true = box5125_8_gram1_right := by decide +kernel

private def box5125_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9))).map Grid.toRows)
private def box5125_8_gram2_run0 : Option (Grid 12) := box5125_8_gram2_run0Rows.map Grid.ofRows
private theorem box5125_8_gram2_run0_eq : (box5125_8_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9)) = box5125_8_gram2_run0 := by decide +kernel

private theorem box5125_8_gram2_run : box5125_8_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9) = box5125_8_gram2_run0 :=
  box5125_8_gram2_run0_eq

private def box5125_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram2_run0 0 0 6 9 (-160892363325204) false).map Grid.toRows)
private def box5125_8_gram2_left : Option (Grid 12) := box5125_8_gram2_leftRows.map Grid.ofRows
private theorem box5125_8_gram2_left_eq : splitChild? row5125Orientation.signs box5125_8_gram2_run0 0 0 6 9 (-160892363325204) false = box5125_8_gram2_left := by decide +kernel

private def box5125_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram2_run0 0 0 6 9 (-160892363325204) true).map Grid.toRows)
private def box5125_8_gram2_right : Option (Grid 12) := box5125_8_gram2_rightRows.map Grid.ofRows
private theorem box5125_8_gram2_right_eq : splitChild? row5125Orientation.signs box5125_8_gram2_run0 0 0 6 9 (-160892363325204) true = box5125_8_gram2_right := by decide +kernel

private def box5125_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram2_left.bind (run row5125Orientation.signs 8 0x97639372926132419321213093ba76b9b397a3973297b39642969365926565929261))).map Grid.toRows)
private def box5125_8_gram3_run0 : Option (Grid 12) := box5125_8_gram3_run0Rows.map Grid.ofRows
private theorem box5125_8_gram3_run0_eq : (box5125_8_gram2_left.bind (run row5125Orientation.signs 8 0x97639372926132419321213093ba76b9b397a3973297b39642969365926565929261)) = box5125_8_gram3_run0 := by decide +kernel

private def box5125_8_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram3_run0.bind (run row5125Orientation.signs 8 0x97639372926132419321213093ba76b9b397))).map Grid.toRows)
private def box5125_8_gram3_run8 : Option (Grid 12) := box5125_8_gram3_run8Rows.map Grid.ofRows
private theorem box5125_8_gram3_run8_eq : (box5125_8_gram3_run0.bind (run row5125Orientation.signs 8 0x97639372926132419321213093ba76b9b397)) = box5125_8_gram3_run8 := by decide +kernel

private def box5125_8_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram3_run8.bind (run row5125Orientation.signs 1 0x9763))).map Grid.toRows)
private def box5125_8_gram3_run16 : Option (Grid 12) := box5125_8_gram3_run16Rows.map Grid.ofRows
private theorem box5125_8_gram3_run16_eq : (box5125_8_gram3_run8.bind (run row5125Orientation.signs 1 0x9763)) = box5125_8_gram3_run16 := by decide +kernel

private theorem box5125_8_gram3_run : box5125_8_gram2_left.bind (run row5125Orientation.signs 17 0x97639372926132419321213093ba76b9b397a3973297b39642969365926565929261) = box5125_8_gram3_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0x97639372926132419321213093ba76b9b397a3973297b39642969365926565929261 box5125_8_gram3_run0_eq (run_from_eq row5125Orientation.signs 8 1 0x97639372926132419321213093ba76b9b397 box5125_8_gram3_run8_eq (box5125_8_gram3_run16_eq))

def box5125_8_gram3 : Tree 12 := .close 17 0x97639372926132419321213093ba76b9b397a3973297b39642969365926565929261
private theorem box5125_8_gram3_checked : box5125_8_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_8_gram3_run (by decide +kernel)

private def box5125_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram2_right.bind (run row5125Orientation.signs 2 0x659776b9))).map Grid.toRows)
private def box5125_8_gram4_run0 : Option (Grid 12) := box5125_8_gram4_run0Rows.map Grid.ofRows
private theorem box5125_8_gram4_run0_eq : (box5125_8_gram2_right.bind (run row5125Orientation.signs 2 0x659776b9)) = box5125_8_gram4_run0 := by decide +kernel

private theorem box5125_8_gram4_run : box5125_8_gram2_right.bind (run row5125Orientation.signs 2 0x659776b9) = box5125_8_gram4_run0 :=
  box5125_8_gram4_run0_eq

private def box5125_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram4_run0 0 0 10 11 (58579726076882) false).map Grid.toRows)
private def box5125_8_gram4_left : Option (Grid 12) := box5125_8_gram4_leftRows.map Grid.ofRows
private theorem box5125_8_gram4_left_eq : splitChild? row5125Orientation.signs box5125_8_gram4_run0 0 0 10 11 (58579726076882) false = box5125_8_gram4_left := by decide +kernel

private def box5125_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram4_run0 0 0 10 11 (58579726076882) true).map Grid.toRows)
private def box5125_8_gram4_right : Option (Grid 12) := box5125_8_gram4_rightRows.map Grid.ofRows
private theorem box5125_8_gram4_right_eq : splitChild? row5125Orientation.signs box5125_8_gram4_run0 0 0 10 11 (58579726076882) true = box5125_8_gram4_right := by decide +kernel

private def box5125_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram4_left.bind (run row5125Orientation.signs 2 0xa6b9a6b5))).map Grid.toRows)
private def box5125_8_gram5_run0 : Option (Grid 12) := box5125_8_gram5_run0Rows.map Grid.ofRows
private theorem box5125_8_gram5_run0_eq : (box5125_8_gram4_left.bind (run row5125Orientation.signs 2 0xa6b9a6b5)) = box5125_8_gram5_run0 := by decide +kernel

private theorem box5125_8_gram5_run : box5125_8_gram4_left.bind (run row5125Orientation.signs 2 0xa6b9a6b5) = box5125_8_gram5_run0 :=
  box5125_8_gram5_run0_eq

def box5125_8_gram5 : Tree 12 := .close 2 0xa6b9a6b5
private theorem box5125_8_gram5_checked : box5125_8_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_8_gram5_run (by decide +kernel)

private def box5125_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram4_right.bind (run row5125Orientation.signs 8 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a06280625062603232414031432196ba86baa6b964b943b9a4b893b7659798a64296b37686b582b596a576a59875a675b365b265657385ba76b964b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_8_gram6_run0 : Option (Grid 12) := box5125_8_gram6_run0Rows.map Grid.ofRows
private theorem box5125_8_gram6_run0_eq : (box5125_8_gram4_right.bind (run row5125Orientation.signs 8 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a06280625062603232414031432196ba86baa6b964b943b9a4b893b7659798a64296b37686b582b596a576a59875a675b365b265657385ba76b964b9b7a9b5a9b4a9)) = box5125_8_gram6_run0 := by decide +kernel

private def box5125_8_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram6_run0.bind (run row5125Orientation.signs 8 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a06280625062603232414031432196ba86baa6b964b943b9a4b893b7659798a64296b37686b582b596a576a59875a675b365))).map Grid.toRows)
private def box5125_8_gram6_run8 : Option (Grid 12) := box5125_8_gram6_run8Rows.map Grid.ofRows
private theorem box5125_8_gram6_run8_eq : (box5125_8_gram6_run0.bind (run row5125Orientation.signs 8 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a06280625062603232414031432196ba86baa6b964b943b9a4b893b7659798a64296b37686b582b596a576a59875a675b365)) = box5125_8_gram6_run8 := by decide +kernel

private def box5125_8_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram6_run8.bind (run row5125Orientation.signs 8 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a06280625062603232414031432196ba86baa6b964b943b9a4b893b7659798a64296))).map Grid.toRows)
private def box5125_8_gram6_run16 : Option (Grid 12) := box5125_8_gram6_run16Rows.map Grid.ofRows
private theorem box5125_8_gram6_run16_eq : (box5125_8_gram6_run8.bind (run row5125Orientation.signs 8 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a06280625062603232414031432196ba86baa6b964b943b9a4b893b7659798a64296)) = box5125_8_gram6_run16 := by decide +kernel

private def box5125_8_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram6_run16.bind (run row5125Orientation.signs 8 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a06280625062603232414031432196ba86ba))).map Grid.toRows)
private def box5125_8_gram6_run24 : Option (Grid 12) := box5125_8_gram6_run24Rows.map Grid.ofRows
private theorem box5125_8_gram6_run24_eq : (box5125_8_gram6_run16.bind (run row5125Orientation.signs 8 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a06280625062603232414031432196ba86ba)) = box5125_8_gram6_run24 := by decide +kernel

private def box5125_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram6_run24.bind (run row5125Orientation.signs 8 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a062))).map Grid.toRows)
private def box5125_8_gram6_run32 : Option (Grid 12) := box5125_8_gram6_run32Rows.map Grid.ofRows
private theorem box5125_8_gram6_run32_eq : (box5125_8_gram6_run24.bind (run row5125Orientation.signs 8 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a062)) = box5125_8_gram6_run32 := by decide +kernel

private def box5125_8_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram6_run32.bind (run row5125Orientation.signs 5 0x40a6a486a08686b5a0b5))).map Grid.toRows)
private def box5125_8_gram6_run40 : Option (Grid 12) := box5125_8_gram6_run40Rows.map Grid.ofRows
private theorem box5125_8_gram6_run40_eq : (box5125_8_gram6_run32.bind (run row5125Orientation.signs 5 0x40a6a486a08686b5a0b5)) = box5125_8_gram6_run40 := by decide +kernel

private theorem box5125_8_gram6_run : box5125_8_gram4_right.bind (run row5125Orientation.signs 45 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a06280625062603232414031432196ba86baa6b964b943b9a4b893b7659798a64296b37686b582b596a576a59875a675b365b265657385ba76b964b9b7a9b5a9b4a9) = box5125_8_gram6_run40 :=
  run_from_eq row5125Orientation.signs 8 37 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a06280625062603232414031432196ba86baa6b964b943b9a4b893b7659798a64296b37686b582b596a576a59875a675b365b265657385ba76b964b9b7a9b5a9b4a9 box5125_8_gram6_run0_eq (run_from_eq row5125Orientation.signs 8 29 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a06280625062603232414031432196ba86baa6b964b943b9a4b893b7659798a64296b37686b582b596a576a59875a675b365 box5125_8_gram6_run8_eq (run_from_eq row5125Orientation.signs 8 21 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a06280625062603232414031432196ba86baa6b964b943b9a4b893b7659798a64296 box5125_8_gram6_run16_eq (run_from_eq row5125Orientation.signs 8 13 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a06280625062603232414031432196ba86ba box5125_8_gram6_run24_eq (run_from_eq row5125Orientation.signs 8 5 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a062 box5125_8_gram6_run32_eq (box5125_8_gram6_run40_eq)))))

def box5125_8_gram6 : Tree 12 := .close 45 0x40a6a486a08686b5a0b5b085b06580658094b06390635063a06280625062603232414031432196ba86baa6b964b943b9a4b893b7659798a64296b37686b582b596a576a59875a675b365b265657385ba76b964b9b7a9b5a9b4a9
private theorem box5125_8_gram6_checked : box5125_8_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_8_gram6_run (by decide +kernel)

def box5125_8_gram4 : Tree 12 := .split 2 0x659776b9 10 11 (58579726076882) box5125_8_gram5 box5125_8_gram6
private theorem box5125_8_gram4_checked : box5125_8_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_8_gram4_run box5125_8_gram4_left_eq box5125_8_gram4_right_eq box5125_8_gram5_checked box5125_8_gram6_checked

def box5125_8_gram2 : Tree 12 := .split 2 0xb7a5b5a9 6 9 (-160892363325204) box5125_8_gram3 box5125_8_gram4
private theorem box5125_8_gram2_checked : box5125_8_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_8_gram2_run box5125_8_gram2_left_eq box5125_8_gram2_right_eq box5125_8_gram3_checked box5125_8_gram4_checked

private def box5125_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram1_right.bind (run row5125Orientation.signs 8 0x21744253713232414320429554a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_8_gram7_run0 : Option (Grid 12) := box5125_8_gram7_run0Rows.map Grid.ofRows
private theorem box5125_8_gram7_run0_eq : (box5125_8_gram1_right.bind (run row5125Orientation.signs 8 0x21744253713232414320429554a9a4b854b7ba75b7a9b4a9)) = box5125_8_gram7_run0 := by decide +kernel

private def box5125_8_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram7_run0.bind (run row5125Orientation.signs 4 0x2174425371323241))).map Grid.toRows)
private def box5125_8_gram7_run8 : Option (Grid 12) := box5125_8_gram7_run8Rows.map Grid.ofRows
private theorem box5125_8_gram7_run8_eq : (box5125_8_gram7_run0.bind (run row5125Orientation.signs 4 0x2174425371323241)) = box5125_8_gram7_run8 := by decide +kernel

private theorem box5125_8_gram7_run : box5125_8_gram1_right.bind (run row5125Orientation.signs 12 0x21744253713232414320429554a9a4b854b7ba75b7a9b4a9) = box5125_8_gram7_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x21744253713232414320429554a9a4b854b7ba75b7a9b4a9 box5125_8_gram7_run0_eq (box5125_8_gram7_run8_eq)

def box5125_8_gram7 : Tree 12 := .close 12 0x21744253713232414320429554a9a4b854b7ba75b7a9b4a9
private theorem box5125_8_gram7_checked : box5125_8_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_8_gram7_run (by decide +kernel)

def box5125_8_gram1 : Tree 12 := .split 19 0x932121304210321032612130321032612130321032612130321064b964a9a695326121303210 10 11 (94928417755673) box5125_8_gram2 box5125_8_gram7
private theorem box5125_8_gram1_checked : box5125_8_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_8_gram1_run box5125_8_gram1_left_eq box5125_8_gram1_right_eq box5125_8_gram2_checked box5125_8_gram7_checked

private def box5125_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram0_right.bind (run row5125Orientation.signs 8 0x421032102130321060323261762121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5125_8_gram8_run0 : Option (Grid 12) := box5125_8_gram8_run0Rows.map Grid.ofRows
private theorem box5125_8_gram8_run0_eq : (box5125_8_gram0_right.bind (run row5125Orientation.signs 8 0x421032102130321060323261762121303210326121303210326121303210326121303210)) = box5125_8_gram8_run0 := by decide +kernel

private def box5125_8_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram8_run0.bind (run row5125Orientation.signs 8 0x4210321021303210603232617621213032103261))).map Grid.toRows)
private def box5125_8_gram8_run8 : Option (Grid 12) := box5125_8_gram8_run8Rows.map Grid.ofRows
private theorem box5125_8_gram8_run8_eq : (box5125_8_gram8_run0.bind (run row5125Orientation.signs 8 0x4210321021303210603232617621213032103261)) = box5125_8_gram8_run8 := by decide +kernel

private def box5125_8_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram8_run8.bind (run row5125Orientation.signs 2 0x42103210))).map Grid.toRows)
private def box5125_8_gram8_run16 : Option (Grid 12) := box5125_8_gram8_run16Rows.map Grid.ofRows
private theorem box5125_8_gram8_run16_eq : (box5125_8_gram8_run8.bind (run row5125Orientation.signs 2 0x42103210)) = box5125_8_gram8_run16 := by decide +kernel

private theorem box5125_8_gram8_run : box5125_8_gram0_right.bind (run row5125Orientation.signs 18 0x421032102130321060323261762121303210326121303210326121303210326121303210) = box5125_8_gram8_run16 :=
  run_from_eq row5125Orientation.signs 8 10 0x421032102130321060323261762121303210326121303210326121303210326121303210 box5125_8_gram8_run0_eq (run_from_eq row5125Orientation.signs 8 2 0x4210321021303210603232617621213032103261 box5125_8_gram8_run8_eq (box5125_8_gram8_run16_eq))

private def box5125_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram8_run16 0 0 10 11 (94928417755673) false).map Grid.toRows)
private def box5125_8_gram8_left : Option (Grid 12) := box5125_8_gram8_leftRows.map Grid.ofRows
private theorem box5125_8_gram8_left_eq : splitChild? row5125Orientation.signs box5125_8_gram8_run16 0 0 10 11 (94928417755673) false = box5125_8_gram8_left := by decide +kernel

private def box5125_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram8_run16 0 0 10 11 (94928417755673) true).map Grid.toRows)
private def box5125_8_gram8_right : Option (Grid 12) := box5125_8_gram8_rightRows.map Grid.ofRows
private theorem box5125_8_gram8_right_eq : splitChild? row5125Orientation.signs box5125_8_gram8_run16 0 0 10 11 (94928417755673) true = box5125_8_gram8_right := by decide +kernel

private def box5125_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_8_gram9_run0 : Option (Grid 12) := box5125_8_gram9_run0Rows.map Grid.ofRows
private theorem box5125_8_gram9_run0_eq : (box5125_8_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_8_gram9_run0 := by decide +kernel

private theorem box5125_8_gram9_run : box5125_8_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_8_gram9_run0 :=
  box5125_8_gram9_run0_eq

private def box5125_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram9_run0 0 0 6 9 (-68451477373796) false).map Grid.toRows)
private def box5125_8_gram9_left : Option (Grid 12) := box5125_8_gram9_leftRows.map Grid.ofRows
private theorem box5125_8_gram9_left_eq : splitChild? row5125Orientation.signs box5125_8_gram9_run0 0 0 6 9 (-68451477373796) false = box5125_8_gram9_left := by decide +kernel

private def box5125_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram9_run0 0 0 6 9 (-68451477373796) true).map Grid.toRows)
private def box5125_8_gram9_right : Option (Grid 12) := box5125_8_gram9_rightRows.map Grid.ofRows
private theorem box5125_8_gram9_right_eq : splitChild? row5125Orientation.signs box5125_8_gram9_run0 0 0 6 9 (-68451477373796) true = box5125_8_gram9_right := by decide +kernel

private def box5125_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695))).map Grid.toRows)
private def box5125_8_gram10_run0 : Option (Grid 12) := box5125_8_gram10_run0Rows.map Grid.ofRows
private theorem box5125_8_gram10_run0_eq : (box5125_8_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695)) = box5125_8_gram10_run0 := by decide +kernel

private theorem box5125_8_gram10_run : box5125_8_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695) = box5125_8_gram10_run0 :=
  box5125_8_gram10_run0_eq

private def box5125_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram10_run0 0 0 10 11 (58579726076882) false).map Grid.toRows)
private def box5125_8_gram10_left : Option (Grid 12) := box5125_8_gram10_leftRows.map Grid.ofRows
private theorem box5125_8_gram10_left_eq : splitChild? row5125Orientation.signs box5125_8_gram10_run0 0 0 10 11 (58579726076882) false = box5125_8_gram10_left := by decide +kernel

private def box5125_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram10_run0 0 0 10 11 (58579726076882) true).map Grid.toRows)
private def box5125_8_gram10_right : Option (Grid 12) := box5125_8_gram10_rightRows.map Grid.ofRows
private theorem box5125_8_gram10_right_eq : splitChild? row5125Orientation.signs box5125_8_gram10_run0 0 0 10 11 (58579726076882) true = box5125_8_gram10_right := by decide +kernel

private def box5125_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram10_left.bind (run row5125Orientation.signs 8 0xa641a43143b993a7a1b6a396b365b165b1945194917471646473a4b974b964b965a9b1a993a7b48791a6a396a1969376917496baa6b976b974b9b7a9b5a9b487b7a5))).map Grid.toRows)
private def box5125_8_gram11_run0 : Option (Grid 12) := box5125_8_gram11_run0Rows.map Grid.ofRows
private theorem box5125_8_gram11_run0_eq : (box5125_8_gram10_left.bind (run row5125Orientation.signs 8 0xa641a43143b993a7a1b6a396b365b165b1945194917471646473a4b974b964b965a9b1a993a7b48791a6a396a1969376917496baa6b976b974b9b7a9b5a9b487b7a5)) = box5125_8_gram11_run0 := by decide +kernel

private def box5125_8_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram11_run0.bind (run row5125Orientation.signs 8 0xa641a43143b993a7a1b6a396b365b165b1945194917471646473a4b974b964b965a9b1a993a7b48791a6a396a19693769174))).map Grid.toRows)
private def box5125_8_gram11_run8 : Option (Grid 12) := box5125_8_gram11_run8Rows.map Grid.ofRows
private theorem box5125_8_gram11_run8_eq : (box5125_8_gram11_run0.bind (run row5125Orientation.signs 8 0xa641a43143b993a7a1b6a396b365b165b1945194917471646473a4b974b964b965a9b1a993a7b48791a6a396a19693769174)) = box5125_8_gram11_run8 := by decide +kernel

private def box5125_8_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram11_run8.bind (run row5125Orientation.signs 8 0xa641a43143b993a7a1b6a396b365b165b1945194917471646473a4b974b964b965a9))).map Grid.toRows)
private def box5125_8_gram11_run16 : Option (Grid 12) := box5125_8_gram11_run16Rows.map Grid.ofRows
private theorem box5125_8_gram11_run16_eq : (box5125_8_gram11_run8.bind (run row5125Orientation.signs 8 0xa641a43143b993a7a1b6a396b365b165b1945194917471646473a4b974b964b965a9)) = box5125_8_gram11_run16 := by decide +kernel

private def box5125_8_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram11_run16.bind (run row5125Orientation.signs 8 0xa641a43143b993a7a1b6a396b365b165b194))).map Grid.toRows)
private def box5125_8_gram11_run24 : Option (Grid 12) := box5125_8_gram11_run24Rows.map Grid.ofRows
private theorem box5125_8_gram11_run24_eq : (box5125_8_gram11_run16.bind (run row5125Orientation.signs 8 0xa641a43143b993a7a1b6a396b365b165b194)) = box5125_8_gram11_run24 := by decide +kernel

private def box5125_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram11_run24.bind (run row5125Orientation.signs 1 0xa641))).map Grid.toRows)
private def box5125_8_gram11_run32 : Option (Grid 12) := box5125_8_gram11_run32Rows.map Grid.ofRows
private theorem box5125_8_gram11_run32_eq : (box5125_8_gram11_run24.bind (run row5125Orientation.signs 1 0xa641)) = box5125_8_gram11_run32 := by decide +kernel

private theorem box5125_8_gram11_run : box5125_8_gram10_left.bind (run row5125Orientation.signs 33 0xa641a43143b993a7a1b6a396b365b165b1945194917471646473a4b974b964b965a9b1a993a7b48791a6a396a1969376917496baa6b976b974b9b7a9b5a9b487b7a5) = box5125_8_gram11_run32 :=
  run_from_eq row5125Orientation.signs 8 25 0xa641a43143b993a7a1b6a396b365b165b1945194917471646473a4b974b964b965a9b1a993a7b48791a6a396a1969376917496baa6b976b974b9b7a9b5a9b487b7a5 box5125_8_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 17 0xa641a43143b993a7a1b6a396b365b165b1945194917471646473a4b974b964b965a9b1a993a7b48791a6a396a19693769174 box5125_8_gram11_run8_eq (run_from_eq row5125Orientation.signs 8 9 0xa641a43143b993a7a1b6a396b365b165b1945194917471646473a4b974b964b965a9 box5125_8_gram11_run16_eq (run_from_eq row5125Orientation.signs 8 1 0xa641a43143b993a7a1b6a396b365b165b194 box5125_8_gram11_run24_eq (box5125_8_gram11_run32_eq))))

def box5125_8_gram11 : Tree 12 := .close 33 0xa641a43143b993a7a1b6a396b365b165b1945194917471646473a4b974b964b965a9b1a993a7b48791a6a396a1969376917496baa6b976b974b9b7a9b5a9b487b7a5
private theorem box5125_8_gram11_checked : box5125_8_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box5125_8_gram11_run (by decide +kernel)

private def box5125_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram10_right.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b39693b7b396b36593b7b39693b7987587b585baa6b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_8_gram12_run0 : Option (Grid 12) := box5125_8_gram12_run0Rows.map Grid.ofRows
private theorem box5125_8_gram12_run0_eq : (box5125_8_gram10_right.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b39693b7b396b36593b7b39693b7987587b585baa6b9b7a9b5a9b4a9)) = box5125_8_gram12_run0 := by decide +kernel

private def box5125_8_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram12_run0.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b39693b7b396b36593b7b396))).map Grid.toRows)
private def box5125_8_gram12_run8 : Option (Grid 12) := box5125_8_gram12_run8Rows.map Grid.ofRows
private theorem box5125_8_gram12_run8_eq : (box5125_8_gram12_run0.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b39693b7b396b36593b7b396)) = box5125_8_gram12_run8 := by decide +kernel

private def box5125_8_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram12_run8.bind (run row5125Orientation.signs 5 0x93b7b39693b7b39693b7))).map Grid.toRows)
private def box5125_8_gram12_run16 : Option (Grid 12) := box5125_8_gram12_run16Rows.map Grid.ofRows
private theorem box5125_8_gram12_run16_eq : (box5125_8_gram12_run8.bind (run row5125Orientation.signs 5 0x93b7b39693b7b39693b7)) = box5125_8_gram12_run16 := by decide +kernel

private theorem box5125_8_gram12_run : box5125_8_gram10_right.bind (run row5125Orientation.signs 21 0x93b7b39693b7b39693b7b39693b7b39693b7b396b36593b7b39693b7987587b585baa6b9b7a9b5a9b4a9) = box5125_8_gram12_run16 :=
  run_from_eq row5125Orientation.signs 8 13 0x93b7b39693b7b39693b7b39693b7b39693b7b396b36593b7b39693b7987587b585baa6b9b7a9b5a9b4a9 box5125_8_gram12_run0_eq (run_from_eq row5125Orientation.signs 8 5 0x93b7b39693b7b39693b7b39693b7b39693b7b396b36593b7b396 box5125_8_gram12_run8_eq (box5125_8_gram12_run16_eq))

private def box5125_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram12_run16 0 0 6 9 (-91561698861648) false).map Grid.toRows)
private def box5125_8_gram12_left : Option (Grid 12) := box5125_8_gram12_leftRows.map Grid.ofRows
private theorem box5125_8_gram12_left_eq : splitChild? row5125Orientation.signs box5125_8_gram12_run16 0 0 6 9 (-91561698861648) false = box5125_8_gram12_left := by decide +kernel

private def box5125_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram12_run16 0 0 6 9 (-91561698861648) true).map Grid.toRows)
private def box5125_8_gram12_right : Option (Grid 12) := box5125_8_gram12_rightRows.map Grid.ofRows
private theorem box5125_8_gram12_right_eq : splitChild? row5125Orientation.signs box5125_8_gram12_run16 0 0 6 9 (-91561698861648) true = box5125_8_gram12_right := by decide +kernel

private def box5125_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram12_left.bind (run row5125Orientation.signs 8 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695))).map Grid.toRows)
private def box5125_8_gram13_run0 : Option (Grid 12) := box5125_8_gram13_run0Rows.map Grid.ofRows
private theorem box5125_8_gram13_run0_eq : (box5125_8_gram12_left.bind (run row5125Orientation.signs 8 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695)) = box5125_8_gram13_run0 := by decide +kernel

private def box5125_8_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram13_run0.bind (run row5125Orientation.signs 8 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063))).map Grid.toRows)
private def box5125_8_gram13_run8 : Option (Grid 12) := box5125_8_gram13_run8Rows.map Grid.ofRows
private theorem box5125_8_gram13_run8_eq : (box5125_8_gram13_run0.bind (run row5125Orientation.signs 8 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063)) = box5125_8_gram13_run8 := by decide +kernel

private def box5125_8_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram13_run8.bind (run row5125Orientation.signs 8 0x642142706430642043104210407240314321))).map Grid.toRows)
private def box5125_8_gram13_run16 : Option (Grid 12) := box5125_8_gram13_run16Rows.map Grid.ofRows
private theorem box5125_8_gram13_run16_eq : (box5125_8_gram13_run8.bind (run row5125Orientation.signs 8 0x642142706430642043104210407240314321)) = box5125_8_gram13_run16 := by decide +kernel

private def box5125_8_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram13_run16.bind (run row5125Orientation.signs 1 0x6421))).map Grid.toRows)
private def box5125_8_gram13_run24 : Option (Grid 12) := box5125_8_gram13_run24Rows.map Grid.ofRows
private theorem box5125_8_gram13_run24_eq : (box5125_8_gram13_run16.bind (run row5125Orientation.signs 1 0x6421)) = box5125_8_gram13_run24 := by decide +kernel

private theorem box5125_8_gram13_run : box5125_8_gram12_left.bind (run row5125Orientation.signs 25 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695) = box5125_8_gram13_run24 :=
  run_from_eq row5125Orientation.signs 8 17 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695 box5125_8_gram13_run0_eq (run_from_eq row5125Orientation.signs 8 9 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063 box5125_8_gram13_run8_eq (run_from_eq row5125Orientation.signs 8 1 0x642142706430642043104210407240314321 box5125_8_gram13_run16_eq (box5125_8_gram13_run24_eq)))

def box5125_8_gram13 : Tree 12 := .close 25 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695
private theorem box5125_8_gram13_checked : box5125_8_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box5125_8_gram13_run (by decide +kernel)

private def box5125_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram12_right.bind (run row5125Orientation.signs 8 0xb39693a7a39693a7a39693a7a396403193a7a39693a7a396437193a7a396716376b964b993a7a396))).map Grid.toRows)
private def box5125_8_gram14_run0 : Option (Grid 12) := box5125_8_gram14_run0Rows.map Grid.ofRows
private theorem box5125_8_gram14_run0_eq : (box5125_8_gram12_right.bind (run row5125Orientation.signs 8 0xb39693a7a39693a7a39693a7a396403193a7a39693a7a396437193a7a396716376b964b993a7a396)) = box5125_8_gram14_run0 := by decide +kernel

private def box5125_8_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram14_run0.bind (run row5125Orientation.signs 8 0xb39693a7a39693a7a39693a7a396403193a7a39693a7a396))).map Grid.toRows)
private def box5125_8_gram14_run8 : Option (Grid 12) := box5125_8_gram14_run8Rows.map Grid.ofRows
private theorem box5125_8_gram14_run8_eq : (box5125_8_gram14_run0.bind (run row5125Orientation.signs 8 0xb39693a7a39693a7a39693a7a396403193a7a39693a7a396)) = box5125_8_gram14_run8 := by decide +kernel

private def box5125_8_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram14_run8.bind (run row5125Orientation.signs 4 0xb39693a7a39693a7))).map Grid.toRows)
private def box5125_8_gram14_run16 : Option (Grid 12) := box5125_8_gram14_run16Rows.map Grid.ofRows
private theorem box5125_8_gram14_run16_eq : (box5125_8_gram14_run8.bind (run row5125Orientation.signs 4 0xb39693a7a39693a7)) = box5125_8_gram14_run16 := by decide +kernel

private theorem box5125_8_gram14_run : box5125_8_gram12_right.bind (run row5125Orientation.signs 20 0xb39693a7a39693a7a39693a7a396403193a7a39693a7a396437193a7a396716376b964b993a7a396) = box5125_8_gram14_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0xb39693a7a39693a7a39693a7a396403193a7a39693a7a396437193a7a396716376b964b993a7a396 box5125_8_gram14_run0_eq (run_from_eq row5125Orientation.signs 8 4 0xb39693a7a39693a7a39693a7a396403193a7a39693a7a396 box5125_8_gram14_run8_eq (box5125_8_gram14_run16_eq))

private def box5125_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram14_run16 0 0 10 11 (76754071916277) false).map Grid.toRows)
private def box5125_8_gram14_left : Option (Grid 12) := box5125_8_gram14_leftRows.map Grid.ofRows
private theorem box5125_8_gram14_left_eq : splitChild? row5125Orientation.signs box5125_8_gram14_run16 0 0 10 11 (76754071916277) false = box5125_8_gram14_left := by decide +kernel

private def box5125_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram14_run16 0 0 10 11 (76754071916277) true).map Grid.toRows)
private def box5125_8_gram14_right : Option (Grid 12) := box5125_8_gram14_rightRows.map Grid.ofRows
private theorem box5125_8_gram14_right_eq : splitChild? row5125Orientation.signs box5125_8_gram14_run16 0 0 10 11 (76754071916277) true = box5125_8_gram14_right := by decide +kernel

private def box5125_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram14_left.bind (run row5125Orientation.signs 8 0x109491849084807481728072407280628271403198ba74b943b993a7b487b396a396429687b592a582a59875a265809490637063817287ba86ba85ba65baa6b976b9b7a9b5a993a7a3b582b5))).map Grid.toRows)
private def box5125_8_gram15_run0 : Option (Grid 12) := box5125_8_gram15_run0Rows.map Grid.ofRows
private theorem box5125_8_gram15_run0_eq : (box5125_8_gram14_left.bind (run row5125Orientation.signs 8 0x109491849084807481728072407280628271403198ba74b943b993a7b487b396a396429687b592a582a59875a265809490637063817287ba86ba85ba65baa6b976b9b7a9b5a993a7a3b582b5)) = box5125_8_gram15_run0 := by decide +kernel

private def box5125_8_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram15_run0.bind (run row5125Orientation.signs 8 0x109491849084807481728072407280628271403198ba74b943b993a7b487b396a396429687b592a582a59875a265809490637063817287ba86ba85ba))).map Grid.toRows)
private def box5125_8_gram15_run8 : Option (Grid 12) := box5125_8_gram15_run8Rows.map Grid.ofRows
private theorem box5125_8_gram15_run8_eq : (box5125_8_gram15_run0.bind (run row5125Orientation.signs 8 0x109491849084807481728072407280628271403198ba74b943b993a7b487b396a396429687b592a582a59875a265809490637063817287ba86ba85ba)) = box5125_8_gram15_run8 := by decide +kernel

private def box5125_8_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram15_run8.bind (run row5125Orientation.signs 8 0x109491849084807481728072407280628271403198ba74b943b993a7b487b396a396429687b592a582a59875))).map Grid.toRows)
private def box5125_8_gram15_run16 : Option (Grid 12) := box5125_8_gram15_run16Rows.map Grid.ofRows
private theorem box5125_8_gram15_run16_eq : (box5125_8_gram15_run8.bind (run row5125Orientation.signs 8 0x109491849084807481728072407280628271403198ba74b943b993a7b487b396a396429687b592a582a59875)) = box5125_8_gram15_run16 := by decide +kernel

private def box5125_8_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram15_run16.bind (run row5125Orientation.signs 8 0x109491849084807481728072407280628271403198ba74b943b993a7))).map Grid.toRows)
private def box5125_8_gram15_run24 : Option (Grid 12) := box5125_8_gram15_run24Rows.map Grid.ofRows
private theorem box5125_8_gram15_run24_eq : (box5125_8_gram15_run16.bind (run row5125Orientation.signs 8 0x109491849084807481728072407280628271403198ba74b943b993a7)) = box5125_8_gram15_run24 := by decide +kernel

private def box5125_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram15_run24.bind (run row5125Orientation.signs 6 0x109491849084807481728072))).map Grid.toRows)
private def box5125_8_gram15_run32 : Option (Grid 12) := box5125_8_gram15_run32Rows.map Grid.ofRows
private theorem box5125_8_gram15_run32_eq : (box5125_8_gram15_run24.bind (run row5125Orientation.signs 6 0x109491849084807481728072)) = box5125_8_gram15_run32 := by decide +kernel

private theorem box5125_8_gram15_run : box5125_8_gram14_left.bind (run row5125Orientation.signs 38 0x109491849084807481728072407280628271403198ba74b943b993a7b487b396a396429687b592a582a59875a265809490637063817287ba86ba85ba65baa6b976b9b7a9b5a993a7a3b582b5) = box5125_8_gram15_run32 :=
  run_from_eq row5125Orientation.signs 8 30 0x109491849084807481728072407280628271403198ba74b943b993a7b487b396a396429687b592a582a59875a265809490637063817287ba86ba85ba65baa6b976b9b7a9b5a993a7a3b582b5 box5125_8_gram15_run0_eq (run_from_eq row5125Orientation.signs 8 22 0x109491849084807481728072407280628271403198ba74b943b993a7b487b396a396429687b592a582a59875a265809490637063817287ba86ba85ba box5125_8_gram15_run8_eq (run_from_eq row5125Orientation.signs 8 14 0x109491849084807481728072407280628271403198ba74b943b993a7b487b396a396429687b592a582a59875 box5125_8_gram15_run16_eq (run_from_eq row5125Orientation.signs 8 6 0x109491849084807481728072407280628271403198ba74b943b993a7 box5125_8_gram15_run24_eq (box5125_8_gram15_run32_eq))))

def box5125_8_gram15 : Tree 12 := .close 38 0x109491849084807481728072407280628271403198ba74b943b993a7b487b396a396429687b592a582a59875a265809490637063817287ba86ba85ba65baa6b976b9b7a9b5a993a7a3b582b5
private theorem box5125_8_gram15_checked : box5125_8_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box5125_8_gram15_run (by decide +kernel)

private def box5125_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram14_right.bind (run row5125Orientation.signs 8 0xb0747064647340634031431064b943b9b4a9a4b893b740b7b076b07276b974b9b7a9b4a9a4b8b063b253))).map Grid.toRows)
private def box5125_8_gram16_run0 : Option (Grid 12) := box5125_8_gram16_run0Rows.map Grid.ofRows
private theorem box5125_8_gram16_run0_eq : (box5125_8_gram14_right.bind (run row5125Orientation.signs 8 0xb0747064647340634031431064b943b9b4a9a4b893b740b7b076b07276b974b9b7a9b4a9a4b8b063b253)) = box5125_8_gram16_run0 := by decide +kernel

private def box5125_8_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram16_run0.bind (run row5125Orientation.signs 8 0xb0747064647340634031431064b943b9b4a9a4b893b740b7b076))).map Grid.toRows)
private def box5125_8_gram16_run8 : Option (Grid 12) := box5125_8_gram16_run8Rows.map Grid.ofRows
private theorem box5125_8_gram16_run8_eq : (box5125_8_gram16_run0.bind (run row5125Orientation.signs 8 0xb0747064647340634031431064b943b9b4a9a4b893b740b7b076)) = box5125_8_gram16_run8 := by decide +kernel

private def box5125_8_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram16_run8.bind (run row5125Orientation.signs 5 0xb0747064647340634031))).map Grid.toRows)
private def box5125_8_gram16_run16 : Option (Grid 12) := box5125_8_gram16_run16Rows.map Grid.ofRows
private theorem box5125_8_gram16_run16_eq : (box5125_8_gram16_run8.bind (run row5125Orientation.signs 5 0xb0747064647340634031)) = box5125_8_gram16_run16 := by decide +kernel

private theorem box5125_8_gram16_run : box5125_8_gram14_right.bind (run row5125Orientation.signs 21 0xb0747064647340634031431064b943b9b4a9a4b893b740b7b076b07276b974b9b7a9b4a9a4b8b063b253) = box5125_8_gram16_run16 :=
  run_from_eq row5125Orientation.signs 8 13 0xb0747064647340634031431064b943b9b4a9a4b893b740b7b076b07276b974b9b7a9b4a9a4b8b063b253 box5125_8_gram16_run0_eq (run_from_eq row5125Orientation.signs 8 5 0xb0747064647340634031431064b943b9b4a9a4b893b740b7b076 box5125_8_gram16_run8_eq (box5125_8_gram16_run16_eq))

def box5125_8_gram16 : Tree 12 := .close 21 0xb0747064647340634031431064b943b9b4a9a4b893b740b7b076b07276b974b9b7a9b4a9a4b8b063b253
private theorem box5125_8_gram16_checked : box5125_8_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box5125_8_gram16_run (by decide +kernel)

def box5125_8_gram14 : Tree 12 := .split 20 0xb39693a7a39693a7a39693a7a396403193a7a39693a7a396437193a7a396716376b964b993a7a396 10 11 (76754071916277) box5125_8_gram15 box5125_8_gram16
private theorem box5125_8_gram14_checked : box5125_8_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box5125_8_gram14_run box5125_8_gram14_left_eq box5125_8_gram14_right_eq box5125_8_gram15_checked box5125_8_gram16_checked

def box5125_8_gram12 : Tree 12 := .split 21 0x93b7b39693b7b39693b7b39693b7b39693b7b396b36593b7b39693b7987587b585baa6b9b7a9b5a9b4a9 6 9 (-91561698861648) box5125_8_gram13 box5125_8_gram14
private theorem box5125_8_gram12_checked : box5125_8_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box5125_8_gram12_run box5125_8_gram12_left_eq box5125_8_gram12_right_eq box5125_8_gram13_checked box5125_8_gram14_checked

def box5125_8_gram10 : Tree 12 := .split 2 0xa697a695 10 11 (58579726076882) box5125_8_gram11 box5125_8_gram12
private theorem box5125_8_gram10_checked : box5125_8_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_8_gram10_run box5125_8_gram10_left_eq box5125_8_gram10_right_eq box5125_8_gram11_checked box5125_8_gram12_checked

private def box5125_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram9_right.bind (run row5125Orientation.signs 4 0xa196a6b9a6979163))).map Grid.toRows)
private def box5125_8_gram17_run0 : Option (Grid 12) := box5125_8_gram17_run0Rows.map Grid.ofRows
private theorem box5125_8_gram17_run0_eq : (box5125_8_gram9_right.bind (run row5125Orientation.signs 4 0xa196a6b9a6979163)) = box5125_8_gram17_run0 := by decide +kernel

private theorem box5125_8_gram17_run : box5125_8_gram9_right.bind (run row5125Orientation.signs 4 0xa196a6b9a6979163) = box5125_8_gram17_run0 :=
  box5125_8_gram17_run0_eq

private def box5125_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram17_run0 0 0 10 11 (58579726076882) false).map Grid.toRows)
private def box5125_8_gram17_left : Option (Grid 12) := box5125_8_gram17_leftRows.map Grid.ofRows
private theorem box5125_8_gram17_left_eq : splitChild? row5125Orientation.signs box5125_8_gram17_run0 0 0 10 11 (58579726076882) false = box5125_8_gram17_left := by decide +kernel

private def box5125_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram17_run0 0 0 10 11 (58579726076882) true).map Grid.toRows)
private def box5125_8_gram17_right : Option (Grid 12) := box5125_8_gram17_rightRows.map Grid.ofRows
private theorem box5125_8_gram17_right_eq : splitChild? row5125Orientation.signs box5125_8_gram17_run0 0 0 10 11 (58579726076882) true = box5125_8_gram17_right := by decide +kernel

private def box5125_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram17_left.bind (run row5125Orientation.signs 7 0x54a9a4b974b993b7b487b7a9b5a9))).map Grid.toRows)
private def box5125_8_gram18_run0 : Option (Grid 12) := box5125_8_gram18_run0Rows.map Grid.ofRows
private theorem box5125_8_gram18_run0_eq : (box5125_8_gram17_left.bind (run row5125Orientation.signs 7 0x54a9a4b974b993b7b487b7a9b5a9)) = box5125_8_gram18_run0 := by decide +kernel

private theorem box5125_8_gram18_run : box5125_8_gram17_left.bind (run row5125Orientation.signs 7 0x54a9a4b974b993b7b487b7a9b5a9) = box5125_8_gram18_run0 :=
  box5125_8_gram18_run0_eq

private def box5125_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram18_run0 0 0 6 9 (-45341255885944) false).map Grid.toRows)
private def box5125_8_gram18_left : Option (Grid 12) := box5125_8_gram18_leftRows.map Grid.ofRows
private theorem box5125_8_gram18_left_eq : splitChild? row5125Orientation.signs box5125_8_gram18_run0 0 0 6 9 (-45341255885944) false = box5125_8_gram18_left := by decide +kernel

private def box5125_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram18_run0 0 0 6 9 (-45341255885944) true).map Grid.toRows)
private def box5125_8_gram18_right : Option (Grid 12) := box5125_8_gram18_rightRows.map Grid.ofRows
private theorem box5125_8_gram18_right_eq : splitChild? row5125Orientation.signs box5125_8_gram18_run0 0 0 6 9 (-45341255885944) true = box5125_8_gram18_right := by decide +kernel

private def box5125_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram18_left.bind (run row5125Orientation.signs 8 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396a396b165b194a693b25351ba93a791a6b396a396b176a693b15393a7b396a396b265b194519465a9b1a993a791a6a396a1966473a6b976b964b993b7b3969163))).map Grid.toRows)
private def box5125_8_gram19_run0 : Option (Grid 12) := box5125_8_gram19_run0Rows.map Grid.ofRows
private theorem box5125_8_gram19_run0_eq : (box5125_8_gram18_left.bind (run row5125Orientation.signs 8 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396a396b165b194a693b25351ba93a791a6b396a396b176a693b15393a7b396a396b265b194519465a9b1a993a791a6a396a1966473a6b976b964b993b7b3969163)) = box5125_8_gram19_run0 := by decide +kernel

private def box5125_8_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram19_run0.bind (run row5125Orientation.signs 8 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396a396b165b194a693b25351ba93a791a6b396a396b176a693b15393a7b396a396b265b194519465a9b1a993a791a6a396))).map Grid.toRows)
private def box5125_8_gram19_run8 : Option (Grid 12) := box5125_8_gram19_run8Rows.map Grid.ofRows
private theorem box5125_8_gram19_run8_eq : (box5125_8_gram19_run0.bind (run row5125Orientation.signs 8 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396a396b165b194a693b25351ba93a791a6b396a396b176a693b15393a7b396a396b265b194519465a9b1a993a791a6a396)) = box5125_8_gram19_run8 := by decide +kernel

private def box5125_8_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram19_run8.bind (run row5125Orientation.signs 8 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396a396b165b194a693b25351ba93a791a6b396a396b176a693b15393a7b396a396))).map Grid.toRows)
private def box5125_8_gram19_run16 : Option (Grid 12) := box5125_8_gram19_run16Rows.map Grid.ofRows
private theorem box5125_8_gram19_run16_eq : (box5125_8_gram19_run8.bind (run row5125Orientation.signs 8 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396a396b165b194a693b25351ba93a791a6b396a396b176a693b15393a7b396a396)) = box5125_8_gram19_run16 := by decide +kernel

private def box5125_8_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram19_run16.bind (run row5125Orientation.signs 8 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396a396b165b194a693b25351ba93a791a6))).map Grid.toRows)
private def box5125_8_gram19_run24 : Option (Grid 12) := box5125_8_gram19_run24Rows.map Grid.ofRows
private theorem box5125_8_gram19_run24_eq : (box5125_8_gram19_run16.bind (run row5125Orientation.signs 8 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396a396b165b194a693b25351ba93a791a6)) = box5125_8_gram19_run24 := by decide +kernel

private def box5125_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram19_run24.bind (run row5125Orientation.signs 8 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396))).map Grid.toRows)
private def box5125_8_gram19_run32 : Option (Grid 12) := box5125_8_gram19_run32Rows.map Grid.ofRows
private theorem box5125_8_gram19_run32_eq : (box5125_8_gram19_run24.bind (run row5125Orientation.signs 8 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396)) = box5125_8_gram19_run32 := by decide +kernel

private def box5125_8_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram19_run32.bind (run row5125Orientation.signs 8 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693))).map Grid.toRows)
private def box5125_8_gram19_run40 : Option (Grid 12) := box5125_8_gram19_run40Rows.map Grid.ofRows
private theorem box5125_8_gram19_run40_eq : (box5125_8_gram19_run32.bind (run row5125Orientation.signs 8 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693)) = box5125_8_gram19_run40 := by decide +kernel

private def box5125_8_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram19_run40.bind (run row5125Orientation.signs 8 0x321032b521b5b1945194915451b25461b261b351b2516521213051ba))).map Grid.toRows)
private def box5125_8_gram19_run48 : Option (Grid 12) := box5125_8_gram19_run48Rows.map Grid.ofRows
private theorem box5125_8_gram19_run48_eq : (box5125_8_gram19_run40.bind (run row5125Orientation.signs 8 0x321032b521b5b1945194915451b25461b261b351b2516521213051ba)) = box5125_8_gram19_run48 := by decide +kernel

private def box5125_8_gram19_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram19_run48.bind (run row5125Orientation.signs 6 0x321032b521b5b19451949154))).map Grid.toRows)
private def box5125_8_gram19_run56 : Option (Grid 12) := box5125_8_gram19_run56Rows.map Grid.ofRows
private theorem box5125_8_gram19_run56_eq : (box5125_8_gram19_run48.bind (run row5125Orientation.signs 6 0x321032b521b5b19451949154)) = box5125_8_gram19_run56 := by decide +kernel

private theorem box5125_8_gram19_run : box5125_8_gram18_left.bind (run row5125Orientation.signs 62 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396a396b165b194a693b25351ba93a791a6b396a396b176a693b15393a7b396a396b265b194519465a9b1a993a791a6a396a1966473a6b976b964b993b7b3969163) = box5125_8_gram19_run56 :=
  run_from_eq row5125Orientation.signs 8 54 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396a396b165b194a693b25351ba93a791a6b396a396b176a693b15393a7b396a396b265b194519465a9b1a993a791a6a396a1966473a6b976b964b993b7b3969163 box5125_8_gram19_run0_eq (run_from_eq row5125Orientation.signs 8 46 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396a396b165b194a693b25351ba93a791a6b396a396b176a693b15393a7b396a396b265b194519465a9b1a993a791a6a396 box5125_8_gram19_run8_eq (run_from_eq row5125Orientation.signs 8 38 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396a396b165b194a693b25351ba93a791a6b396a396b176a693b15393a7b396a396 box5125_8_gram19_run16_eq (run_from_eq row5125Orientation.signs 8 30 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396a396b165b194a693b25351ba93a791a6 box5125_8_gram19_run24_eq (run_from_eq row5125Orientation.signs 8 22 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396 box5125_8_gram19_run32_eq (run_from_eq row5125Orientation.signs 8 14 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693 box5125_8_gram19_run40_eq (run_from_eq row5125Orientation.signs 8 6 0x321032b521b5b1945194915451b25461b261b351b2516521213051ba box5125_8_gram19_run48_eq (box5125_8_gram19_run56_eq)))))))

def box5125_8_gram19 : Tree 12 := .close 62 0x321032b521b5b1945194915451b25461b261b351b2516521213051bab1a691a6b39632b5a1b5b1949154a693b25351b2b26151ba93a7b1a691a6b396a396b165b194a693b25351ba93a791a6b396a396b176a693b15393a7b396a396b265b194519465a9b1a993a791a6a396a1966473a6b976b964b993b7b3969163
private theorem box5125_8_gram19_checked : box5125_8_gram19.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box5125_8_gram19_run (by decide +kernel)

private def box5125_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram18_right.bind (run row5125Orientation.signs 8 0x30626052503151a7a175715371435162437165a951a7617371635163a6b976b965b9a697))).map Grid.toRows)
private def box5125_8_gram20_run0 : Option (Grid 12) := box5125_8_gram20_run0Rows.map Grid.ofRows
private theorem box5125_8_gram20_run0_eq : (box5125_8_gram18_right.bind (run row5125Orientation.signs 8 0x30626052503151a7a175715371435162437165a951a7617371635163a6b976b965b9a697)) = box5125_8_gram20_run0 := by decide +kernel

private def box5125_8_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram20_run0.bind (run row5125Orientation.signs 8 0x30626052503151a7a175715371435162437165a9))).map Grid.toRows)
private def box5125_8_gram20_run8 : Option (Grid 12) := box5125_8_gram20_run8Rows.map Grid.ofRows
private theorem box5125_8_gram20_run8_eq : (box5125_8_gram20_run0.bind (run row5125Orientation.signs 8 0x30626052503151a7a175715371435162437165a9)) = box5125_8_gram20_run8 := by decide +kernel

private def box5125_8_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram20_run8.bind (run row5125Orientation.signs 2 0x30626052))).map Grid.toRows)
private def box5125_8_gram20_run16 : Option (Grid 12) := box5125_8_gram20_run16Rows.map Grid.ofRows
private theorem box5125_8_gram20_run16_eq : (box5125_8_gram20_run8.bind (run row5125Orientation.signs 2 0x30626052)) = box5125_8_gram20_run16 := by decide +kernel

private theorem box5125_8_gram20_run : box5125_8_gram18_right.bind (run row5125Orientation.signs 18 0x30626052503151a7a175715371435162437165a951a7617371635163a6b976b965b9a697) = box5125_8_gram20_run16 :=
  run_from_eq row5125Orientation.signs 8 10 0x30626052503151a7a175715371435162437165a951a7617371635163a6b976b965b9a697 box5125_8_gram20_run0_eq (run_from_eq row5125Orientation.signs 8 2 0x30626052503151a7a175715371435162437165a9 box5125_8_gram20_run8_eq (box5125_8_gram20_run16_eq))

def box5125_8_gram20 : Tree 12 := .close 18 0x30626052503151a7a175715371435162437165a951a7617371635163a6b976b965b9a697
private theorem box5125_8_gram20_checked : box5125_8_gram20.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box5125_8_gram20_run (by decide +kernel)

def box5125_8_gram18 : Tree 12 := .split 7 0x54a9a4b974b993b7b487b7a9b5a9 6 9 (-45341255885944) box5125_8_gram19 box5125_8_gram20
private theorem box5125_8_gram18_checked : box5125_8_gram18.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box5125_8_gram18_run box5125_8_gram18_left_eq box5125_8_gram18_right_eq box5125_8_gram19_checked box5125_8_gram20_checked

private def box5125_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram17_right.bind (run row5125Orientation.signs 8 0x326164314031213061737143437132616173716385baa6b976b9b7a9b5a9b4a9b1a9))).map Grid.toRows)
private def box5125_8_gram21_run0 : Option (Grid 12) := box5125_8_gram21_run0Rows.map Grid.ofRows
private theorem box5125_8_gram21_run0_eq : (box5125_8_gram17_right.bind (run row5125Orientation.signs 8 0x326164314031213061737143437132616173716385baa6b976b9b7a9b5a9b4a9b1a9)) = box5125_8_gram21_run0 := by decide +kernel

private def box5125_8_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram21_run0.bind (run row5125Orientation.signs 8 0x326164314031213061737143437132616173))).map Grid.toRows)
private def box5125_8_gram21_run8 : Option (Grid 12) := box5125_8_gram21_run8Rows.map Grid.ofRows
private theorem box5125_8_gram21_run8_eq : (box5125_8_gram21_run0.bind (run row5125Orientation.signs 8 0x326164314031213061737143437132616173)) = box5125_8_gram21_run8 := by decide +kernel

private def box5125_8_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram21_run8.bind (run row5125Orientation.signs 1 0x3261))).map Grid.toRows)
private def box5125_8_gram21_run16 : Option (Grid 12) := box5125_8_gram21_run16Rows.map Grid.ofRows
private theorem box5125_8_gram21_run16_eq : (box5125_8_gram21_run8.bind (run row5125Orientation.signs 1 0x3261)) = box5125_8_gram21_run16 := by decide +kernel

private theorem box5125_8_gram21_run : box5125_8_gram17_right.bind (run row5125Orientation.signs 17 0x326164314031213061737143437132616173716385baa6b976b9b7a9b5a9b4a9b1a9) = box5125_8_gram21_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0x326164314031213061737143437132616173716385baa6b976b9b7a9b5a9b4a9b1a9 box5125_8_gram21_run0_eq (run_from_eq row5125Orientation.signs 8 1 0x326164314031213061737143437132616173 box5125_8_gram21_run8_eq (box5125_8_gram21_run16_eq))

private def box5125_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram21_run16 0 0 6 9 (-45341255885944) false).map Grid.toRows)
private def box5125_8_gram21_left : Option (Grid 12) := box5125_8_gram21_leftRows.map Grid.ofRows
private theorem box5125_8_gram21_left_eq : splitChild? row5125Orientation.signs box5125_8_gram21_run16 0 0 6 9 (-45341255885944) false = box5125_8_gram21_left := by decide +kernel

private def box5125_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram21_run16 0 0 6 9 (-45341255885944) true).map Grid.toRows)
private def box5125_8_gram21_right : Option (Grid 12) := box5125_8_gram21_rightRows.map Grid.ofRows
private theorem box5125_8_gram21_right_eq : splitChild? row5125Orientation.signs box5125_8_gram21_run16 0 0 6 9 (-45341255885944) true = box5125_8_gram21_right := by decide +kernel

private def box5125_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram21_left.bind (run row5125Orientation.signs 8 0x81b5b18481b5b184816586b56521421051a7a697a196b1765163926176212130321064b965a9a69791633261762121303210))).map Grid.toRows)
private def box5125_8_gram22_run0 : Option (Grid 12) := box5125_8_gram22_run0Rows.map Grid.ofRows
private theorem box5125_8_gram22_run0_eq : (box5125_8_gram21_left.bind (run row5125Orientation.signs 8 0x81b5b18481b5b184816586b56521421051a7a697a196b1765163926176212130321064b965a9a69791633261762121303210)) = box5125_8_gram22_run0 := by decide +kernel

private def box5125_8_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram22_run0.bind (run row5125Orientation.signs 8 0x81b5b18481b5b184816586b56521421051a7a697a196b17651639261762121303210))).map Grid.toRows)
private def box5125_8_gram22_run8 : Option (Grid 12) := box5125_8_gram22_run8Rows.map Grid.ofRows
private theorem box5125_8_gram22_run8_eq : (box5125_8_gram22_run0.bind (run row5125Orientation.signs 8 0x81b5b18481b5b184816586b56521421051a7a697a196b17651639261762121303210)) = box5125_8_gram22_run8 := by decide +kernel

private def box5125_8_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram22_run8.bind (run row5125Orientation.signs 8 0x81b5b18481b5b184816586b56521421051a7))).map Grid.toRows)
private def box5125_8_gram22_run16 : Option (Grid 12) := box5125_8_gram22_run16Rows.map Grid.ofRows
private theorem box5125_8_gram22_run16_eq : (box5125_8_gram22_run8.bind (run row5125Orientation.signs 8 0x81b5b18481b5b184816586b56521421051a7)) = box5125_8_gram22_run16 := by decide +kernel

private def box5125_8_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram22_run16.bind (run row5125Orientation.signs 1 0x81b5))).map Grid.toRows)
private def box5125_8_gram22_run24 : Option (Grid 12) := box5125_8_gram22_run24Rows.map Grid.ofRows
private theorem box5125_8_gram22_run24_eq : (box5125_8_gram22_run16.bind (run row5125Orientation.signs 1 0x81b5)) = box5125_8_gram22_run24 := by decide +kernel

private theorem box5125_8_gram22_run : box5125_8_gram21_left.bind (run row5125Orientation.signs 25 0x81b5b18481b5b184816586b56521421051a7a697a196b1765163926176212130321064b965a9a69791633261762121303210) = box5125_8_gram22_run24 :=
  run_from_eq row5125Orientation.signs 8 17 0x81b5b18481b5b184816586b56521421051a7a697a196b1765163926176212130321064b965a9a69791633261762121303210 box5125_8_gram22_run0_eq (run_from_eq row5125Orientation.signs 8 9 0x81b5b18481b5b184816586b56521421051a7a697a196b17651639261762121303210 box5125_8_gram22_run8_eq (run_from_eq row5125Orientation.signs 8 1 0x81b5b18481b5b184816586b56521421051a7 box5125_8_gram22_run16_eq (box5125_8_gram22_run24_eq)))

private def box5125_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram22_run24 0 0 10 11 (76754071916277) false).map Grid.toRows)
private def box5125_8_gram22_left : Option (Grid 12) := box5125_8_gram22_leftRows.map Grid.ofRows
private theorem box5125_8_gram22_left_eq : splitChild? row5125Orientation.signs box5125_8_gram22_run24 0 0 10 11 (76754071916277) false = box5125_8_gram22_left := by decide +kernel

private def box5125_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_8_gram22_run24 0 0 10 11 (76754071916277) true).map Grid.toRows)
private def box5125_8_gram22_right : Option (Grid 12) := box5125_8_gram22_rightRows.map Grid.ofRows
private theorem box5125_8_gram22_right_eq : splitChild? row5125Orientation.signs box5125_8_gram22_run24 0 0 10 11 (76754071916277) true = box5125_8_gram22_right := by decide +kernel

private def box5125_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram22_left.bind (run row5125Orientation.signs 8 0x61a9a1b8b1a8b196a196819686b581949184652198ba51bab1a6a19681b59875b184917487ba85baa6b974b9b7a9b5a981b5b184))).map Grid.toRows)
private def box5125_8_gram23_run0 : Option (Grid 12) := box5125_8_gram23_run0Rows.map Grid.ofRows
private theorem box5125_8_gram23_run0_eq : (box5125_8_gram22_left.bind (run row5125Orientation.signs 8 0x61a9a1b8b1a8b196a196819686b581949184652198ba51bab1a6a19681b59875b184917487ba85baa6b974b9b7a9b5a981b5b184)) = box5125_8_gram23_run0 := by decide +kernel

private def box5125_8_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram23_run0.bind (run row5125Orientation.signs 8 0x61a9a1b8b1a8b196a196819686b581949184652198ba51bab1a6a19681b59875b1849174))).map Grid.toRows)
private def box5125_8_gram23_run8 : Option (Grid 12) := box5125_8_gram23_run8Rows.map Grid.ofRows
private theorem box5125_8_gram23_run8_eq : (box5125_8_gram23_run0.bind (run row5125Orientation.signs 8 0x61a9a1b8b1a8b196a196819686b581949184652198ba51bab1a6a19681b59875b1849174)) = box5125_8_gram23_run8 := by decide +kernel

private def box5125_8_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram23_run8.bind (run row5125Orientation.signs 8 0x61a9a1b8b1a8b196a196819686b5819491846521))).map Grid.toRows)
private def box5125_8_gram23_run16 : Option (Grid 12) := box5125_8_gram23_run16Rows.map Grid.ofRows
private theorem box5125_8_gram23_run16_eq : (box5125_8_gram23_run8.bind (run row5125Orientation.signs 8 0x61a9a1b8b1a8b196a196819686b5819491846521)) = box5125_8_gram23_run16 := by decide +kernel

private def box5125_8_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram23_run16.bind (run row5125Orientation.signs 2 0x61a9a1b8))).map Grid.toRows)
private def box5125_8_gram23_run24 : Option (Grid 12) := box5125_8_gram23_run24Rows.map Grid.ofRows
private theorem box5125_8_gram23_run24_eq : (box5125_8_gram23_run16.bind (run row5125Orientation.signs 2 0x61a9a1b8)) = box5125_8_gram23_run24 := by decide +kernel

private theorem box5125_8_gram23_run : box5125_8_gram22_left.bind (run row5125Orientation.signs 26 0x61a9a1b8b1a8b196a196819686b581949184652198ba51bab1a6a19681b59875b184917487ba85baa6b974b9b7a9b5a981b5b184) = box5125_8_gram23_run24 :=
  run_from_eq row5125Orientation.signs 8 18 0x61a9a1b8b1a8b196a196819686b581949184652198ba51bab1a6a19681b59875b184917487ba85baa6b974b9b7a9b5a981b5b184 box5125_8_gram23_run0_eq (run_from_eq row5125Orientation.signs 8 10 0x61a9a1b8b1a8b196a196819686b581949184652198ba51bab1a6a19681b59875b1849174 box5125_8_gram23_run8_eq (run_from_eq row5125Orientation.signs 8 2 0x61a9a1b8b1a8b196a196819686b5819491846521 box5125_8_gram23_run16_eq (box5125_8_gram23_run24_eq)))

def box5125_8_gram23 : Tree 12 := .close 26 0x61a9a1b8b1a8b196a196819686b581949184652198ba51bab1a6a19681b59875b184917487ba85baa6b974b9b7a9b5a981b5b184
private theorem box5125_8_gram23_checked : box5125_8_gram23.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box5125_8_gram23_run (by decide +kernel)

private def box5125_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram22_right.bind (run row5125Orientation.signs 8 0x64707640642064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8))).map Grid.toRows)
private def box5125_8_gram24_run0 : Option (Grid 12) := box5125_8_gram24_run0Rows.map Grid.ofRows
private theorem box5125_8_gram24_run0_eq : (box5125_8_gram22_right.bind (run row5125Orientation.signs 8 0x64707640642064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8)) = box5125_8_gram24_run0 := by decide +kernel

private def box5125_8_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram24_run0.bind (run row5125Orientation.signs 8 0x64707640642064a9a4b842b740764295b265607476b9))).map Grid.toRows)
private def box5125_8_gram24_run8 : Option (Grid 12) := box5125_8_gram24_run8Rows.map Grid.ofRows
private theorem box5125_8_gram24_run8_eq : (box5125_8_gram24_run0.bind (run row5125Orientation.signs 8 0x64707640642064a9a4b842b740764295b265607476b9)) = box5125_8_gram24_run8 := by decide +kernel

private def box5125_8_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram24_run8.bind (run row5125Orientation.signs 3 0x647076406420))).map Grid.toRows)
private def box5125_8_gram24_run16 : Option (Grid 12) := box5125_8_gram24_run16Rows.map Grid.ofRows
private theorem box5125_8_gram24_run16_eq : (box5125_8_gram24_run8.bind (run row5125Orientation.signs 3 0x647076406420)) = box5125_8_gram24_run16 := by decide +kernel

private theorem box5125_8_gram24_run : box5125_8_gram22_right.bind (run row5125Orientation.signs 19 0x64707640642064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8) = box5125_8_gram24_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0x64707640642064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8 box5125_8_gram24_run0_eq (run_from_eq row5125Orientation.signs 8 3 0x64707640642064a9a4b842b740764295b265607476b9 box5125_8_gram24_run8_eq (box5125_8_gram24_run16_eq))

def box5125_8_gram24 : Tree 12 := .close 19 0x64707640642064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8
private theorem box5125_8_gram24_checked : box5125_8_gram24.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box5125_8_gram24_run (by decide +kernel)

def box5125_8_gram22 : Tree 12 := .split 25 0x81b5b18481b5b184816586b56521421051a7a697a196b1765163926176212130321064b965a9a69791633261762121303210 10 11 (76754071916277) box5125_8_gram23 box5125_8_gram24
private theorem box5125_8_gram22_checked : box5125_8_gram22.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box5125_8_gram22_run box5125_8_gram22_left_eq box5125_8_gram22_right_eq box5125_8_gram23_checked box5125_8_gram24_checked

private def box5125_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram21_right.bind (run row5125Orientation.signs 7 0x71a5a1757162516276b965b951a7))).map Grid.toRows)
private def box5125_8_gram25_run0 : Option (Grid 12) := box5125_8_gram25_run0Rows.map Grid.ofRows
private theorem box5125_8_gram25_run0_eq : (box5125_8_gram21_right.bind (run row5125Orientation.signs 7 0x71a5a1757162516276b965b951a7)) = box5125_8_gram25_run0 := by decide +kernel

private theorem box5125_8_gram25_run : box5125_8_gram21_right.bind (run row5125Orientation.signs 7 0x71a5a1757162516276b965b951a7) = box5125_8_gram25_run0 :=
  box5125_8_gram25_run0_eq

def box5125_8_gram25 : Tree 12 := .close 7 0x71a5a1757162516276b965b951a7
private theorem box5125_8_gram25_checked : box5125_8_gram25.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box5125_8_gram25_run (by decide +kernel)

def box5125_8_gram21 : Tree 12 := .split 17 0x326164314031213061737143437132616173716385baa6b976b9b7a9b5a9b4a9b1a9 6 9 (-45341255885944) box5125_8_gram22 box5125_8_gram25
private theorem box5125_8_gram21_checked : box5125_8_gram21.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box5125_8_gram21_run box5125_8_gram21_left_eq box5125_8_gram21_right_eq box5125_8_gram22_checked box5125_8_gram25_checked

def box5125_8_gram17 : Tree 12 := .split 4 0xa196a6b9a6979163 10 11 (58579726076882) box5125_8_gram18 box5125_8_gram21
private theorem box5125_8_gram17_checked : box5125_8_gram17.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_8_gram17_run box5125_8_gram17_left_eq box5125_8_gram17_right_eq box5125_8_gram18_checked box5125_8_gram21_checked

def box5125_8_gram9 : Tree 12 := .split 1 0xb7a5 6 9 (-68451477373796) box5125_8_gram10 box5125_8_gram17
private theorem box5125_8_gram9_checked : box5125_8_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_8_gram9_run box5125_8_gram9_left_eq box5125_8_gram9_right_eq box5125_8_gram10_checked box5125_8_gram17_checked

private def box5125_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram8_right.bind (run row5125Orientation.signs 8 0x21744253713232414320429554a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_8_gram26_run0 : Option (Grid 12) := box5125_8_gram26_run0Rows.map Grid.ofRows
private theorem box5125_8_gram26_run0_eq : (box5125_8_gram8_right.bind (run row5125Orientation.signs 8 0x21744253713232414320429554a9a4b854b7ba75b7a9b4a9)) = box5125_8_gram26_run0 := by decide +kernel

private def box5125_8_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_8_gram26_run0.bind (run row5125Orientation.signs 4 0x2174425371323241))).map Grid.toRows)
private def box5125_8_gram26_run8 : Option (Grid 12) := box5125_8_gram26_run8Rows.map Grid.ofRows
private theorem box5125_8_gram26_run8_eq : (box5125_8_gram26_run0.bind (run row5125Orientation.signs 4 0x2174425371323241)) = box5125_8_gram26_run8 := by decide +kernel

private theorem box5125_8_gram26_run : box5125_8_gram8_right.bind (run row5125Orientation.signs 12 0x21744253713232414320429554a9a4b854b7ba75b7a9b4a9) = box5125_8_gram26_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x21744253713232414320429554a9a4b854b7ba75b7a9b4a9 box5125_8_gram26_run0_eq (box5125_8_gram26_run8_eq)

def box5125_8_gram26 : Tree 12 := .close 12 0x21744253713232414320429554a9a4b854b7ba75b7a9b4a9
private theorem box5125_8_gram26_checked : box5125_8_gram26.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_8_gram26_run (by decide +kernel)

def box5125_8_gram8 : Tree 12 := .split 18 0x421032102130321060323261762121303210326121303210326121303210326121303210 10 11 (94928417755673) box5125_8_gram9 box5125_8_gram26
private theorem box5125_8_gram8_checked : box5125_8_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_8_gram8_run box5125_8_gram8_left_eq box5125_8_gram8_right_eq box5125_8_gram9_checked box5125_8_gram26_checked

def box5125_8_gram0 : Tree 12 := .split 12 0x32614031213032107143437132612130b4a9a17451637143 6 9 (-114671920349500) box5125_8_gram1 box5125_8_gram8
private theorem box5125_8_gram0_checked : box5125_8_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_8_start = true :=
  Tree.checkToFrom_split_eq box5125_8_gram0_run box5125_8_gram0_left_eq box5125_8_gram0_right_eq box5125_8_gram1_checked box5125_8_gram8_checked

def box5125_8 : CoherenceTree 12 := .box box5125_8_gram0

theorem box5125_8_checked : box5125_8.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box5125_8_gram0)
    box5125_8_start_eq box5125_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
