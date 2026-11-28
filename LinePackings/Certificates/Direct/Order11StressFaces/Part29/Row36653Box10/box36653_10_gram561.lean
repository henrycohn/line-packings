module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_10_gram561_run : box36653_10_gram519_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram519_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram519_right

private def box36653_10_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram519_right 0 0 0 5 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram561_left : Option (Grid 11) := box36653_10_gram561_leftRows.map Grid.ofRows
private theorem box36653_10_gram561_left_eq : splitChild? row36653Orientation.signs box36653_10_gram519_right 0 0 0 5 (173895602054986) false = box36653_10_gram561_left := by decide +kernel

private def box36653_10_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram519_right 0 0 0 5 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram561_right : Option (Grid 11) := box36653_10_gram561_rightRows.map Grid.ofRows
private theorem box36653_10_gram561_right_eq : splitChild? row36653Orientation.signs box36653_10_gram519_right 0 0 0 5 (173895602054986) true = box36653_10_gram561_right := by decide +kernel

private def box36653_10_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram561_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_10_gram562_run0 : Option (Grid 11) := box36653_10_gram562_run0Rows.map Grid.ofRows
private theorem box36653_10_gram562_run0_eq : (box36653_10_gram561_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_10_gram562_run0 := by decide +kernel

private theorem box36653_10_gram562_run : box36653_10_gram561_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_10_gram562_run0 :=
  box36653_10_gram562_run0_eq

private def box36653_10_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram562_run0 0 0 5 8 (-23591716447108) false).map Grid.toRows)
private def box36653_10_gram562_left : Option (Grid 11) := box36653_10_gram562_leftRows.map Grid.ofRows
private theorem box36653_10_gram562_left_eq : splitChild? row36653Orientation.signs box36653_10_gram562_run0 0 0 5 8 (-23591716447108) false = box36653_10_gram562_left := by decide +kernel

private def box36653_10_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram562_run0 0 0 5 8 (-23591716447108) true).map Grid.toRows)
private def box36653_10_gram562_right : Option (Grid 11) := box36653_10_gram562_rightRows.map Grid.ofRows
private theorem box36653_10_gram562_right_eq : splitChild? row36653Orientation.signs box36653_10_gram562_run0 0 0 5 8 (-23591716447108) true = box36653_10_gram562_right := by decide +kernel

private theorem box36653_10_gram563_run : box36653_10_gram562_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram562_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram562_left

private def box36653_10_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram562_left 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram563_left : Option (Grid 11) := box36653_10_gram563_leftRows.map Grid.ofRows
private theorem box36653_10_gram563_left_eq : splitChild? row36653Orientation.signs box36653_10_gram562_left 0 0 0 8 (123794306852360) false = box36653_10_gram563_left := by decide +kernel

private def box36653_10_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram562_left 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram563_right : Option (Grid 11) := box36653_10_gram563_rightRows.map Grid.ofRows
private theorem box36653_10_gram563_right_eq : splitChild? row36653Orientation.signs box36653_10_gram562_left 0 0 0 8 (123794306852360) true = box36653_10_gram563_right := by decide +kernel

private def box36653_10_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram563_left.bind (run row36653Orientation.signs 8 0x53a8a3404385a05254a153805310421053a8a285a185a085a38440814380318082508150))).map Grid.toRows)
private def box36653_10_gram564_run0 : Option (Grid 11) := box36653_10_gram564_run0Rows.map Grid.ofRows
private theorem box36653_10_gram564_run0_eq : (box36653_10_gram563_left.bind (run row36653Orientation.signs 8 0x53a8a3404385a05254a153805310421053a8a285a185a085a38440814380318082508150)) = box36653_10_gram564_run0 := by decide +kernel

private def box36653_10_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram564_run0.bind (run row36653Orientation.signs 8 0x53a8a3404385a05254a153805310421053a8a285))).map Grid.toRows)
private def box36653_10_gram564_run8 : Option (Grid 11) := box36653_10_gram564_run8Rows.map Grid.ofRows
private theorem box36653_10_gram564_run8_eq : (box36653_10_gram564_run0.bind (run row36653Orientation.signs 8 0x53a8a3404385a05254a153805310421053a8a285)) = box36653_10_gram564_run8 := by decide +kernel

private def box36653_10_gram564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram564_run8.bind (run row36653Orientation.signs 2 0x53a8a340))).map Grid.toRows)
private def box36653_10_gram564_run16 : Option (Grid 11) := box36653_10_gram564_run16Rows.map Grid.ofRows
private theorem box36653_10_gram564_run16_eq : (box36653_10_gram564_run8.bind (run row36653Orientation.signs 2 0x53a8a340)) = box36653_10_gram564_run16 := by decide +kernel

private theorem box36653_10_gram564_run : box36653_10_gram563_left.bind (run row36653Orientation.signs 18 0x53a8a3404385a05254a153805310421053a8a285a185a085a38440814380318082508150) = box36653_10_gram564_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x53a8a3404385a05254a153805310421053a8a285a185a085a38440814380318082508150 box36653_10_gram564_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x53a8a3404385a05254a153805310421053a8a285 box36653_10_gram564_run8_eq (box36653_10_gram564_run16_eq))

private def box36653_10_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram564_run16 0 0 0 5 (161370278254329) false).map Grid.toRows)
private def box36653_10_gram564_left : Option (Grid 11) := box36653_10_gram564_leftRows.map Grid.ofRows
private theorem box36653_10_gram564_left_eq : splitChild? row36653Orientation.signs box36653_10_gram564_run16 0 0 0 5 (161370278254329) false = box36653_10_gram564_left := by decide +kernel

private def box36653_10_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram564_run16 0 0 0 5 (161370278254329) true).map Grid.toRows)
private def box36653_10_gram564_right : Option (Grid 11) := box36653_10_gram564_rightRows.map Grid.ofRows
private theorem box36653_10_gram564_right_eq : splitChild? row36653Orientation.signs box36653_10_gram564_run16 0 0 0 5 (161370278254329) true = box36653_10_gram564_right := by decide +kernel

private def box36653_10_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram564_left.bind (run row36653Orientation.signs 8 0x324143214380324042866453658240514231548082502150))).map Grid.toRows)
private def box36653_10_gram565_run0 : Option (Grid 11) := box36653_10_gram565_run0Rows.map Grid.ofRows
private theorem box36653_10_gram565_run0_eq : (box36653_10_gram564_left.bind (run row36653Orientation.signs 8 0x324143214380324042866453658240514231548082502150)) = box36653_10_gram565_run0 := by decide +kernel

private def box36653_10_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram565_run0.bind (run row36653Orientation.signs 4 0x3241432143803240))).map Grid.toRows)
private def box36653_10_gram565_run8 : Option (Grid 11) := box36653_10_gram565_run8Rows.map Grid.ofRows
private theorem box36653_10_gram565_run8_eq : (box36653_10_gram565_run0.bind (run row36653Orientation.signs 4 0x3241432143803240)) = box36653_10_gram565_run8 := by decide +kernel

private theorem box36653_10_gram565_run : box36653_10_gram564_left.bind (run row36653Orientation.signs 12 0x324143214380324042866453658240514231548082502150) = box36653_10_gram565_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x324143214380324042866453658240514231548082502150 box36653_10_gram565_run0_eq (box36653_10_gram565_run8_eq)

def box36653_10_gram565 : Tree 11 := .close 12 0x324143214380324042866453658240514231548082502150
private theorem box36653_10_gram565_checked : box36653_10_gram565.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram564_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram565_run (by decide +kernel)

private def box36653_10_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram564_right.bind (run row36653Orientation.signs 8 0x316231426132324143803240612042864385618464536582408153803180825081502150))).map Grid.toRows)
private def box36653_10_gram566_run0 : Option (Grid 11) := box36653_10_gram566_run0Rows.map Grid.ofRows
private theorem box36653_10_gram566_run0_eq : (box36653_10_gram564_right.bind (run row36653Orientation.signs 8 0x316231426132324143803240612042864385618464536582408153803180825081502150)) = box36653_10_gram566_run0 := by decide +kernel

private def box36653_10_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram566_run0.bind (run row36653Orientation.signs 8 0x3162314261323241438032406120428643856184))).map Grid.toRows)
private def box36653_10_gram566_run8 : Option (Grid 11) := box36653_10_gram566_run8Rows.map Grid.ofRows
private theorem box36653_10_gram566_run8_eq : (box36653_10_gram566_run0.bind (run row36653Orientation.signs 8 0x3162314261323241438032406120428643856184)) = box36653_10_gram566_run8 := by decide +kernel

private def box36653_10_gram566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram566_run8.bind (run row36653Orientation.signs 2 0x31623142))).map Grid.toRows)
private def box36653_10_gram566_run16 : Option (Grid 11) := box36653_10_gram566_run16Rows.map Grid.ofRows
private theorem box36653_10_gram566_run16_eq : (box36653_10_gram566_run8.bind (run row36653Orientation.signs 2 0x31623142)) = box36653_10_gram566_run16 := by decide +kernel

private theorem box36653_10_gram566_run : box36653_10_gram564_right.bind (run row36653Orientation.signs 18 0x316231426132324143803240612042864385618464536582408153803180825081502150) = box36653_10_gram566_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x316231426132324143803240612042864385618464536582408153803180825081502150 box36653_10_gram566_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x3162314261323241438032406120428643856184 box36653_10_gram566_run8_eq (box36653_10_gram566_run16_eq))

def box36653_10_gram566 : Tree 11 := .close 18 0x316231426132324143803240612042864385618464536582408153803180825081502150
private theorem box36653_10_gram566_checked : box36653_10_gram566.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram564_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram566_run (by decide +kernel)

def box36653_10_gram564 : Tree 11 := .split 18 0x53a8a3404385a05254a153805310421053a8a285a185a085a38440814380318082508150 0 5 (161370278254329) box36653_10_gram565 box36653_10_gram566
private theorem box36653_10_gram564_checked : box36653_10_gram564.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram563_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram564_run box36653_10_gram564_left_eq box36653_10_gram564_right_eq box36653_10_gram565_checked box36653_10_gram566_checked

private def box36653_10_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram563_right.bind (run row36653Orientation.signs 7 0x53a8a38443805320321040833180))).map Grid.toRows)
private def box36653_10_gram567_run0 : Option (Grid 11) := box36653_10_gram567_run0Rows.map Grid.ofRows
private theorem box36653_10_gram567_run0_eq : (box36653_10_gram563_right.bind (run row36653Orientation.signs 7 0x53a8a38443805320321040833180)) = box36653_10_gram567_run0 := by decide +kernel

private theorem box36653_10_gram567_run : box36653_10_gram563_right.bind (run row36653Orientation.signs 7 0x53a8a38443805320321040833180) = box36653_10_gram567_run0 :=
  box36653_10_gram567_run0_eq

private def box36653_10_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram567_run0 0 0 0 5 (161370278254329) false).map Grid.toRows)
private def box36653_10_gram567_left : Option (Grid 11) := box36653_10_gram567_leftRows.map Grid.ofRows
private theorem box36653_10_gram567_left_eq : splitChild? row36653Orientation.signs box36653_10_gram567_run0 0 0 0 5 (161370278254329) false = box36653_10_gram567_left := by decide +kernel

private def box36653_10_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram567_run0 0 0 0 5 (161370278254329) true).map Grid.toRows)
private def box36653_10_gram567_right : Option (Grid 11) := box36653_10_gram567_rightRows.map Grid.ofRows
private theorem box36653_10_gram567_right_eq : splitChild? row36653Orientation.signs box36653_10_gram567_run0 0 0 0 5 (161370278254329) true = box36653_10_gram567_right := by decide +kernel

private def box36653_10_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram567_left.bind (run row36653Orientation.signs 8 0x4321321042864385316561846453658282415410421042866453658240815380825081502150))).map Grid.toRows)
private def box36653_10_gram568_run0 : Option (Grid 11) := box36653_10_gram568_run0Rows.map Grid.ofRows
private theorem box36653_10_gram568_run0_eq : (box36653_10_gram567_left.bind (run row36653Orientation.signs 8 0x4321321042864385316561846453658282415410421042866453658240815380825081502150)) = box36653_10_gram568_run0 := by decide +kernel

private def box36653_10_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram568_run0.bind (run row36653Orientation.signs 8 0x43213210428643853165618464536582824154104210))).map Grid.toRows)
private def box36653_10_gram568_run8 : Option (Grid 11) := box36653_10_gram568_run8Rows.map Grid.ofRows
private theorem box36653_10_gram568_run8_eq : (box36653_10_gram568_run0.bind (run row36653Orientation.signs 8 0x43213210428643853165618464536582824154104210)) = box36653_10_gram568_run8 := by decide +kernel

private def box36653_10_gram568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram568_run8.bind (run row36653Orientation.signs 3 0x432132104286))).map Grid.toRows)
private def box36653_10_gram568_run16 : Option (Grid 11) := box36653_10_gram568_run16Rows.map Grid.ofRows
private theorem box36653_10_gram568_run16_eq : (box36653_10_gram568_run8.bind (run row36653Orientation.signs 3 0x432132104286)) = box36653_10_gram568_run16 := by decide +kernel

private theorem box36653_10_gram568_run : box36653_10_gram567_left.bind (run row36653Orientation.signs 19 0x4321321042864385316561846453658282415410421042866453658240815380825081502150) = box36653_10_gram568_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4321321042864385316561846453658282415410421042866453658240815380825081502150 box36653_10_gram568_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x43213210428643853165618464536582824154104210 box36653_10_gram568_run8_eq (box36653_10_gram568_run16_eq))

def box36653_10_gram568 : Tree 11 := .close 19 0x4321321042864385316561846453658282415410421042866453658240815380825081502150
private theorem box36653_10_gram568_checked : box36653_10_gram568.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram567_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram568_run (by decide +kernel)

private def box36653_10_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram567_right.bind (run row36653Orientation.signs 8 0x324143214286316561846453658282414231612042104286438564536582538031808250815021505410))).map Grid.toRows)
private def box36653_10_gram569_run0 : Option (Grid 11) := box36653_10_gram569_run0Rows.map Grid.ofRows
private theorem box36653_10_gram569_run0_eq : (box36653_10_gram567_right.bind (run row36653Orientation.signs 8 0x324143214286316561846453658282414231612042104286438564536582538031808250815021505410)) = box36653_10_gram569_run0 := by decide +kernel

private def box36653_10_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram569_run0.bind (run row36653Orientation.signs 8 0x3241432142863165618464536582824142316120421042864385))).map Grid.toRows)
private def box36653_10_gram569_run8 : Option (Grid 11) := box36653_10_gram569_run8Rows.map Grid.ofRows
private theorem box36653_10_gram569_run8_eq : (box36653_10_gram569_run0.bind (run row36653Orientation.signs 8 0x3241432142863165618464536582824142316120421042864385)) = box36653_10_gram569_run8 := by decide +kernel

private def box36653_10_gram569_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram569_run8.bind (run row36653Orientation.signs 5 0x32414321428631656184))).map Grid.toRows)
private def box36653_10_gram569_run16 : Option (Grid 11) := box36653_10_gram569_run16Rows.map Grid.ofRows
private theorem box36653_10_gram569_run16_eq : (box36653_10_gram569_run8.bind (run row36653Orientation.signs 5 0x32414321428631656184)) = box36653_10_gram569_run16 := by decide +kernel

private theorem box36653_10_gram569_run : box36653_10_gram567_right.bind (run row36653Orientation.signs 21 0x324143214286316561846453658282414231612042104286438564536582538031808250815021505410) = box36653_10_gram569_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x324143214286316561846453658282414231612042104286438564536582538031808250815021505410 box36653_10_gram569_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x3241432142863165618464536582824142316120421042864385 box36653_10_gram569_run8_eq (box36653_10_gram569_run16_eq))

def box36653_10_gram569 : Tree 11 := .close 21 0x324143214286316561846453658282414231612042104286438564536582538031808250815021505410
private theorem box36653_10_gram569_checked : box36653_10_gram569.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram567_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram569_run (by decide +kernel)

def box36653_10_gram567 : Tree 11 := .split 7 0x53a8a38443805320321040833180 0 5 (161370278254329) box36653_10_gram568 box36653_10_gram569
private theorem box36653_10_gram567_checked : box36653_10_gram567.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram563_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram567_run box36653_10_gram567_left_eq box36653_10_gram567_right_eq box36653_10_gram568_checked box36653_10_gram569_checked

def box36653_10_gram563 : Tree 11 := .split 0 0x0 0 8 (123794306852360) box36653_10_gram564 box36653_10_gram567
private theorem box36653_10_gram563_checked : box36653_10_gram563.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram562_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram563_run box36653_10_gram563_left_eq box36653_10_gram563_right_eq box36653_10_gram564_checked box36653_10_gram567_checked

private def box36653_10_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram562_right.bind (run row36653Orientation.signs 8 0x5062605165206584618454636453605253406520612053106043438054a1405154a8a1858150))).map Grid.toRows)
private def box36653_10_gram570_run0 : Option (Grid 11) := box36653_10_gram570_run0Rows.map Grid.ofRows
private theorem box36653_10_gram570_run0_eq : (box36653_10_gram562_right.bind (run row36653Orientation.signs 8 0x5062605165206584618454636453605253406520612053106043438054a1405154a8a1858150)) = box36653_10_gram570_run0 := by decide +kernel

private def box36653_10_gram570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram570_run0.bind (run row36653Orientation.signs 8 0x50626051652065846184546364536052534065206120))).map Grid.toRows)
private def box36653_10_gram570_run8 : Option (Grid 11) := box36653_10_gram570_run8Rows.map Grid.ofRows
private theorem box36653_10_gram570_run8_eq : (box36653_10_gram570_run0.bind (run row36653Orientation.signs 8 0x50626051652065846184546364536052534065206120)) = box36653_10_gram570_run8 := by decide +kernel

private def box36653_10_gram570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram570_run8.bind (run row36653Orientation.signs 3 0x506260516520))).map Grid.toRows)
private def box36653_10_gram570_run16 : Option (Grid 11) := box36653_10_gram570_run16Rows.map Grid.ofRows
private theorem box36653_10_gram570_run16_eq : (box36653_10_gram570_run8.bind (run row36653Orientation.signs 3 0x506260516520)) = box36653_10_gram570_run16 := by decide +kernel

private theorem box36653_10_gram570_run : box36653_10_gram562_right.bind (run row36653Orientation.signs 19 0x5062605165206584618454636453605253406520612053106043438054a1405154a8a1858150) = box36653_10_gram570_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x5062605165206584618454636453605253406520612053106043438054a1405154a8a1858150 box36653_10_gram570_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x50626051652065846184546364536052534065206120 box36653_10_gram570_run8_eq (box36653_10_gram570_run16_eq))

def box36653_10_gram570 : Tree 11 := .close 19 0x5062605165206584618454636453605253406520612053106043438054a1405154a8a1858150
private theorem box36653_10_gram570_checked : box36653_10_gram570.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram562_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram570_run (by decide +kernel)

def box36653_10_gram562 : Tree 11 := .split 2 0x40512150 5 8 (-23591716447108) box36653_10_gram563 box36653_10_gram570
private theorem box36653_10_gram562_checked : box36653_10_gram562.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram561_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram562_run box36653_10_gram562_left_eq box36653_10_gram562_right_eq box36653_10_gram563_checked box36653_10_gram570_checked

private def box36653_10_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram561_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_10_gram571_run0 : Option (Grid 11) := box36653_10_gram571_run0Rows.map Grid.ofRows
private theorem box36653_10_gram571_run0_eq : (box36653_10_gram561_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_10_gram571_run0 := by decide +kernel

private theorem box36653_10_gram571_run : box36653_10_gram561_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_10_gram571_run0 :=
  box36653_10_gram571_run0_eq

private def box36653_10_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram571_run0 0 0 5 8 (-23591716447108) false).map Grid.toRows)
private def box36653_10_gram571_left : Option (Grid 11) := box36653_10_gram571_leftRows.map Grid.ofRows
private theorem box36653_10_gram571_left_eq : splitChild? row36653Orientation.signs box36653_10_gram571_run0 0 0 5 8 (-23591716447108) false = box36653_10_gram571_left := by decide +kernel

private def box36653_10_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram571_run0 0 0 5 8 (-23591716447108) true).map Grid.toRows)
private def box36653_10_gram571_right : Option (Grid 11) := box36653_10_gram571_rightRows.map Grid.ofRows
private theorem box36653_10_gram571_right_eq : splitChild? row36653Orientation.signs box36653_10_gram571_run0 0 0 5 8 (-23591716447108) true = box36653_10_gram571_right := by decide +kernel

private theorem box36653_10_gram572_run : box36653_10_gram571_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram571_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram571_left

private def box36653_10_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram571_left 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram572_left : Option (Grid 11) := box36653_10_gram572_leftRows.map Grid.ofRows
private theorem box36653_10_gram572_left_eq : splitChild? row36653Orientation.signs box36653_10_gram571_left 0 0 0 8 (123794306852360) false = box36653_10_gram572_left := by decide +kernel

private def box36653_10_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram571_left 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram572_right : Option (Grid 11) := box36653_10_gram572_rightRows.map Grid.ofRows
private theorem box36653_10_gram572_right_eq : splitChild? row36653Orientation.signs box36653_10_gram571_left 0 0 0 8 (123794306852360) true = box36653_10_gram572_right := by decide +kernel

private def box36653_10_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram572_left.bind (run row36653Orientation.signs 8 0x53a8a384438042104051531031808150))).map Grid.toRows)
private def box36653_10_gram573_run0 : Option (Grid 11) := box36653_10_gram573_run0Rows.map Grid.ofRows
private theorem box36653_10_gram573_run0_eq : (box36653_10_gram572_left.bind (run row36653Orientation.signs 8 0x53a8a384438042104051531031808150)) = box36653_10_gram573_run0 := by decide +kernel

private theorem box36653_10_gram573_run : box36653_10_gram572_left.bind (run row36653Orientation.signs 8 0x53a8a384438042104051531031808150) = box36653_10_gram573_run0 :=
  box36653_10_gram573_run0_eq

private def box36653_10_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram573_run0 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram573_left : Option (Grid 11) := box36653_10_gram573_leftRows.map Grid.ofRows
private theorem box36653_10_gram573_left_eq : splitChild? row36653Orientation.signs box36653_10_gram573_run0 0 0 0 5 (186420925855643) false = box36653_10_gram573_left := by decide +kernel

private def box36653_10_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram573_run0 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram573_right : Option (Grid 11) := box36653_10_gram573_rightRows.map Grid.ofRows
private theorem box36653_10_gram573_right_eq : splitChild? row36653Orientation.signs box36653_10_gram573_run0 0 0 0 5 (186420925855643) true = box36653_10_gram573_right := by decide +kernel

private def box36653_10_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram573_left.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a2414286a285645365828241423153a84286a384645354a14380a1856582408153803180825081502150))).map Grid.toRows)
private def box36653_10_gram574_run0 : Option (Grid 11) := box36653_10_gram574_run0Rows.map Grid.ofRows
private theorem box36653_10_gram574_run0_eq : (box36653_10_gram573_left.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a2414286a285645365828241423153a84286a384645354a14380a1856582408153803180825081502150)) = box36653_10_gram574_run0 := by decide +kernel

private def box36653_10_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram574_run0.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a2414286a285645365828241423153a84286a384645354a14380))).map Grid.toRows)
private def box36653_10_gram574_run8 : Option (Grid 11) := box36653_10_gram574_run8Rows.map Grid.ofRows
private theorem box36653_10_gram574_run8_eq : (box36653_10_gram574_run0.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a2414286a285645365828241423153a84286a384645354a14380)) = box36653_10_gram574_run8 := by decide +kernel

private def box36653_10_gram574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram574_run8.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a2414286a28564536582))).map Grid.toRows)
private def box36653_10_gram574_run16 : Option (Grid 11) := box36653_10_gram574_run16Rows.map Grid.ofRows
private theorem box36653_10_gram574_run16_eq : (box36653_10_gram574_run8.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a2414286a28564536582)) = box36653_10_gram574_run16 := by decide +kernel

private def box36653_10_gram574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram574_run16.bind (run row36653Orientation.signs 1 0x21a5))).map Grid.toRows)
private def box36653_10_gram574_run24 : Option (Grid 11) := box36653_10_gram574_run24Rows.map Grid.ofRows
private theorem box36653_10_gram574_run24_eq : (box36653_10_gram574_run16.bind (run row36653Orientation.signs 1 0x21a5)) = box36653_10_gram574_run24 := by decide +kernel

private theorem box36653_10_gram574_run : box36653_10_gram573_left.bind (run row36653Orientation.signs 25 0x21a521a4a152a142a2414286a285645365828241423153a84286a384645354a14380a1856582408153803180825081502150) = box36653_10_gram574_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x21a521a4a152a142a2414286a285645365828241423153a84286a384645354a14380a1856582408153803180825081502150 box36653_10_gram574_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x21a521a4a152a142a2414286a285645365828241423153a84286a384645354a14380 box36653_10_gram574_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x21a521a4a152a142a2414286a28564536582 box36653_10_gram574_run16_eq (box36653_10_gram574_run24_eq)))

def box36653_10_gram574 : Tree 11 := .close 25 0x21a521a4a152a142a2414286a285645365828241423153a84286a384645354a14380a1856582408153803180825081502150
private theorem box36653_10_gram574_checked : box36653_10_gram574.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram573_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram574_run (by decide +kernel)

private def box36653_10_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram573_right.bind (run row36653Orientation.signs 3 0x408181502150))).map Grid.toRows)
private def box36653_10_gram575_run0 : Option (Grid 11) := box36653_10_gram575_run0Rows.map Grid.ofRows
private theorem box36653_10_gram575_run0_eq : (box36653_10_gram573_right.bind (run row36653Orientation.signs 3 0x408181502150)) = box36653_10_gram575_run0 := by decide +kernel

private theorem box36653_10_gram575_run : box36653_10_gram573_right.bind (run row36653Orientation.signs 3 0x408181502150) = box36653_10_gram575_run0 :=
  box36653_10_gram575_run0_eq

private def box36653_10_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram575_run0 0 0 0 8 (111268983051703) false).map Grid.toRows)
private def box36653_10_gram575_left : Option (Grid 11) := box36653_10_gram575_leftRows.map Grid.ofRows
private theorem box36653_10_gram575_left_eq : splitChild? row36653Orientation.signs box36653_10_gram575_run0 0 0 0 8 (111268983051703) false = box36653_10_gram575_left := by decide +kernel

private def box36653_10_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram575_run0 0 0 0 8 (111268983051703) true).map Grid.toRows)
private def box36653_10_gram575_right : Option (Grid 11) := box36653_10_gram575_rightRows.map Grid.ofRows
private theorem box36653_10_gram575_right_eq : splitChild? row36653Orientation.signs box36653_10_gram575_run0 0 0 0 8 (111268983051703) true = box36653_10_gram575_right := by decide +kernel

private def box36653_10_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram575_left.bind (run row36653Orientation.signs 8 0x432143803240428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_10_gram576_run0 : Option (Grid 11) := box36653_10_gram576_run0Rows.map Grid.ofRows
private theorem box36653_10_gram576_run0_eq : (box36653_10_gram575_left.bind (run row36653Orientation.signs 8 0x432143803240428664536582408153804380318082508150)) = box36653_10_gram576_run0 := by decide +kernel

private def box36653_10_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram576_run0.bind (run row36653Orientation.signs 4 0x4321438032404286))).map Grid.toRows)
private def box36653_10_gram576_run8 : Option (Grid 11) := box36653_10_gram576_run8Rows.map Grid.ofRows
private theorem box36653_10_gram576_run8_eq : (box36653_10_gram576_run0.bind (run row36653Orientation.signs 4 0x4321438032404286)) = box36653_10_gram576_run8 := by decide +kernel

private theorem box36653_10_gram576_run : box36653_10_gram575_left.bind (run row36653Orientation.signs 12 0x432143803240428664536582408153804380318082508150) = box36653_10_gram576_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x432143803240428664536582408153804380318082508150 box36653_10_gram576_run0_eq (box36653_10_gram576_run8_eq)

def box36653_10_gram576 : Tree 11 := .close 12 0x432143803240428664536582408153804380318082508150
private theorem box36653_10_gram576_checked : box36653_10_gram576.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram575_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram576_run (by decide +kernel)

private def box36653_10_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram575_right.bind (run row36653Orientation.signs 8 0x4032405132414321542042866453658240815431423153804380318082508150))).map Grid.toRows)
private def box36653_10_gram577_run0 : Option (Grid 11) := box36653_10_gram577_run0Rows.map Grid.ofRows
private theorem box36653_10_gram577_run0_eq : (box36653_10_gram575_right.bind (run row36653Orientation.signs 8 0x4032405132414321542042866453658240815431423153804380318082508150)) = box36653_10_gram577_run0 := by decide +kernel

private def box36653_10_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram577_run0.bind (run row36653Orientation.signs 8 0x40324051324143215420428664536582))).map Grid.toRows)
private def box36653_10_gram577_run8 : Option (Grid 11) := box36653_10_gram577_run8Rows.map Grid.ofRows
private theorem box36653_10_gram577_run8_eq : (box36653_10_gram577_run0.bind (run row36653Orientation.signs 8 0x40324051324143215420428664536582)) = box36653_10_gram577_run8 := by decide +kernel

private theorem box36653_10_gram577_run : box36653_10_gram575_right.bind (run row36653Orientation.signs 16 0x4032405132414321542042866453658240815431423153804380318082508150) = box36653_10_gram577_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4032405132414321542042866453658240815431423153804380318082508150 box36653_10_gram577_run0_eq (box36653_10_gram577_run8_eq)

def box36653_10_gram577 : Tree 11 := .close 16 0x4032405132414321542042866453658240815431423153804380318082508150
private theorem box36653_10_gram577_checked : box36653_10_gram577.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram575_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram577_run (by decide +kernel)

def box36653_10_gram575 : Tree 11 := .split 3 0x408181502150 0 8 (111268983051703) box36653_10_gram576 box36653_10_gram577
private theorem box36653_10_gram575_checked : box36653_10_gram575.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram573_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram575_run box36653_10_gram575_left_eq box36653_10_gram575_right_eq box36653_10_gram576_checked box36653_10_gram577_checked

def box36653_10_gram573 : Tree 11 := .split 8 0x53a8a384438042104051531031808150 0 5 (186420925855643) box36653_10_gram574 box36653_10_gram575
private theorem box36653_10_gram573_checked : box36653_10_gram573.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram572_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram573_run box36653_10_gram573_left_eq box36653_10_gram573_right_eq box36653_10_gram574_checked box36653_10_gram575_checked

private def box36653_10_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram572_right.bind (run row36653Orientation.signs 8 0x64834380405132603210608340833180))).map Grid.toRows)
private def box36653_10_gram578_run0 : Option (Grid 11) := box36653_10_gram578_run0Rows.map Grid.ofRows
private theorem box36653_10_gram578_run0_eq : (box36653_10_gram572_right.bind (run row36653Orientation.signs 8 0x64834380405132603210608340833180)) = box36653_10_gram578_run0 := by decide +kernel

private theorem box36653_10_gram578_run : box36653_10_gram572_right.bind (run row36653Orientation.signs 8 0x64834380405132603210608340833180) = box36653_10_gram578_run0 :=
  box36653_10_gram578_run0_eq

private def box36653_10_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram578_run0 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram578_left : Option (Grid 11) := box36653_10_gram578_leftRows.map Grid.ofRows
private theorem box36653_10_gram578_left_eq : splitChild? row36653Orientation.signs box36653_10_gram578_run0 0 0 0 5 (186420925855643) false = box36653_10_gram578_left := by decide +kernel

private def box36653_10_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram578_run0 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram578_right : Option (Grid 11) := box36653_10_gram578_rightRows.map Grid.ofRows
private theorem box36653_10_gram578_right_eq : splitChild? row36653Orientation.signs box36653_10_gram578_run0 0 0 0 5 (186420925855643) true = box36653_10_gram578_right := by decide +kernel

private def box36653_10_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram578_left.bind (run row36653Orientation.signs 8 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a38461846032326164313260823061206032326161206032326161436431618464316184643143856184643154104385618440516431541053a8a384618440516431612031205410421061844051538082508150215053205410))).map Grid.toRows)
private def box36653_10_gram579_run0 : Option (Grid 11) := box36653_10_gram579_run0Rows.map Grid.ofRows
private theorem box36653_10_gram579_run0_eq : (box36653_10_gram578_left.bind (run row36653Orientation.signs 8 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a38461846032326164313260823061206032326161206032326161436431618464316184643143856184643154104385618440516431541053a8a384618440516431612031205410421061844051538082508150215053205410)) = box36653_10_gram579_run0 := by decide +kernel

private def box36653_10_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram579_run0.bind (run row36653Orientation.signs 8 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a38461846032326164313260823061206032326161206032326161436431618464316184643143856184643154104385618440516431541053a8a3846184405164316120312054104210))).map Grid.toRows)
private def box36653_10_gram579_run8 : Option (Grid 11) := box36653_10_gram579_run8Rows.map Grid.ofRows
private theorem box36653_10_gram579_run8_eq : (box36653_10_gram579_run0.bind (run row36653Orientation.signs 8 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a38461846032326164313260823061206032326161206032326161436431618464316184643143856184643154104385618440516431541053a8a3846184405164316120312054104210)) = box36653_10_gram579_run8 := by decide +kernel

private def box36653_10_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram579_run8.bind (run row36653Orientation.signs 8 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a38461846032326164313260823061206032326161206032326161436431618464316184643143856184643154104385618440516431541053a8))).map Grid.toRows)
private def box36653_10_gram579_run16 : Option (Grid 11) := box36653_10_gram579_run16Rows.map Grid.ofRows
private theorem box36653_10_gram579_run16_eq : (box36653_10_gram579_run8.bind (run row36653Orientation.signs 8 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a38461846032326164313260823061206032326161206032326161436431618464316184643143856184643154104385618440516431541053a8)) = box36653_10_gram579_run16 := by decide +kernel

private def box36653_10_gram579_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram579_run16.bind (run row36653Orientation.signs 8 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a38461846032326164313260823061206032326161206032326161436431618464316184643143856184))).map Grid.toRows)
private def box36653_10_gram579_run24 : Option (Grid 11) := box36653_10_gram579_run24Rows.map Grid.ofRows
private theorem box36653_10_gram579_run24_eq : (box36653_10_gram579_run16.bind (run row36653Orientation.signs 8 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a38461846032326164313260823061206032326161206032326161436431618464316184643143856184)) = box36653_10_gram579_run24 := by decide +kernel

private def box36653_10_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram579_run24.bind (run row36653Orientation.signs 8 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a384618460323261643132608230612060323261612060323261))).map Grid.toRows)
private def box36653_10_gram579_run32 : Option (Grid 11) := box36653_10_gram579_run32Rows.map Grid.ofRows
private theorem box36653_10_gram579_run32_eq : (box36653_10_gram579_run24.bind (run row36653Orientation.signs 8 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a384618460323261643132608230612060323261612060323261)) = box36653_10_gram579_run32 := by decide +kernel

private def box36653_10_gram579_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram579_run32.bind (run row36653Orientation.signs 8 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a3846184603232616431))).map Grid.toRows)
private def box36653_10_gram579_run40 : Option (Grid 11) := box36653_10_gram579_run40Rows.map Grid.ofRows
private theorem box36653_10_gram579_run40_eq : (box36653_10_gram579_run32.bind (run row36653Orientation.signs 8 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a3846184603232616431)) = box36653_10_gram579_run40 := by decide +kernel

private def box36653_10_gram579_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram579_run40.bind (run row36653Orientation.signs 8 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120))).map Grid.toRows)
private def box36653_10_gram579_run48 : Option (Grid 11) := box36653_10_gram579_run48Rows.map Grid.ofRows
private theorem box36653_10_gram579_run48_eq : (box36653_10_gram579_run40.bind (run row36653Orientation.signs 8 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120)) = box36653_10_gram579_run48 := by decide +kernel

private def box36653_10_gram579_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram579_run48.bind (run row36653Orientation.signs 8 0x42864385408364536582326140514321823053205410428661844083))).map Grid.toRows)
private def box36653_10_gram579_run56 : Option (Grid 11) := box36653_10_gram579_run56Rows.map Grid.ofRows
private theorem box36653_10_gram579_run56_eq : (box36653_10_gram579_run48.bind (run row36653Orientation.signs 8 0x42864385408364536582326140514321823053205410428661844083)) = box36653_10_gram579_run56 := by decide +kernel

private def box36653_10_gram579_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram579_run56.bind (run row36653Orientation.signs 6 0x428643854083645365823261))).map Grid.toRows)
private def box36653_10_gram579_run64 : Option (Grid 11) := box36653_10_gram579_run64Rows.map Grid.ofRows
private theorem box36653_10_gram579_run64_eq : (box36653_10_gram579_run56.bind (run row36653Orientation.signs 6 0x428643854083645365823261)) = box36653_10_gram579_run64 := by decide +kernel

private theorem box36653_10_gram579_run : box36653_10_gram578_left.bind (run row36653Orientation.signs 70 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a38461846032326164313260823061206032326161206032326161436431618464316184643143856184643154104385618440516431541053a8a384618440516431612031205410421061844051538082508150215053205410) = box36653_10_gram579_run64 :=
  run_from_eq row36653Orientation.signs 8 62 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a38461846032326164313260823061206032326161206032326161436431618464316184643143856184643154104385618440516431541053a8a384618440516431612031205410421061844051538082508150215053205410 box36653_10_gram579_run0_eq (run_from_eq row36653Orientation.signs 8 54 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a38461846032326164313260823061206032326161206032326161436431618464316184643143856184643154104385618440516431541053a8a3846184405164316120312054104210 box36653_10_gram579_run8_eq (run_from_eq row36653Orientation.signs 8 46 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a38461846032326164313260823061206032326161206032326161436431618464316184643143856184643154104385618440516431541053a8 box36653_10_gram579_run16_eq (run_from_eq row36653Orientation.signs 8 38 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a38461846032326164313260823061206032326161206032326161436431618464316184643143856184 box36653_10_gram579_run24_eq (run_from_eq row36653Orientation.signs 8 30 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a384618460323261643132608230612060323261612060323261 box36653_10_gram579_run32_eq (run_from_eq row36653Orientation.signs 8 22 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a3846184603232616431 box36653_10_gram579_run40_eq (run_from_eq row36653Orientation.signs 8 14 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120 box36653_10_gram579_run48_eq (run_from_eq row36653Orientation.signs 8 6 0x42864385408364536582326140514321823053205410428661844083 box36653_10_gram579_run56_eq (box36653_10_gram579_run64_eq))))))))

private def box36653_10_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram579_run64 0 0 0 8 (136319630653016) false).map Grid.toRows)
private def box36653_10_gram579_left : Option (Grid 11) := box36653_10_gram579_leftRows.map Grid.ofRows
private theorem box36653_10_gram579_left_eq : splitChild? row36653Orientation.signs box36653_10_gram579_run64 0 0 0 8 (136319630653016) false = box36653_10_gram579_left := by decide +kernel

private def box36653_10_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram579_run64 0 0 0 8 (136319630653016) true).map Grid.toRows)
private def box36653_10_gram579_right : Option (Grid 11) := box36653_10_gram579_rightRows.map Grid.ofRows
private theorem box36653_10_gram579_right_eq : splitChild? row36653Orientation.signs box36653_10_gram579_run64 0 0 0 8 (136319630653016) true = box36653_10_gram579_right := by decide +kernel

private def box36653_10_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram579_left.bind (run row36653Orientation.signs 2 0x50415480))).map Grid.toRows)
private def box36653_10_gram580_run0 : Option (Grid 11) := box36653_10_gram580_run0Rows.map Grid.ofRows
private theorem box36653_10_gram580_run0_eq : (box36653_10_gram579_left.bind (run row36653Orientation.signs 2 0x50415480)) = box36653_10_gram580_run0 := by decide +kernel

private theorem box36653_10_gram580_run : box36653_10_gram579_left.bind (run row36653Orientation.signs 2 0x50415480) = box36653_10_gram580_run0 :=
  box36653_10_gram580_run0_eq

def box36653_10_gram580 : Tree 11 := .close 2 0x50415480
private theorem box36653_10_gram580_checked : box36653_10_gram580.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram579_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram580_run (by decide +kernel)

private def box36653_10_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram579_right.bind (run row36653Orientation.signs 8 0x80328241324142313180815081408230))).map Grid.toRows)
private def box36653_10_gram581_run0 : Option (Grid 11) := box36653_10_gram581_run0Rows.map Grid.ofRows
private theorem box36653_10_gram581_run0_eq : (box36653_10_gram579_right.bind (run row36653Orientation.signs 8 0x80328241324142313180815081408230)) = box36653_10_gram581_run0 := by decide +kernel

private theorem box36653_10_gram581_run : box36653_10_gram579_right.bind (run row36653Orientation.signs 8 0x80328241324142313180815081408230) = box36653_10_gram581_run0 :=
  box36653_10_gram581_run0_eq

def box36653_10_gram581 : Tree 11 := .close 8 0x80328241324142313180815081408230
private theorem box36653_10_gram581_checked : box36653_10_gram581.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram579_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram581_run (by decide +kernel)

def box36653_10_gram579 : Tree 11 := .split 70 0x4286438540836453658232614051432182305320541042866184408332614051643154314321326082306120312053a84286a38461846032326164313260823061206032326161206032326161436431618464316184643143856184643154104385618440516431541053a8a384618440516431612031205410421061844051538082508150215053205410 0 8 (136319630653016) box36653_10_gram580 box36653_10_gram581
private theorem box36653_10_gram579_checked : box36653_10_gram579.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram578_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram579_run box36653_10_gram579_left_eq box36653_10_gram579_right_eq box36653_10_gram580_checked box36653_10_gram581_checked

private def box36653_10_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram578_right.bind (run row36653Orientation.signs 8 0x8032326163418241423143213260316082306120421042864385618460523261643154318230652053204385658465436132603232616431543153206120618460323261643161206143603232616184643143806184405164314380541061844051815081306120312054102150))).map Grid.toRows)
private def box36653_10_gram582_run0 : Option (Grid 11) := box36653_10_gram582_run0Rows.map Grid.ofRows
private theorem box36653_10_gram582_run0_eq : (box36653_10_gram578_right.bind (run row36653Orientation.signs 8 0x8032326163418241423143213260316082306120421042864385618460523261643154318230652053204385658465436132603232616431543153206120618460323261643161206143603232616184643143806184405164314380541061844051815081306120312054102150)) = box36653_10_gram582_run0 := by decide +kernel

private def box36653_10_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram582_run0.bind (run row36653Orientation.signs 8 0x80323261634182414231432132603160823061204210428643856184605232616431543182306520532043856584654361326032326164315431532061206184603232616431612061436032326161846431438061844051643143805410))).map Grid.toRows)
private def box36653_10_gram582_run8 : Option (Grid 11) := box36653_10_gram582_run8Rows.map Grid.ofRows
private theorem box36653_10_gram582_run8_eq : (box36653_10_gram582_run0.bind (run row36653Orientation.signs 8 0x80323261634182414231432132603160823061204210428643856184605232616431543182306520532043856584654361326032326164315431532061206184603232616431612061436032326161846431438061844051643143805410)) = box36653_10_gram582_run8 := by decide +kernel

private def box36653_10_gram582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram582_run8.bind (run row36653Orientation.signs 8 0x803232616341824142314321326031608230612042104286438561846052326164315431823065205320438565846543613260323261643154315320612061846032326164316120614360323261))).map Grid.toRows)
private def box36653_10_gram582_run16 : Option (Grid 11) := box36653_10_gram582_run16Rows.map Grid.ofRows
private theorem box36653_10_gram582_run16_eq : (box36653_10_gram582_run8.bind (run row36653Orientation.signs 8 0x803232616341824142314321326031608230612042104286438561846052326164315431823065205320438565846543613260323261643154315320612061846032326164316120614360323261)) = box36653_10_gram582_run16 := by decide +kernel

private def box36653_10_gram582_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram582_run16.bind (run row36653Orientation.signs 8 0x8032326163418241423143213260316082306120421042864385618460523261643154318230652053204385658465436132603232616431543153206120))).map Grid.toRows)
private def box36653_10_gram582_run24 : Option (Grid 11) := box36653_10_gram582_run24Rows.map Grid.ofRows
private theorem box36653_10_gram582_run24_eq : (box36653_10_gram582_run16.bind (run row36653Orientation.signs 8 0x8032326163418241423143213260316082306120421042864385618460523261643154318230652053204385658465436132603232616431543153206120)) = box36653_10_gram582_run24 := by decide +kernel

private def box36653_10_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram582_run24.bind (run row36653Orientation.signs 8 0x80323261634182414231432132603160823061204210428643856184605232616431543182306520532043856584))).map Grid.toRows)
private def box36653_10_gram582_run32 : Option (Grid 11) := box36653_10_gram582_run32Rows.map Grid.ofRows
private theorem box36653_10_gram582_run32_eq : (box36653_10_gram582_run24.bind (run row36653Orientation.signs 8 0x80323261634182414231432132603160823061204210428643856184605232616431543182306520532043856584)) = box36653_10_gram582_run32 := by decide +kernel

private def box36653_10_gram582_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram582_run32.bind (run row36653Orientation.signs 8 0x803232616341824142314321326031608230612042104286438561846052))).map Grid.toRows)
private def box36653_10_gram582_run40 : Option (Grid 11) := box36653_10_gram582_run40Rows.map Grid.ofRows
private theorem box36653_10_gram582_run40_eq : (box36653_10_gram582_run32.bind (run row36653Orientation.signs 8 0x803232616341824142314321326031608230612042104286438561846052)) = box36653_10_gram582_run40 := by decide +kernel

private def box36653_10_gram582_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram582_run40.bind (run row36653Orientation.signs 7 0x8032326163418241423143213260))).map Grid.toRows)
private def box36653_10_gram582_run48 : Option (Grid 11) := box36653_10_gram582_run48Rows.map Grid.ofRows
private theorem box36653_10_gram582_run48_eq : (box36653_10_gram582_run40.bind (run row36653Orientation.signs 7 0x8032326163418241423143213260)) = box36653_10_gram582_run48 := by decide +kernel

private theorem box36653_10_gram582_run : box36653_10_gram578_right.bind (run row36653Orientation.signs 55 0x8032326163418241423143213260316082306120421042864385618460523261643154318230652053204385658465436132603232616431543153206120618460323261643161206143603232616184643143806184405164314380541061844051815081306120312054102150) = box36653_10_gram582_run48 :=
  run_from_eq row36653Orientation.signs 8 47 0x8032326163418241423143213260316082306120421042864385618460523261643154318230652053204385658465436132603232616431543153206120618460323261643161206143603232616184643143806184405164314380541061844051815081306120312054102150 box36653_10_gram582_run0_eq (run_from_eq row36653Orientation.signs 8 39 0x80323261634182414231432132603160823061204210428643856184605232616431543182306520532043856584654361326032326164315431532061206184603232616431612061436032326161846431438061844051643143805410 box36653_10_gram582_run8_eq (run_from_eq row36653Orientation.signs 8 31 0x803232616341824142314321326031608230612042104286438561846052326164315431823065205320438565846543613260323261643154315320612061846032326164316120614360323261 box36653_10_gram582_run16_eq (run_from_eq row36653Orientation.signs 8 23 0x8032326163418241423143213260316082306120421042864385618460523261643154318230652053204385658465436132603232616431543153206120 box36653_10_gram582_run24_eq (run_from_eq row36653Orientation.signs 8 15 0x80323261634182414231432132603160823061204210428643856184605232616431543182306520532043856584 box36653_10_gram582_run32_eq (run_from_eq row36653Orientation.signs 8 7 0x803232616341824142314321326031608230612042104286438561846052 box36653_10_gram582_run40_eq (box36653_10_gram582_run48_eq))))))

def box36653_10_gram582 : Tree 11 := .close 55 0x8032326163418241423143213260316082306120421042864385618460523261643154318230652053204385658465436132603232616431543153206120618460323261643161206143603232616184643143806184405164314380541061844051815081306120312054102150
private theorem box36653_10_gram582_checked : box36653_10_gram582.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram578_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram582_run (by decide +kernel)

def box36653_10_gram578 : Tree 11 := .split 8 0x64834380405132603210608340833180 0 5 (186420925855643) box36653_10_gram579 box36653_10_gram582
private theorem box36653_10_gram578_checked : box36653_10_gram578.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram572_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram578_run box36653_10_gram578_left_eq box36653_10_gram578_right_eq box36653_10_gram579_checked box36653_10_gram582_checked

def box36653_10_gram572 : Tree 11 := .split 0 0x0 0 8 (123794306852360) box36653_10_gram573 box36653_10_gram578
private theorem box36653_10_gram572_checked : box36653_10_gram572.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram571_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram572_run box36653_10_gram572_left_eq box36653_10_gram572_right_eq box36653_10_gram573_checked box36653_10_gram578_checked

private def box36653_10_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram571_right.bind (run row36653Orientation.signs 8 0x5062605165206120658461846453605253805340652053106043438081403140405154a8))).map Grid.toRows)
private def box36653_10_gram583_run0 : Option (Grid 11) := box36653_10_gram583_run0Rows.map Grid.ofRows
private theorem box36653_10_gram583_run0_eq : (box36653_10_gram571_right.bind (run row36653Orientation.signs 8 0x5062605165206120658461846453605253805340652053106043438081403140405154a8)) = box36653_10_gram583_run0 := by decide +kernel

private def box36653_10_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram583_run0.bind (run row36653Orientation.signs 8 0x5062605165206120658461846453605253805340))).map Grid.toRows)
private def box36653_10_gram583_run8 : Option (Grid 11) := box36653_10_gram583_run8Rows.map Grid.ofRows
private theorem box36653_10_gram583_run8_eq : (box36653_10_gram583_run0.bind (run row36653Orientation.signs 8 0x5062605165206120658461846453605253805340)) = box36653_10_gram583_run8 := by decide +kernel

private def box36653_10_gram583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram583_run8.bind (run row36653Orientation.signs 2 0x50626051))).map Grid.toRows)
private def box36653_10_gram583_run16 : Option (Grid 11) := box36653_10_gram583_run16Rows.map Grid.ofRows
private theorem box36653_10_gram583_run16_eq : (box36653_10_gram583_run8.bind (run row36653Orientation.signs 2 0x50626051)) = box36653_10_gram583_run16 := by decide +kernel

private theorem box36653_10_gram583_run : box36653_10_gram571_right.bind (run row36653Orientation.signs 18 0x5062605165206120658461846453605253805340652053106043438081403140405154a8) = box36653_10_gram583_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x5062605165206120658461846453605253805340652053106043438081403140405154a8 box36653_10_gram583_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5062605165206120658461846453605253805340 box36653_10_gram583_run8_eq (box36653_10_gram583_run16_eq))

def box36653_10_gram583 : Tree 11 := .close 18 0x5062605165206120658461846453605253805340652053106043438081403140405154a8
private theorem box36653_10_gram583_checked : box36653_10_gram583.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram571_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram583_run (by decide +kernel)

def box36653_10_gram571 : Tree 11 := .split 1 0x2150 5 8 (-23591716447108) box36653_10_gram572 box36653_10_gram583
private theorem box36653_10_gram571_checked : box36653_10_gram571.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram561_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram571_run box36653_10_gram571_left_eq box36653_10_gram571_right_eq box36653_10_gram572_checked box36653_10_gram583_checked

def box36653_10_gram561 : Tree 11 := .split 0 0x0 0 5 (173895602054986) box36653_10_gram562 box36653_10_gram571
theorem box36653_10_gram561_checked : box36653_10_gram561.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram519_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram561_run box36653_10_gram561_left_eq box36653_10_gram561_right_eq box36653_10_gram562_checked box36653_10_gram571_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
