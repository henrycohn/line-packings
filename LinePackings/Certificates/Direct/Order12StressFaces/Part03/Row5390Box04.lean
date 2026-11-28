module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5390 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5390_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5390Pattern row5390Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box5390_4_start : Option (Grid 12) := box5390_4_startRows.map Grid.ofRows
private theorem box5390_4_start_eq : (some (angleStart row5390Pattern row5390Cuts (206743370393976, 207112806300908))) = box5390_4_start := by decide +kernel

private def box5390_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_start.bind (run row5390Orientation.signs 8 0x2130321065a776b332612130321085bab7a8516332612130))).map Grid.toRows)
private def box5390_4_gram0_run0 : Option (Grid 12) := box5390_4_gram0_run0Rows.map Grid.ofRows
private theorem box5390_4_gram0_run0_eq : (box5390_4_start.bind (run row5390Orientation.signs 8 0x2130321065a776b332612130321085bab7a8516332612130)) = box5390_4_gram0_run0 := by decide +kernel

private def box5390_4_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram0_run0.bind (run row5390Orientation.signs 4 0x2130321065a776b3))).map Grid.toRows)
private def box5390_4_gram0_run8 : Option (Grid 12) := box5390_4_gram0_run8Rows.map Grid.ofRows
private theorem box5390_4_gram0_run8_eq : (box5390_4_gram0_run0.bind (run row5390Orientation.signs 4 0x2130321065a776b3)) = box5390_4_gram0_run8 := by decide +kernel

private theorem box5390_4_gram0_run : box5390_4_start.bind (run row5390Orientation.signs 12 0x2130321065a776b332612130321085bab7a8516332612130) = box5390_4_gram0_run8 :=
  run_from_eq row5390Orientation.signs 8 4 0x2130321065a776b332612130321085bab7a8516332612130 box5390_4_gram0_run0_eq (box5390_4_gram0_run8_eq)

private def box5390_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_4_gram0_run8 0 0 5 6 (112653875547002) false).map Grid.toRows)
private def box5390_4_gram0_left : Option (Grid 12) := box5390_4_gram0_leftRows.map Grid.ofRows
private theorem box5390_4_gram0_left_eq : splitChild? row5390Orientation.signs box5390_4_gram0_run8 0 0 5 6 (112653875547002) false = box5390_4_gram0_left := by decide +kernel

private def box5390_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_4_gram0_run8 0 0 5 6 (112653875547002) true).map Grid.toRows)
private def box5390_4_gram0_right : Option (Grid 12) := box5390_4_gram0_rightRows.map Grid.ofRows
private theorem box5390_4_gram0_right_eq : splitChild? row5390Orientation.signs box5390_4_gram0_run8 0 0 5 6 (112653875547002) true = box5390_4_gram0_right := by decide +kernel

private def box5390_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram0_left.bind (run row5390Orientation.signs 8 0x321093622130321082b532b5b26521303210))).map Grid.toRows)
private def box5390_4_gram1_run0 : Option (Grid 12) := box5390_4_gram1_run0Rows.map Grid.ofRows
private theorem box5390_4_gram1_run0_eq : (box5390_4_gram0_left.bind (run row5390Orientation.signs 8 0x321093622130321082b532b5b26521303210)) = box5390_4_gram1_run0 := by decide +kernel

private def box5390_4_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram1_run0.bind (run row5390Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5390_4_gram1_run8 : Option (Grid 12) := box5390_4_gram1_run8Rows.map Grid.ofRows
private theorem box5390_4_gram1_run8_eq : (box5390_4_gram1_run0.bind (run row5390Orientation.signs 1 0x3210)) = box5390_4_gram1_run8 := by decide +kernel

private theorem box5390_4_gram1_run : box5390_4_gram0_left.bind (run row5390Orientation.signs 9 0x321093622130321082b532b5b26521303210) = box5390_4_gram1_run8 :=
  run_from_eq row5390Orientation.signs 8 1 0x321093622130321082b532b5b26521303210 box5390_4_gram1_run0_eq (box5390_4_gram1_run8_eq)

private def box5390_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_4_gram1_run8 0 0 6 7 (108049927941611) false).map Grid.toRows)
private def box5390_4_gram1_left : Option (Grid 12) := box5390_4_gram1_leftRows.map Grid.ofRows
private theorem box5390_4_gram1_left_eq : splitChild? row5390Orientation.signs box5390_4_gram1_run8 0 0 6 7 (108049927941611) false = box5390_4_gram1_left := by decide +kernel

private def box5390_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_4_gram1_run8 0 0 6 7 (108049927941611) true).map Grid.toRows)
private def box5390_4_gram1_right : Option (Grid 12) := box5390_4_gram1_rightRows.map Grid.ofRows
private theorem box5390_4_gram1_right_eq : splitChild? row5390Orientation.signs box5390_4_gram1_run8 0 0 6 7 (108049927941611) true = box5390_4_gram1_right := by decide +kernel

private theorem box5390_4_gram2_run : box5390_4_gram1_left.bind (run row5390Orientation.signs 0 0x0) = box5390_4_gram1_left :=
  run_from_zero row5390Orientation.signs 0 box5390_4_gram1_left

private def box5390_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_4_gram1_left 0 0 5 6 (67442454972547) false).map Grid.toRows)
private def box5390_4_gram2_left : Option (Grid 12) := box5390_4_gram2_leftRows.map Grid.ofRows
private theorem box5390_4_gram2_left_eq : splitChild? row5390Orientation.signs box5390_4_gram1_left 0 0 5 6 (67442454972547) false = box5390_4_gram2_left := by decide +kernel

private def box5390_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_4_gram1_left 0 0 5 6 (67442454972547) true).map Grid.toRows)
private def box5390_4_gram2_right : Option (Grid 12) := box5390_4_gram2_rightRows.map Grid.ofRows
private theorem box5390_4_gram2_right_eq : splitChild? row5390Orientation.signs box5390_4_gram1_left 0 0 5 6 (67442454972547) true = box5390_4_gram2_right := by decide +kernel

private def box5390_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram2_left.bind (run row5390Orientation.signs 4 0xb362b35232b5b265))).map Grid.toRows)
private def box5390_4_gram3_run0 : Option (Grid 12) := box5390_4_gram3_run0Rows.map Grid.ofRows
private theorem box5390_4_gram3_run0_eq : (box5390_4_gram2_left.bind (run row5390Orientation.signs 4 0xb362b35232b5b265)) = box5390_4_gram3_run0 := by decide +kernel

private theorem box5390_4_gram3_run : box5390_4_gram2_left.bind (run row5390Orientation.signs 4 0xb362b35232b5b265) = box5390_4_gram3_run0 :=
  box5390_4_gram3_run0_eq

def box5390_4_gram3 : Tree 12 := .close 4 0xb362b35232b5b265
private theorem box5390_4_gram3_checked : box5390_4_gram3.checkToFrom row5390Orientation.signs (fun _ => false) box5390_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box5390_4_gram3_run (by decide +kernel)

private def box5390_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram2_right.bind (run row5390Orientation.signs 8 0x50626032321097a5a29595612130321051622130321021303210213032b5b265))).map Grid.toRows)
private def box5390_4_gram4_run0 : Option (Grid 12) := box5390_4_gram4_run0Rows.map Grid.ofRows
private theorem box5390_4_gram4_run0_eq : (box5390_4_gram2_right.bind (run row5390Orientation.signs 8 0x50626032321097a5a29595612130321051622130321021303210213032b5b265)) = box5390_4_gram4_run0 := by decide +kernel

private def box5390_4_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram4_run0.bind (run row5390Orientation.signs 8 0x50626032321097a5a295956121303210))).map Grid.toRows)
private def box5390_4_gram4_run8 : Option (Grid 12) := box5390_4_gram4_run8Rows.map Grid.ofRows
private theorem box5390_4_gram4_run8_eq : (box5390_4_gram4_run0.bind (run row5390Orientation.signs 8 0x50626032321097a5a295956121303210)) = box5390_4_gram4_run8 := by decide +kernel

private theorem box5390_4_gram4_run : box5390_4_gram2_right.bind (run row5390Orientation.signs 16 0x50626032321097a5a29595612130321051622130321021303210213032b5b265) = box5390_4_gram4_run8 :=
  run_from_eq row5390Orientation.signs 8 8 0x50626032321097a5a29595612130321051622130321021303210213032b5b265 box5390_4_gram4_run0_eq (box5390_4_gram4_run8_eq)

private def box5390_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_4_gram4_run8 0 0 6 7 (71828101735789) false).map Grid.toRows)
private def box5390_4_gram4_left : Option (Grid 12) := box5390_4_gram4_leftRows.map Grid.ofRows
private theorem box5390_4_gram4_left_eq : splitChild? row5390Orientation.signs box5390_4_gram4_run8 0 0 6 7 (71828101735789) false = box5390_4_gram4_left := by decide +kernel

private def box5390_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_4_gram4_run8 0 0 6 7 (71828101735789) true).map Grid.toRows)
private def box5390_4_gram4_right : Option (Grid 12) := box5390_4_gram4_rightRows.map Grid.ofRows
private theorem box5390_4_gram4_right_eq : splitChild? row5390Orientation.signs box5390_4_gram4_run8 0 0 6 7 (71828101735789) true = box5390_4_gram4_right := by decide +kernel

private def box5390_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram4_left.bind (run row5390Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5390_4_gram5_run0 : Option (Grid 12) := box5390_4_gram5_run0Rows.map Grid.ofRows
private theorem box5390_4_gram5_run0_eq : (box5390_4_gram4_left.bind (run row5390Orientation.signs 2 0x20636072)) = box5390_4_gram5_run0 := by decide +kernel

private theorem box5390_4_gram5_run : box5390_4_gram4_left.bind (run row5390Orientation.signs 2 0x20636072) = box5390_4_gram5_run0 :=
  box5390_4_gram5_run0_eq

def box5390_4_gram5 : Tree 12 := .close 2 0x20636072
private theorem box5390_4_gram5_checked : box5390_4_gram5.checkToFrom row5390Orientation.signs (fun _ => false) box5390_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box5390_4_gram5_run (by decide +kernel)

private def box5390_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram4_right.bind (run row5390Orientation.signs 8 0x762072a992a797a5a275726370636072603232619570975061309076906370636072))).map Grid.toRows)
private def box5390_4_gram6_run0 : Option (Grid 12) := box5390_4_gram6_run0Rows.map Grid.ofRows
private theorem box5390_4_gram6_run0_eq : (box5390_4_gram4_right.bind (run row5390Orientation.signs 8 0x762072a992a797a5a275726370636072603232619570975061309076906370636072)) = box5390_4_gram6_run0 := by decide +kernel

private def box5390_4_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram6_run0.bind (run row5390Orientation.signs 8 0x762072a992a797a5a2757263706360726032))).map Grid.toRows)
private def box5390_4_gram6_run8 : Option (Grid 12) := box5390_4_gram6_run8Rows.map Grid.ofRows
private theorem box5390_4_gram6_run8_eq : (box5390_4_gram6_run0.bind (run row5390Orientation.signs 8 0x762072a992a797a5a2757263706360726032)) = box5390_4_gram6_run8 := by decide +kernel

private def box5390_4_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram6_run8.bind (run row5390Orientation.signs 1 0x7620))).map Grid.toRows)
private def box5390_4_gram6_run16 : Option (Grid 12) := box5390_4_gram6_run16Rows.map Grid.ofRows
private theorem box5390_4_gram6_run16_eq : (box5390_4_gram6_run8.bind (run row5390Orientation.signs 1 0x7620)) = box5390_4_gram6_run16 := by decide +kernel

private theorem box5390_4_gram6_run : box5390_4_gram4_right.bind (run row5390Orientation.signs 17 0x762072a992a797a5a275726370636072603232619570975061309076906370636072) = box5390_4_gram6_run16 :=
  run_from_eq row5390Orientation.signs 8 9 0x762072a992a797a5a275726370636072603232619570975061309076906370636072 box5390_4_gram6_run0_eq (run_from_eq row5390Orientation.signs 8 1 0x762072a992a797a5a2757263706360726032 box5390_4_gram6_run8_eq (box5390_4_gram6_run16_eq))

def box5390_4_gram6 : Tree 12 := .close 17 0x762072a992a797a5a275726370636072603232619570975061309076906370636072
private theorem box5390_4_gram6_checked : box5390_4_gram6.checkToFrom row5390Orientation.signs (fun _ => false) box5390_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box5390_4_gram6_run (by decide +kernel)

def box5390_4_gram4 : Tree 12 := .split 16 0x50626032321097a5a29595612130321051622130321021303210213032b5b265 6 7 (71828101735789) box5390_4_gram5 box5390_4_gram6
private theorem box5390_4_gram4_checked : box5390_4_gram4.checkToFrom row5390Orientation.signs (fun _ => false) box5390_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box5390_4_gram4_run box5390_4_gram4_left_eq box5390_4_gram4_right_eq box5390_4_gram5_checked box5390_4_gram6_checked

def box5390_4_gram2 : Tree 12 := .split 0 0x0 5 6 (67442454972547) box5390_4_gram3 box5390_4_gram4
private theorem box5390_4_gram2_checked : box5390_4_gram2.checkToFrom row5390Orientation.signs (fun _ => false) box5390_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box5390_4_gram2_run box5390_4_gram2_left_eq box5390_4_gram2_right_eq box5390_4_gram3_checked box5390_4_gram4_checked

private def box5390_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram1_right.bind (run row5390Orientation.signs 8 0x832183702130321082b6218681628062862180212130321032b570638672816260322130b2a882b5a29595a78576827697638672))).map Grid.toRows)
private def box5390_4_gram7_run0 : Option (Grid 12) := box5390_4_gram7_run0Rows.map Grid.ofRows
private theorem box5390_4_gram7_run0_eq : (box5390_4_gram1_right.bind (run row5390Orientation.signs 8 0x832183702130321082b6218681628062862180212130321032b570638672816260322130b2a882b5a29595a78576827697638672)) = box5390_4_gram7_run0 := by decide +kernel

private def box5390_4_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram7_run0.bind (run row5390Orientation.signs 8 0x832183702130321082b6218681628062862180212130321032b570638672816260322130))).map Grid.toRows)
private def box5390_4_gram7_run8 : Option (Grid 12) := box5390_4_gram7_run8Rows.map Grid.ofRows
private theorem box5390_4_gram7_run8_eq : (box5390_4_gram7_run0.bind (run row5390Orientation.signs 8 0x832183702130321082b6218681628062862180212130321032b570638672816260322130)) = box5390_4_gram7_run8 := by decide +kernel

private def box5390_4_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram7_run8.bind (run row5390Orientation.signs 8 0x832183702130321082b621868162806286218021))).map Grid.toRows)
private def box5390_4_gram7_run16 : Option (Grid 12) := box5390_4_gram7_run16Rows.map Grid.ofRows
private theorem box5390_4_gram7_run16_eq : (box5390_4_gram7_run8.bind (run row5390Orientation.signs 8 0x832183702130321082b621868162806286218021)) = box5390_4_gram7_run16 := by decide +kernel

private def box5390_4_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram7_run16.bind (run row5390Orientation.signs 2 0x83218370))).map Grid.toRows)
private def box5390_4_gram7_run24 : Option (Grid 12) := box5390_4_gram7_run24Rows.map Grid.ofRows
private theorem box5390_4_gram7_run24_eq : (box5390_4_gram7_run16.bind (run row5390Orientation.signs 2 0x83218370)) = box5390_4_gram7_run24 := by decide +kernel

private theorem box5390_4_gram7_run : box5390_4_gram1_right.bind (run row5390Orientation.signs 26 0x832183702130321082b6218681628062862180212130321032b570638672816260322130b2a882b5a29595a78576827697638672) = box5390_4_gram7_run24 :=
  run_from_eq row5390Orientation.signs 8 18 0x832183702130321082b6218681628062862180212130321032b570638672816260322130b2a882b5a29595a78576827697638672 box5390_4_gram7_run0_eq (run_from_eq row5390Orientation.signs 8 10 0x832183702130321082b6218681628062862180212130321032b570638672816260322130 box5390_4_gram7_run8_eq (run_from_eq row5390Orientation.signs 8 2 0x832183702130321082b621868162806286218021 box5390_4_gram7_run16_eq (box5390_4_gram7_run24_eq)))

def box5390_4_gram7 : Tree 12 := .close 26 0x832183702130321082b6218681628062862180212130321032b570638672816260322130b2a882b5a29595a78576827697638672
private theorem box5390_4_gram7_checked : box5390_4_gram7.checkToFrom row5390Orientation.signs (fun _ => false) box5390_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box5390_4_gram7_run (by decide +kernel)

def box5390_4_gram1 : Tree 12 := .split 9 0x321093622130321082b532b5b26521303210 6 7 (108049927941611) box5390_4_gram2 box5390_4_gram7
private theorem box5390_4_gram1_checked : box5390_4_gram1.checkToFrom row5390Orientation.signs (fun _ => false) box5390_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box5390_4_gram1_run box5390_4_gram1_left_eq box5390_4_gram1_right_eq box5390_4_gram2_checked box5390_4_gram7_checked

private def box5390_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram0_right.bind (run row5390Orientation.signs 8 0xa095a075907590535062a05290529561513065a797a5a29593659563765351625062605260323210))).map Grid.toRows)
private def box5390_4_gram8_run0 : Option (Grid 12) := box5390_4_gram8_run0Rows.map Grid.ofRows
private theorem box5390_4_gram8_run0_eq : (box5390_4_gram0_right.bind (run row5390Orientation.signs 8 0xa095a075907590535062a05290529561513065a797a5a29593659563765351625062605260323210)) = box5390_4_gram8_run0 := by decide +kernel

private def box5390_4_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram8_run0.bind (run row5390Orientation.signs 8 0xa095a075907590535062a05290529561513065a797a5a295))).map Grid.toRows)
private def box5390_4_gram8_run8 : Option (Grid 12) := box5390_4_gram8_run8Rows.map Grid.ofRows
private theorem box5390_4_gram8_run8_eq : (box5390_4_gram8_run0.bind (run row5390Orientation.signs 8 0xa095a075907590535062a05290529561513065a797a5a295)) = box5390_4_gram8_run8 := by decide +kernel

private def box5390_4_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_4_gram8_run8.bind (run row5390Orientation.signs 4 0xa095a07590759053))).map Grid.toRows)
private def box5390_4_gram8_run16 : Option (Grid 12) := box5390_4_gram8_run16Rows.map Grid.ofRows
private theorem box5390_4_gram8_run16_eq : (box5390_4_gram8_run8.bind (run row5390Orientation.signs 4 0xa095a07590759053)) = box5390_4_gram8_run16 := by decide +kernel

private theorem box5390_4_gram8_run : box5390_4_gram0_right.bind (run row5390Orientation.signs 20 0xa095a075907590535062a05290529561513065a797a5a29593659563765351625062605260323210) = box5390_4_gram8_run16 :=
  run_from_eq row5390Orientation.signs 8 12 0xa095a075907590535062a05290529561513065a797a5a29593659563765351625062605260323210 box5390_4_gram8_run0_eq (run_from_eq row5390Orientation.signs 8 4 0xa095a075907590535062a05290529561513065a797a5a295 box5390_4_gram8_run8_eq (box5390_4_gram8_run16_eq))

def box5390_4_gram8 : Tree 12 := .close 20 0xa095a075907590535062a05290529561513065a797a5a29593659563765351625062605260323210
private theorem box5390_4_gram8_checked : box5390_4_gram8.checkToFrom row5390Orientation.signs (fun _ => false) box5390_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box5390_4_gram8_run (by decide +kernel)

def box5390_4_gram0 : Tree 12 := .split 12 0x2130321065a776b332612130321085bab7a8516332612130 5 6 (112653875547002) box5390_4_gram1 box5390_4_gram8
private theorem box5390_4_gram0_checked : box5390_4_gram0.checkToFrom row5390Orientation.signs (fun _ => false) box5390_4_start = true :=
  Tree.checkToFrom_split_eq box5390_4_gram0_run box5390_4_gram0_left_eq box5390_4_gram0_right_eq box5390_4_gram1_checked box5390_4_gram8_checked

def box5390_4 : CoherenceTree 12 := .box box5390_4_gram0

theorem box5390_4_checked : box5390_4.withAngles row5390Pattern row5390Orientation.signs row5390Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5390Pattern) (s := row5390Orientation.signs) (cuts := row5390Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box5390_4_gram0)
    box5390_4_start_eq box5390_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
