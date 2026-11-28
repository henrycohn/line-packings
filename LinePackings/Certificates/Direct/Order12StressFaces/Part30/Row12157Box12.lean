module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12157_12_start : Option (Grid 12) := box12157_12_startRows.map Grid.ofRows
private theorem box12157_12_start_eq : (some (angleStart row12157Pattern row12157Cuts (208221114021707, 208590549928640))) = box12157_12_start := by decide +kernel

private def box12157_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_12_start.bind (run row12157Orientation.signs 27 0x64b9b5a9b4a997b69576b276a26560523210a6b9b6a964a9a9b697b6b9a65062605221303210b6a9a964506260522130b29650624031))).map Grid.toRows)
private def box12157_12_gram0_run0 : Option (Grid 12) := box12157_12_gram0_run0Rows.map Grid.ofRows
private theorem box12157_12_gram0_run0_eq : (box12157_12_start.bind (run row12157Orientation.signs 27 0x64b9b5a9b4a997b69576b276a26560523210a6b9b6a964a9a9b697b6b9a65062605221303210b6a9a964506260522130b29650624031)) = box12157_12_gram0_run0 := by decide +kernel

private theorem box12157_12_gram0_run : box12157_12_start.bind (run row12157Orientation.signs 27 0x64b9b5a9b4a997b69576b276a26560523210a6b9b6a964a9a9b697b6b9a65062605221303210b6a9a964506260522130b29650624031) = box12157_12_gram0_run0 :=
  box12157_12_gram0_run0_eq

private def box12157_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_12_gram0_run0 0 0 5 11 (-134887559279347) false).map Grid.toRows)
private def box12157_12_gram0_left : Option (Grid 12) := box12157_12_gram0_leftRows.map Grid.ofRows
private theorem box12157_12_gram0_left_eq : splitChild? row12157Orientation.signs box12157_12_gram0_run0 0 0 5 11 (-134887559279347) false = box12157_12_gram0_left := by decide +kernel

private def box12157_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_12_gram0_run0 0 0 5 11 (-134887559279347) true).map Grid.toRows)
private def box12157_12_gram0_right : Option (Grid 12) := box12157_12_gram0_rightRows.map Grid.ofRows
private theorem box12157_12_gram0_right_eq : splitChild? row12157Orientation.signs box12157_12_gram0_run0 0 0 5 11 (-134887559279347) true = box12157_12_gram0_right := by decide +kernel

private def box12157_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_12_gram0_left.bind (run row12157Orientation.signs 1 0xb375))).map Grid.toRows)
private def box12157_12_gram1_run0 : Option (Grid 12) := box12157_12_gram1_run0Rows.map Grid.ofRows
private theorem box12157_12_gram1_run0_eq : (box12157_12_gram0_left.bind (run row12157Orientation.signs 1 0xb375)) = box12157_12_gram1_run0 := by decide +kernel

private theorem box12157_12_gram1_run : box12157_12_gram0_left.bind (run row12157Orientation.signs 1 0xb375) = box12157_12_gram1_run0 :=
  box12157_12_gram1_run0_eq

private def box12157_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_12_gram1_run0 0 0 5 11 (-171493620436808) false).map Grid.toRows)
private def box12157_12_gram1_left : Option (Grid 12) := box12157_12_gram1_leftRows.map Grid.ofRows
private theorem box12157_12_gram1_left_eq : splitChild? row12157Orientation.signs box12157_12_gram1_run0 0 0 5 11 (-171493620436808) false = box12157_12_gram1_left := by decide +kernel

private def box12157_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_12_gram1_run0 0 0 5 11 (-171493620436808) true).map Grid.toRows)
private def box12157_12_gram1_right : Option (Grid 12) := box12157_12_gram1_rightRows.map Grid.ofRows
private theorem box12157_12_gram1_right_eq : splitChild? row12157Orientation.signs box12157_12_gram1_run0 0 0 5 11 (-171493620436808) true = box12157_12_gram1_right := by decide +kernel

private def box12157_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_12_gram1_left.bind (run row12157Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12157_12_gram2_run0 : Option (Grid 12) := box12157_12_gram2_run0Rows.map Grid.ofRows
private theorem box12157_12_gram2_run0_eq : (box12157_12_gram1_left.bind (run row12157Orientation.signs 1 0xb065)) = box12157_12_gram2_run0 := by decide +kernel

private theorem box12157_12_gram2_run : box12157_12_gram1_left.bind (run row12157Orientation.signs 1 0xb065) = box12157_12_gram2_run0 :=
  box12157_12_gram2_run0_eq

def box12157_12_gram2 : Tree 12 := .close 1 0xb065
private theorem box12157_12_gram2_checked : box12157_12_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box12157_12_gram2_run (by decide +kernel)

private def box12157_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_12_gram1_right.bind (run row12157Orientation.signs 2 0xa3b8a8b5))).map Grid.toRows)
private def box12157_12_gram3_run0 : Option (Grid 12) := box12157_12_gram3_run0Rows.map Grid.ofRows
private theorem box12157_12_gram3_run0_eq : (box12157_12_gram1_right.bind (run row12157Orientation.signs 2 0xa3b8a8b5)) = box12157_12_gram3_run0 := by decide +kernel

private theorem box12157_12_gram3_run : box12157_12_gram1_right.bind (run row12157Orientation.signs 2 0xa3b8a8b5) = box12157_12_gram3_run0 :=
  box12157_12_gram3_run0_eq

private def box12157_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_12_gram3_run0 0 0 6 11 (48262354773858) false).map Grid.toRows)
private def box12157_12_gram3_left : Option (Grid 12) := box12157_12_gram3_leftRows.map Grid.ofRows
private theorem box12157_12_gram3_left_eq : splitChild? row12157Orientation.signs box12157_12_gram3_run0 0 0 6 11 (48262354773858) false = box12157_12_gram3_left := by decide +kernel

private def box12157_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_12_gram3_run0 0 0 6 11 (48262354773858) true).map Grid.toRows)
private def box12157_12_gram3_right : Option (Grid 12) := box12157_12_gram3_rightRows.map Grid.ofRows
private theorem box12157_12_gram3_right_eq : splitChild? row12157Orientation.signs box12157_12_gram3_run0 0 0 6 11 (48262354773858) true = box12157_12_gram3_right := by decide +kernel

private def box12157_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_12_gram3_left.bind (run row12157Orientation.signs 5 0x86a9b4a964a9a9b695b6))).map Grid.toRows)
private def box12157_12_gram4_run0 : Option (Grid 12) := box12157_12_gram4_run0Rows.map Grid.ofRows
private theorem box12157_12_gram4_run0_eq : (box12157_12_gram3_left.bind (run row12157Orientation.signs 5 0x86a9b4a964a9a9b695b6)) = box12157_12_gram4_run0 := by decide +kernel

private theorem box12157_12_gram4_run : box12157_12_gram3_left.bind (run row12157Orientation.signs 5 0x86a9b4a964a9a9b695b6) = box12157_12_gram4_run0 :=
  box12157_12_gram4_run0_eq

private def box12157_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_12_gram4_run0 0 0 5 11 (-153190589858078) false).map Grid.toRows)
private def box12157_12_gram4_left : Option (Grid 12) := box12157_12_gram4_leftRows.map Grid.ofRows
private theorem box12157_12_gram4_left_eq : splitChild? row12157Orientation.signs box12157_12_gram4_run0 0 0 5 11 (-153190589858078) false = box12157_12_gram4_left := by decide +kernel

private def box12157_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_12_gram4_run0 0 0 5 11 (-153190589858078) true).map Grid.toRows)
private def box12157_12_gram4_right : Option (Grid 12) := box12157_12_gram4_rightRows.map Grid.ofRows
private theorem box12157_12_gram4_right_eq : splitChild? row12157Orientation.signs box12157_12_gram4_run0 0 0 5 11 (-153190589858078) true = box12157_12_gram4_right := by decide +kernel

private def box12157_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_12_gram4_left.bind (run row12157Orientation.signs 30 0x8063865363b2b39263926082936263523241213043204210321032b842b686a5b2a542958265213086a953b832b895b6a2b6a286a8b586b5b375b265))).map Grid.toRows)
private def box12157_12_gram5_run0 : Option (Grid 12) := box12157_12_gram5_run0Rows.map Grid.ofRows
private theorem box12157_12_gram5_run0_eq : (box12157_12_gram4_left.bind (run row12157Orientation.signs 30 0x8063865363b2b39263926082936263523241213043204210321032b842b686a5b2a542958265213086a953b832b895b6a2b6a286a8b586b5b375b265)) = box12157_12_gram5_run0 := by decide +kernel

private theorem box12157_12_gram5_run : box12157_12_gram4_left.bind (run row12157Orientation.signs 30 0x8063865363b2b39263926082936263523241213043204210321032b842b686a5b2a542958265213086a953b832b895b6a2b6a286a8b586b5b375b265) = box12157_12_gram5_run0 :=
  box12157_12_gram5_run0_eq

def box12157_12_gram5 : Tree 12 := .close 30 0x8063865363b2b39263926082936263523241213043204210321032b842b686a5b2a542958265213086a953b832b895b6a2b6a286a8b586b5b375b265
private theorem box12157_12_gram5_checked : box12157_12_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box12157_12_gram5_run (by decide +kernel)

private def box12157_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_12_gram4_right.bind (run row12157Orientation.signs 32 0x321021b9b164b183816361b26392b36263522130612032106194b183817391b22130329887b693b563a5b295936592658265b1838173876295ba86a9a3b853b8a8b586b5b265))).map Grid.toRows)
private def box12157_12_gram6_run0 : Option (Grid 12) := box12157_12_gram6_run0Rows.map Grid.ofRows
private theorem box12157_12_gram6_run0_eq : (box12157_12_gram4_right.bind (run row12157Orientation.signs 32 0x321021b9b164b183816361b26392b36263522130612032106194b183817391b22130329887b693b563a5b295936592658265b1838173876295ba86a9a3b853b8a8b586b5b265)) = box12157_12_gram6_run0 := by decide +kernel

private def box12157_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_12_gram6_run0.bind (run row12157Orientation.signs 3 0x321021b9b164))).map Grid.toRows)
private def box12157_12_gram6_run32 : Option (Grid 12) := box12157_12_gram6_run32Rows.map Grid.ofRows
private theorem box12157_12_gram6_run32_eq : (box12157_12_gram6_run0.bind (run row12157Orientation.signs 3 0x321021b9b164)) = box12157_12_gram6_run32 := by decide +kernel

private theorem box12157_12_gram6_run : box12157_12_gram4_right.bind (run row12157Orientation.signs 35 0x321021b9b164b183816361b26392b36263522130612032106194b183817391b22130329887b693b563a5b295936592658265b1838173876295ba86a9a3b853b8a8b586b5b265) = box12157_12_gram6_run32 :=
  run_from_eq row12157Orientation.signs 32 3 0x321021b9b164b183816361b26392b36263522130612032106194b183817391b22130329887b693b563a5b295936592658265b1838173876295ba86a9a3b853b8a8b586b5b265 box12157_12_gram6_run0_eq (box12157_12_gram6_run32_eq)

def box12157_12_gram6 : Tree 12 := .close 35 0x321021b9b164b183816361b26392b36263522130612032106194b183817391b22130329887b693b563a5b295936592658265b1838173876295ba86a9a3b853b8a8b586b5b265
private theorem box12157_12_gram6_checked : box12157_12_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box12157_12_gram6_run (by decide +kernel)

def box12157_12_gram4 : Tree 12 := .split 5 0x86a9b4a964a9a9b695b6 5 11 (-153190589858078) box12157_12_gram5 box12157_12_gram6
private theorem box12157_12_gram4_checked : box12157_12_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box12157_12_gram4_run box12157_12_gram4_left_eq box12157_12_gram4_right_eq box12157_12_gram5_checked box12157_12_gram6_checked

private def box12157_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_12_gram3_right.bind (run row12157Orientation.signs 23 0x3210219797b672b6b9a697a672a6b2a572a532a5a295a365b265a2659265213095baa6b953b8a9b6a7b695b6b9a6))).map Grid.toRows)
private def box12157_12_gram7_run0 : Option (Grid 12) := box12157_12_gram7_run0Rows.map Grid.ofRows
private theorem box12157_12_gram7_run0_eq : (box12157_12_gram3_right.bind (run row12157Orientation.signs 23 0x3210219797b672b6b9a697a672a6b2a572a532a5a295a365b265a2659265213095baa6b953b8a9b6a7b695b6b9a6)) = box12157_12_gram7_run0 := by decide +kernel

private theorem box12157_12_gram7_run : box12157_12_gram3_right.bind (run row12157Orientation.signs 23 0x3210219797b672b6b9a697a672a6b2a572a532a5a295a365b265a2659265213095baa6b953b8a9b6a7b695b6b9a6) = box12157_12_gram7_run0 :=
  box12157_12_gram7_run0_eq

def box12157_12_gram7 : Tree 12 := .close 23 0x3210219797b672b6b9a697a672a6b2a572a532a5a295a365b265a2659265213095baa6b953b8a9b6a7b695b6b9a6
private theorem box12157_12_gram7_checked : box12157_12_gram7.checkToFrom row12157Orientation.signs (fun _ => false) box12157_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box12157_12_gram7_run (by decide +kernel)

def box12157_12_gram3 : Tree 12 := .split 2 0xa3b8a8b5 6 11 (48262354773858) box12157_12_gram4 box12157_12_gram7
private theorem box12157_12_gram3_checked : box12157_12_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box12157_12_gram3_run box12157_12_gram3_left_eq box12157_12_gram3_right_eq box12157_12_gram4_checked box12157_12_gram7_checked

def box12157_12_gram1 : Tree 12 := .split 1 0xb375 5 11 (-171493620436808) box12157_12_gram2 box12157_12_gram3
private theorem box12157_12_gram1_checked : box12157_12_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_12_gram1_run box12157_12_gram1_left_eq box12157_12_gram1_right_eq box12157_12_gram2_checked box12157_12_gram3_checked

private def box12157_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_12_gram0_right.bind (run row12157Orientation.signs 32 0x81929142814291322130421084a93298a8b59365926595636352403193214321213043104210321091724021213032102130329842b693b5b29572954285936595ba54ba))).map Grid.toRows)
private def box12157_12_gram8_run0 : Option (Grid 12) := box12157_12_gram8_run0Rows.map Grid.ofRows
private theorem box12157_12_gram8_run0_eq : (box12157_12_gram0_right.bind (run row12157Orientation.signs 32 0x81929142814291322130421084a93298a8b59365926595636352403193214321213043104210321091724021213032102130329842b693b5b29572954285936595ba54ba)) = box12157_12_gram8_run0 := by decide +kernel

private def box12157_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_12_gram8_run0.bind (run row12157Orientation.signs 2 0x81929142))).map Grid.toRows)
private def box12157_12_gram8_run32 : Option (Grid 12) := box12157_12_gram8_run32Rows.map Grid.ofRows
private theorem box12157_12_gram8_run32_eq : (box12157_12_gram8_run0.bind (run row12157Orientation.signs 2 0x81929142)) = box12157_12_gram8_run32 := by decide +kernel

private theorem box12157_12_gram8_run : box12157_12_gram0_right.bind (run row12157Orientation.signs 34 0x81929142814291322130421084a93298a8b59365926595636352403193214321213043104210321091724021213032102130329842b693b5b29572954285936595ba54ba) = box12157_12_gram8_run32 :=
  run_from_eq row12157Orientation.signs 32 2 0x81929142814291322130421084a93298a8b59365926595636352403193214321213043104210321091724021213032102130329842b693b5b29572954285936595ba54ba box12157_12_gram8_run0_eq (box12157_12_gram8_run32_eq)

def box12157_12_gram8 : Tree 12 := .close 34 0x81929142814291322130421084a93298a8b59365926595636352403193214321213043104210321091724021213032102130329842b693b5b29572954285936595ba54ba
private theorem box12157_12_gram8_checked : box12157_12_gram8.checkToFrom row12157Orientation.signs (fun _ => false) box12157_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_12_gram8_run (by decide +kernel)

def box12157_12_gram0 : Tree 12 := .split 27 0x64b9b5a9b4a997b69576b276a26560523210a6b9b6a964a9a9b697b6b9a65062605221303210b6a9a964506260522130b29650624031 5 11 (-134887559279347) box12157_12_gram1 box12157_12_gram8
private theorem box12157_12_gram0_checked : box12157_12_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_12_start = true :=
  Tree.checkToFrom_split_eq box12157_12_gram0_run box12157_12_gram0_left_eq box12157_12_gram0_right_eq box12157_12_gram1_checked box12157_12_gram8_checked

def box12157_12 : CoherenceTree 12 := .box box12157_12_gram0

theorem box12157_12_checked : box12157_12.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12157_12_gram0)
    box12157_12_start_eq box12157_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
