module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15.Bounds

/-! # Gram checks for row 12286 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12286_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram0_left.bind (run row12286Orientation.signs 2 0x64ba64b9))).map Grid.toRows)
private def box12286_15_gram1_run0 : Option (Grid 12) := box12286_15_gram1_run0Rows.map Grid.ofRows
private theorem box12286_15_gram1_run0_eq : (box12286_15_gram0_left.bind (run row12286Orientation.signs 2 0x64ba64b9)) = box12286_15_gram1_run0 := by decide +kernel

private theorem box12286_15_gram1_run : box12286_15_gram0_left.bind (run row12286Orientation.signs 2 0x64ba64b9) = box12286_15_gram1_run0 :=
  box12286_15_gram1_run0_eq

private def box12286_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram1_run0 0 0 5 6 (96290559511274) false).map Grid.toRows)
private def box12286_15_gram1_left : Option (Grid 12) := box12286_15_gram1_leftRows.map Grid.ofRows
private theorem box12286_15_gram1_left_eq : splitChild? row12286Orientation.signs box12286_15_gram1_run0 0 0 5 6 (96290559511274) false = box12286_15_gram1_left := by decide +kernel

private def box12286_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram1_run0 0 0 5 6 (96290559511274) true).map Grid.toRows)
private def box12286_15_gram1_right : Option (Grid 12) := box12286_15_gram1_rightRows.map Grid.ofRows
private theorem box12286_15_gram1_right_eq : splitChild? row12286Orientation.signs box12286_15_gram1_run0 0 0 5 6 (96290559511274) true = box12286_15_gram1_right := by decide +kernel

private def box12286_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram1_left.bind (run row12286Orientation.signs 19 0x2130321021303210213032103260608286958295b685b8659265658286958295b68592656582))).map Grid.toRows)
private def box12286_15_gram2_run0 : Option (Grid 12) := box12286_15_gram2_run0Rows.map Grid.ofRows
private theorem box12286_15_gram2_run0_eq : (box12286_15_gram1_left.bind (run row12286Orientation.signs 19 0x2130321021303210213032103260608286958295b685b8659265658286958295b68592656582)) = box12286_15_gram2_run0 := by decide +kernel

private theorem box12286_15_gram2_run : box12286_15_gram1_left.bind (run row12286Orientation.signs 19 0x2130321021303210213032103260608286958295b685b8659265658286958295b68592656582) = box12286_15_gram2_run0 :=
  box12286_15_gram2_run0_eq

private def box12286_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram2_run0 0 0 6 11 (-133855454935984) false).map Grid.toRows)
private def box12286_15_gram2_left : Option (Grid 12) := box12286_15_gram2_leftRows.map Grid.ofRows
private theorem box12286_15_gram2_left_eq : splitChild? row12286Orientation.signs box12286_15_gram2_run0 0 0 6 11 (-133855454935984) false = box12286_15_gram2_left := by decide +kernel

private def box12286_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram2_run0 0 0 6 11 (-133855454935984) true).map Grid.toRows)
private def box12286_15_gram2_right : Option (Grid 12) := box12286_15_gram2_rightRows.map Grid.ofRows
private theorem box12286_15_gram2_right_eq : splitChild? row12286Orientation.signs box12286_15_gram2_run0 0 0 6 11 (-133855454935984) true = box12286_15_gram2_right := by decide +kernel

private def box12286_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram2_left.bind (run row12286Orientation.signs 26 0xb1a6b176a176b685b86561a46582a172a142427174a672a6429682956130b12064ba64b963b7a7b692b672b6b265b06221303210))).map Grid.toRows)
private def box12286_15_gram3_run0 : Option (Grid 12) := box12286_15_gram3_run0Rows.map Grid.ofRows
private theorem box12286_15_gram3_run0_eq : (box12286_15_gram2_left.bind (run row12286Orientation.signs 26 0xb1a6b176a176b685b86561a46582a172a142427174a672a6429682956130b12064ba64b963b7a7b692b672b6b265b06221303210)) = box12286_15_gram3_run0 := by decide +kernel

private theorem box12286_15_gram3_run : box12286_15_gram2_left.bind (run row12286Orientation.signs 26 0xb1a6b176a176b685b86561a46582a172a142427174a672a6429682956130b12064ba64b963b7a7b692b672b6b265b06221303210) = box12286_15_gram3_run0 :=
  box12286_15_gram3_run0_eq

def box12286_15_gram3 : Tree 12 := .close 26 0xb1a6b176a176b685b86561a46582a172a142427174a672a6429682956130b12064ba64b963b7a7b692b672b6b265b06221303210
private theorem box12286_15_gram3_checked : box12286_15_gram3.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box12286_15_gram3_run (by decide +kernel)

private def box12286_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram2_right.bind (run row12286Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12286_15_gram4_run0 : Option (Grid 12) := box12286_15_gram4_run0Rows.map Grid.ofRows
private theorem box12286_15_gram4_run0_eq : (box12286_15_gram2_right.bind (run row12286Orientation.signs 1 0xa7b6)) = box12286_15_gram4_run0 := by decide +kernel

private theorem box12286_15_gram4_run : box12286_15_gram2_right.bind (run row12286Orientation.signs 1 0xa7b6) = box12286_15_gram4_run0 :=
  box12286_15_gram4_run0_eq

private def box12286_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram4_run0 0 0 5 6 (79291811603502) false).map Grid.toRows)
private def box12286_15_gram4_left : Option (Grid 12) := box12286_15_gram4_leftRows.map Grid.ofRows
private theorem box12286_15_gram4_left_eq : splitChild? row12286Orientation.signs box12286_15_gram4_run0 0 0 5 6 (79291811603502) false = box12286_15_gram4_left := by decide +kernel

private def box12286_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram4_run0 0 0 5 6 (79291811603502) true).map Grid.toRows)
private def box12286_15_gram4_right : Option (Grid 12) := box12286_15_gram4_rightRows.map Grid.ofRows
private theorem box12286_15_gram4_right_eq : splitChild? row12286Orientation.signs box12286_15_gram4_run0 0 0 5 6 (79291811603502) true = box12286_15_gram4_right := by decide +kernel

private def box12286_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram4_left.bind (run row12286Orientation.signs 32 0x907474537043905250424031431040964375706574537543905240315360431075b6409692656582608250829052402174a64296508664958295926550628652))).map Grid.toRows)
private def box12286_15_gram5_run0 : Option (Grid 12) := box12286_15_gram5_run0Rows.map Grid.ofRows
private theorem box12286_15_gram5_run0_eq : (box12286_15_gram4_left.bind (run row12286Orientation.signs 32 0x907474537043905250424031431040964375706574537543905240315360431075b6409692656582608250829052402174a64296508664958295926550628652)) = box12286_15_gram5_run0 := by decide +kernel

private theorem box12286_15_gram5_run : box12286_15_gram4_left.bind (run row12286Orientation.signs 32 0x907474537043905250424031431040964375706574537543905240315360431075b6409692656582608250829052402174a64296508664958295926550628652) = box12286_15_gram5_run0 :=
  box12286_15_gram5_run0_eq

def box12286_15_gram5 : Tree 12 := .close 32 0x907474537043905250424031431040964375706574537543905240315360431075b6409692656582608250829052402174a64296508664958295926550628652
private theorem box12286_15_gram5_checked : box12286_15_gram5.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box12286_15_gram5_run (by decide +kernel)

private def box12286_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram4_right.bind (run row12286Orientation.signs 9 0x406553605086608250828695829584659265))).map Grid.toRows)
private def box12286_15_gram6_run0 : Option (Grid 12) := box12286_15_gram6_run0Rows.map Grid.ofRows
private theorem box12286_15_gram6_run0_eq : (box12286_15_gram4_right.bind (run row12286Orientation.signs 9 0x406553605086608250828695829584659265)) = box12286_15_gram6_run0 := by decide +kernel

private theorem box12286_15_gram6_run : box12286_15_gram4_right.bind (run row12286Orientation.signs 9 0x406553605086608250828695829584659265) = box12286_15_gram6_run0 :=
  box12286_15_gram6_run0_eq

private def box12286_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram6_run0 0 0 6 11 (-122762061297868) false).map Grid.toRows)
private def box12286_15_gram6_left : Option (Grid 12) := box12286_15_gram6_leftRows.map Grid.ofRows
private theorem box12286_15_gram6_left_eq : splitChild? row12286Orientation.signs box12286_15_gram6_run0 0 0 6 11 (-122762061297868) false = box12286_15_gram6_left := by decide +kernel

private def box12286_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram6_run0 0 0 6 11 (-122762061297868) true).map Grid.toRows)
private def box12286_15_gram6_right : Option (Grid 12) := box12286_15_gram6_rightRows.map Grid.ofRows
private theorem box12286_15_gram6_right_eq : splitChild? row12286Orientation.signs box12286_15_gram6_run0 0 0 6 11 (-122762061297868) true = box12286_15_gram6_right := by decide +kernel

private def box12286_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram6_left.bind (run row12286Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12286_15_gram7_run0 : Option (Grid 12) := box12286_15_gram7_run0Rows.map Grid.ofRows
private theorem box12286_15_gram7_run0_eq : (box12286_15_gram6_left.bind (run row12286Orientation.signs 1 0xb065)) = box12286_15_gram7_run0 := by decide +kernel

private theorem box12286_15_gram7_run : box12286_15_gram6_left.bind (run row12286Orientation.signs 1 0xb065) = box12286_15_gram7_run0 :=
  box12286_15_gram7_run0_eq

def box12286_15_gram7 : Tree 12 := .close 1 0xb065
private theorem box12286_15_gram7_checked : box12286_15_gram7.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box12286_15_gram7_run (by decide +kernel)

private def box12286_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram6_right.bind (run row12286Orientation.signs 32 0x74a64296437574534052427140316480431074a642964375406540316480431074a643758465406540316480431074a6437540316480431074a6437540316480431074a6406540316480431040314310403143104031437574a67062a7b675b672b6))).map Grid.toRows)
private def box12286_15_gram8_run0 : Option (Grid 12) := box12286_15_gram8_run0Rows.map Grid.ofRows
private theorem box12286_15_gram8_run0_eq : (box12286_15_gram6_right.bind (run row12286Orientation.signs 32 0x74a64296437574534052427140316480431074a642964375406540316480431074a643758465406540316480431074a6437540316480431074a6437540316480431074a6406540316480431040314310403143104031437574a67062a7b675b672b6)) = box12286_15_gram8_run0 := by decide +kernel

private def box12286_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram8_run0.bind (run row12286Orientation.signs 17 0x74a64296437574534052427140316480431074a642964375406540316480431074a6))).map Grid.toRows)
private def box12286_15_gram8_run32 : Option (Grid 12) := box12286_15_gram8_run32Rows.map Grid.ofRows
private theorem box12286_15_gram8_run32_eq : (box12286_15_gram8_run0.bind (run row12286Orientation.signs 17 0x74a64296437574534052427140316480431074a642964375406540316480431074a6)) = box12286_15_gram8_run32 := by decide +kernel

private theorem box12286_15_gram8_run : box12286_15_gram6_right.bind (run row12286Orientation.signs 49 0x74a64296437574534052427140316480431074a642964375406540316480431074a643758465406540316480431074a6437540316480431074a6437540316480431074a6406540316480431040314310403143104031437574a67062a7b675b672b6) = box12286_15_gram8_run32 :=
  run_from_eq row12286Orientation.signs 32 17 0x74a64296437574534052427140316480431074a642964375406540316480431074a643758465406540316480431074a6437540316480431074a6437540316480431074a6406540316480431040314310403143104031437574a67062a7b675b672b6 box12286_15_gram8_run0_eq (box12286_15_gram8_run32_eq)

private def box12286_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram8_run32 0 0 5 6 (87791185557388) false).map Grid.toRows)
private def box12286_15_gram8_left : Option (Grid 12) := box12286_15_gram8_leftRows.map Grid.ofRows
private theorem box12286_15_gram8_left_eq : splitChild? row12286Orientation.signs box12286_15_gram8_run32 0 0 5 6 (87791185557388) false = box12286_15_gram8_left := by decide +kernel

private def box12286_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram8_run32 0 0 5 6 (87791185557388) true).map Grid.toRows)
private def box12286_15_gram8_right : Option (Grid 12) := box12286_15_gram8_rightRows.map Grid.ofRows
private theorem box12286_15_gram8_right_eq : splitChild? row12286Orientation.signs box12286_15_gram8_run32 0 0 5 6 (87791185557388) true = box12286_15_gram8_right := by decide +kernel

private def box12286_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram8_left.bind (run row12286Orientation.signs 17 0x7430431074a640967094609490746054745390524052504242714031648053604310))).map Grid.toRows)
private def box12286_15_gram9_run0 : Option (Grid 12) := box12286_15_gram9_run0Rows.map Grid.ofRows
private theorem box12286_15_gram9_run0_eq : (box12286_15_gram8_left.bind (run row12286Orientation.signs 17 0x7430431074a640967094609490746054745390524052504242714031648053604310)) = box12286_15_gram9_run0 := by decide +kernel

private theorem box12286_15_gram9_run : box12286_15_gram8_left.bind (run row12286Orientation.signs 17 0x7430431074a640967094609490746054745390524052504242714031648053604310) = box12286_15_gram9_run0 :=
  box12286_15_gram9_run0_eq

def box12286_15_gram9 : Tree 12 := .close 17 0x7430431074a640967094609490746054745390524052504242714031648053604310
private theorem box12286_15_gram9_checked : box12286_15_gram9.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box12286_15_gram9_run (by decide +kernel)

private def box12286_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram8_right.bind (run row12286Orientation.signs 17 0x7430431074a640967094609490746054745390524052504242714031648053604310))).map Grid.toRows)
private def box12286_15_gram10_run0 : Option (Grid 12) := box12286_15_gram10_run0Rows.map Grid.ofRows
private theorem box12286_15_gram10_run0_eq : (box12286_15_gram8_right.bind (run row12286Orientation.signs 17 0x7430431074a640967094609490746054745390524052504242714031648053604310)) = box12286_15_gram10_run0 := by decide +kernel

private theorem box12286_15_gram10_run : box12286_15_gram8_right.bind (run row12286Orientation.signs 17 0x7430431074a640967094609490746054745390524052504242714031648053604310) = box12286_15_gram10_run0 :=
  box12286_15_gram10_run0_eq

def box12286_15_gram10 : Tree 12 := .close 17 0x7430431074a640967094609490746054745390524052504242714031648053604310
private theorem box12286_15_gram10_checked : box12286_15_gram10.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box12286_15_gram10_run (by decide +kernel)

def box12286_15_gram8 : Tree 12 := .split 49 0x74a64296437574534052427140316480431074a642964375406540316480431074a643758465406540316480431074a6437540316480431074a6437540316480431074a6406540316480431040314310403143104031437574a67062a7b675b672b6 5 6 (87791185557388) box12286_15_gram9 box12286_15_gram10
private theorem box12286_15_gram8_checked : box12286_15_gram8.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box12286_15_gram8_run box12286_15_gram8_left_eq box12286_15_gram8_right_eq box12286_15_gram9_checked box12286_15_gram10_checked

def box12286_15_gram6 : Tree 12 := .split 9 0x406553605086608250828695829584659265 6 11 (-122762061297868) box12286_15_gram7 box12286_15_gram8
private theorem box12286_15_gram6_checked : box12286_15_gram6.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box12286_15_gram6_run box12286_15_gram6_left_eq box12286_15_gram6_right_eq box12286_15_gram7_checked box12286_15_gram8_checked

def box12286_15_gram4 : Tree 12 := .split 1 0xa7b6 5 6 (79291811603502) box12286_15_gram5 box12286_15_gram6
private theorem box12286_15_gram4_checked : box12286_15_gram4.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12286_15_gram4_run box12286_15_gram4_left_eq box12286_15_gram4_right_eq box12286_15_gram5_checked box12286_15_gram6_checked

def box12286_15_gram2 : Tree 12 := .split 19 0x2130321021303210213032103260608286958295b685b8659265658286958295b68592656582 6 11 (-133855454935984) box12286_15_gram3 box12286_15_gram4
private theorem box12286_15_gram2_checked : box12286_15_gram2.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12286_15_gram2_run box12286_15_gram2_left_eq box12286_15_gram2_right_eq box12286_15_gram3_checked box12286_15_gram4_checked

private def box12286_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram1_right.bind (run row12286Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12286_15_gram11_run0 : Option (Grid 12) := box12286_15_gram11_run0Rows.map Grid.ofRows
private theorem box12286_15_gram11_run0_eq : (box12286_15_gram1_right.bind (run row12286Orientation.signs 1 0xb065)) = box12286_15_gram11_run0 := by decide +kernel

private theorem box12286_15_gram11_run : box12286_15_gram1_right.bind (run row12286Orientation.signs 1 0xb065) = box12286_15_gram11_run0 :=
  box12286_15_gram11_run0_eq

def box12286_15_gram11 : Tree 12 := .close 1 0xb065
private theorem box12286_15_gram11_checked : box12286_15_gram11.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box12286_15_gram11_run (by decide +kernel)

def box12286_15_gram1 : Tree 12 := .split 2 0x64ba64b9 5 6 (96290559511274) box12286_15_gram2 box12286_15_gram11
theorem box12286_15_gram1_checked : box12286_15_gram1.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12286_15_gram1_run box12286_15_gram1_left_eq box12286_15_gram1_right_eq box12286_15_gram2_checked box12286_15_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
