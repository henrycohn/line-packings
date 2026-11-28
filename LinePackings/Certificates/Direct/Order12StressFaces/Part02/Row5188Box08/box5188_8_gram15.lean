module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box08.Bounds

/-! # Gram checks for row 5188 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_8_gram15_run : box5188_8_gram1_right.bind (run row5188Orientation.signs 0 0x0) = box5188_8_gram1_right :=
  run_from_zero row5188Orientation.signs 0 box5188_8_gram1_right

private def box5188_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram1_right 0 0 2 9 (68451477373796) false).map Grid.toRows)
private def box5188_8_gram15_left : Option (Grid 12) := box5188_8_gram15_leftRows.map Grid.ofRows
private theorem box5188_8_gram15_left_eq : splitChild? row5188Orientation.signs box5188_8_gram1_right 0 0 2 9 (68451477373796) false = box5188_8_gram15_left := by decide +kernel

private def box5188_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram1_right 0 0 2 9 (68451477373796) true).map Grid.toRows)
private def box5188_8_gram15_right : Option (Grid 12) := box5188_8_gram15_rightRows.map Grid.ofRows
private theorem box5188_8_gram15_right_eq : splitChild? row5188Orientation.signs box5188_8_gram1_right 0 0 2 9 (68451477373796) true = box5188_8_gram15_right := by decide +kernel

private theorem box5188_8_gram16_run : box5188_8_gram15_left.bind (run row5188Orientation.signs 0 0x0) = box5188_8_gram15_left :=
  run_from_zero row5188Orientation.signs 0 box5188_8_gram15_left

private def box5188_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram15_left 0 0 3 9 (-66202668362982) false).map Grid.toRows)
private def box5188_8_gram16_left : Option (Grid 12) := box5188_8_gram16_leftRows.map Grid.ofRows
private theorem box5188_8_gram16_left_eq : splitChild? row5188Orientation.signs box5188_8_gram15_left 0 0 3 9 (-66202668362982) false = box5188_8_gram16_left := by decide +kernel

private def box5188_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram15_left 0 0 3 9 (-66202668362982) true).map Grid.toRows)
private def box5188_8_gram16_right : Option (Grid 12) := box5188_8_gram16_rightRows.map Grid.ofRows
private theorem box5188_8_gram16_right_eq : splitChild? row5188Orientation.signs box5188_8_gram15_left 0 0 3 9 (-66202668362982) true = box5188_8_gram16_right := by decide +kernel

private def box5188_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram16_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_8_gram17_run0 : Option (Grid 12) := box5188_8_gram17_run0Rows.map Grid.ofRows
private theorem box5188_8_gram17_run0_eq : (box5188_8_gram16_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_8_gram17_run0 := by decide +kernel

private theorem box5188_8_gram17_run : box5188_8_gram16_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_8_gram17_run0 :=
  box5188_8_gram17_run0_eq

private def box5188_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram17_run0 0 0 2 3 (82735117254352) false).map Grid.toRows)
private def box5188_8_gram17_left : Option (Grid 12) := box5188_8_gram17_leftRows.map Grid.ofRows
private theorem box5188_8_gram17_left_eq : splitChild? row5188Orientation.signs box5188_8_gram17_run0 0 0 2 3 (82735117254352) false = box5188_8_gram17_left := by decide +kernel

private def box5188_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram17_run0 0 0 2 3 (82735117254352) true).map Grid.toRows)
private def box5188_8_gram17_right : Option (Grid 12) := box5188_8_gram17_rightRows.map Grid.ofRows
private theorem box5188_8_gram17_right_eq : splitChild? row5188Orientation.signs box5188_8_gram17_run0 0 0 2 3 (82735117254352) true = box5188_8_gram17_right := by decide +kernel

private def box5188_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram17_left.bind (run row5188Orientation.signs 8 0x536221305120506232616521613021305120519250629132603232616130603272302130))).map Grid.toRows)
private def box5188_8_gram18_run0 : Option (Grid 12) := box5188_8_gram18_run0Rows.map Grid.ofRows
private theorem box5188_8_gram18_run0_eq : (box5188_8_gram17_left.bind (run row5188Orientation.signs 8 0x536221305120506232616521613021305120519250629132603232616130603272302130)) = box5188_8_gram18_run0 := by decide +kernel

private def box5188_8_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram18_run0.bind (run row5188Orientation.signs 8 0x5362213051205062326165216130213051205192))).map Grid.toRows)
private def box5188_8_gram18_run8 : Option (Grid 12) := box5188_8_gram18_run8Rows.map Grid.ofRows
private theorem box5188_8_gram18_run8_eq : (box5188_8_gram18_run0.bind (run row5188Orientation.signs 8 0x5362213051205062326165216130213051205192)) = box5188_8_gram18_run8 := by decide +kernel

private def box5188_8_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram18_run8.bind (run row5188Orientation.signs 2 0x53622130))).map Grid.toRows)
private def box5188_8_gram18_run16 : Option (Grid 12) := box5188_8_gram18_run16Rows.map Grid.ofRows
private theorem box5188_8_gram18_run16_eq : (box5188_8_gram18_run8.bind (run row5188Orientation.signs 2 0x53622130)) = box5188_8_gram18_run16 := by decide +kernel

private theorem box5188_8_gram18_run : box5188_8_gram17_left.bind (run row5188Orientation.signs 18 0x536221305120506232616521613021305120519250629132603232616130603272302130) = box5188_8_gram18_run16 :=
  run_from_eq row5188Orientation.signs 8 10 0x536221305120506232616521613021305120519250629132603232616130603272302130 box5188_8_gram18_run0_eq (run_from_eq row5188Orientation.signs 8 2 0x5362213051205062326165216130213051205192 box5188_8_gram18_run8_eq (box5188_8_gram18_run16_eq))

private def box5188_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram18_run16 0 0 2 9 (45341255885944) false).map Grid.toRows)
private def box5188_8_gram18_left : Option (Grid 12) := box5188_8_gram18_leftRows.map Grid.ofRows
private theorem box5188_8_gram18_left_eq : splitChild? row5188Orientation.signs box5188_8_gram18_run16 0 0 2 9 (45341255885944) false = box5188_8_gram18_left := by decide +kernel

private def box5188_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram18_run16 0 0 2 9 (45341255885944) true).map Grid.toRows)
private def box5188_8_gram18_right : Option (Grid 12) := box5188_8_gram18_rightRows.map Grid.ofRows
private theorem box5188_8_gram18_right_eq : splitChild? row5188Orientation.signs box5188_8_gram18_run16 0 0 2 9 (45341255885944) true = box5188_8_gram18_right := by decide +kernel

private def box5188_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram18_left.bind (run row5188Orientation.signs 8 0x21636152513253977521729572935192))).map Grid.toRows)
private def box5188_8_gram19_run0 : Option (Grid 12) := box5188_8_gram19_run0Rows.map Grid.ofRows
private theorem box5188_8_gram19_run0_eq : (box5188_8_gram18_left.bind (run row5188Orientation.signs 8 0x21636152513253977521729572935192)) = box5188_8_gram19_run0 := by decide +kernel

private theorem box5188_8_gram19_run : box5188_8_gram18_left.bind (run row5188Orientation.signs 8 0x21636152513253977521729572935192) = box5188_8_gram19_run0 :=
  box5188_8_gram19_run0_eq

def box5188_8_gram19 : Tree 12 := .close 8 0x21636152513253977521729572935192
private theorem box5188_8_gram19_checked : box5188_8_gram19.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box5188_8_gram19_run (by decide +kernel)

private def box5188_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram18_right.bind (run row5188Orientation.signs 8 0x216361525132213053973297729575217295519271325132752172955163539251929132))).map Grid.toRows)
private def box5188_8_gram20_run0 : Option (Grid 12) := box5188_8_gram20_run0Rows.map Grid.ofRows
private theorem box5188_8_gram20_run0_eq : (box5188_8_gram18_right.bind (run row5188Orientation.signs 8 0x216361525132213053973297729575217295519271325132752172955163539251929132)) = box5188_8_gram20_run0 := by decide +kernel

private def box5188_8_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram20_run0.bind (run row5188Orientation.signs 8 0x2163615251322130539732977295752172955192))).map Grid.toRows)
private def box5188_8_gram20_run8 : Option (Grid 12) := box5188_8_gram20_run8Rows.map Grid.ofRows
private theorem box5188_8_gram20_run8_eq : (box5188_8_gram20_run0.bind (run row5188Orientation.signs 8 0x2163615251322130539732977295752172955192)) = box5188_8_gram20_run8 := by decide +kernel

private def box5188_8_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram20_run8.bind (run row5188Orientation.signs 2 0x21636152))).map Grid.toRows)
private def box5188_8_gram20_run16 : Option (Grid 12) := box5188_8_gram20_run16Rows.map Grid.ofRows
private theorem box5188_8_gram20_run16_eq : (box5188_8_gram20_run8.bind (run row5188Orientation.signs 2 0x21636152)) = box5188_8_gram20_run16 := by decide +kernel

private theorem box5188_8_gram20_run : box5188_8_gram18_right.bind (run row5188Orientation.signs 18 0x216361525132213053973297729575217295519271325132752172955163539251929132) = box5188_8_gram20_run16 :=
  run_from_eq row5188Orientation.signs 8 10 0x216361525132213053973297729575217295519271325132752172955163539251929132 box5188_8_gram20_run0_eq (run_from_eq row5188Orientation.signs 8 2 0x2163615251322130539732977295752172955192 box5188_8_gram20_run8_eq (box5188_8_gram20_run16_eq))

def box5188_8_gram20 : Tree 12 := .close 18 0x216361525132213053973297729575217295519271325132752172955163539251929132
private theorem box5188_8_gram20_checked : box5188_8_gram20.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box5188_8_gram20_run (by decide +kernel)

def box5188_8_gram18 : Tree 12 := .split 18 0x536221305120506232616521613021305120519250629132603232616130603272302130 2 9 (45341255885944) box5188_8_gram19 box5188_8_gram20
private theorem box5188_8_gram18_checked : box5188_8_gram18.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box5188_8_gram18_run box5188_8_gram18_left_eq box5188_8_gram18_right_eq box5188_8_gram19_checked box5188_8_gram20_checked

private def box5188_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram17_right.bind (run row5188Orientation.signs 8 0x5397549240314321754042305120b265549253625062913261326032403143214230321040316521432142302130512032105192506291326132603240314321423021304210321040316521432121305120421032102130321042939063519250622130))).map Grid.toRows)
private def box5188_8_gram21_run0 : Option (Grid 12) := box5188_8_gram21_run0Rows.map Grid.ofRows
private theorem box5188_8_gram21_run0_eq : (box5188_8_gram17_right.bind (run row5188Orientation.signs 8 0x5397549240314321754042305120b265549253625062913261326032403143214230321040316521432142302130512032105192506291326132603240314321423021304210321040316521432121305120421032102130321042939063519250622130)) = box5188_8_gram21_run0 := by decide +kernel

private def box5188_8_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram21_run0.bind (run row5188Orientation.signs 8 0x5397549240314321754042305120b2655492536250629132613260324031432142303210403165214321423021305120321051925062913261326032403143214230213042103210403165214321213051204210))).map Grid.toRows)
private def box5188_8_gram21_run8 : Option (Grid 12) := box5188_8_gram21_run8Rows.map Grid.ofRows
private theorem box5188_8_gram21_run8_eq : (box5188_8_gram21_run0.bind (run row5188Orientation.signs 8 0x5397549240314321754042305120b2655492536250629132613260324031432142303210403165214321423021305120321051925062913261326032403143214230213042103210403165214321213051204210)) = box5188_8_gram21_run8 := by decide +kernel

private def box5188_8_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram21_run8.bind (run row5188Orientation.signs 8 0x5397549240314321754042305120b26554925362506291326132603240314321423032104031652143214230213051203210519250629132613260324031432142302130))).map Grid.toRows)
private def box5188_8_gram21_run16 : Option (Grid 12) := box5188_8_gram21_run16Rows.map Grid.ofRows
private theorem box5188_8_gram21_run16_eq : (box5188_8_gram21_run8.bind (run row5188Orientation.signs 8 0x5397549240314321754042305120b26554925362506291326132603240314321423032104031652143214230213051203210519250629132613260324031432142302130)) = box5188_8_gram21_run16 := by decide +kernel

private def box5188_8_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram21_run16.bind (run row5188Orientation.signs 8 0x5397549240314321754042305120b265549253625062913261326032403143214230321040316521432142302130512032105192))).map Grid.toRows)
private def box5188_8_gram21_run24 : Option (Grid 12) := box5188_8_gram21_run24Rows.map Grid.ofRows
private theorem box5188_8_gram21_run24_eq : (box5188_8_gram21_run16.bind (run row5188Orientation.signs 8 0x5397549240314321754042305120b265549253625062913261326032403143214230321040316521432142302130512032105192)) = box5188_8_gram21_run24 := by decide +kernel

private def box5188_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram21_run24.bind (run row5188Orientation.signs 8 0x5397549240314321754042305120b2655492536250629132613260324031432142303210))).map Grid.toRows)
private def box5188_8_gram21_run32 : Option (Grid 12) := box5188_8_gram21_run32Rows.map Grid.ofRows
private theorem box5188_8_gram21_run32_eq : (box5188_8_gram21_run24.bind (run row5188Orientation.signs 8 0x5397549240314321754042305120b2655492536250629132613260324031432142303210)) = box5188_8_gram21_run32 := by decide +kernel

private def box5188_8_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram21_run32.bind (run row5188Orientation.signs 8 0x5397549240314321754042305120b26554925362))).map Grid.toRows)
private def box5188_8_gram21_run40 : Option (Grid 12) := box5188_8_gram21_run40Rows.map Grid.ofRows
private theorem box5188_8_gram21_run40_eq : (box5188_8_gram21_run32.bind (run row5188Orientation.signs 8 0x5397549240314321754042305120b26554925362)) = box5188_8_gram21_run40 := by decide +kernel

private def box5188_8_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram21_run40.bind (run row5188Orientation.signs 2 0x53975492))).map Grid.toRows)
private def box5188_8_gram21_run48 : Option (Grid 12) := box5188_8_gram21_run48Rows.map Grid.ofRows
private theorem box5188_8_gram21_run48_eq : (box5188_8_gram21_run40.bind (run row5188Orientation.signs 2 0x53975492)) = box5188_8_gram21_run48 := by decide +kernel

private theorem box5188_8_gram21_run : box5188_8_gram17_right.bind (run row5188Orientation.signs 50 0x5397549240314321754042305120b265549253625062913261326032403143214230321040316521432142302130512032105192506291326132603240314321423021304210321040316521432121305120421032102130321042939063519250622130) = box5188_8_gram21_run48 :=
  run_from_eq row5188Orientation.signs 8 42 0x5397549240314321754042305120b265549253625062913261326032403143214230321040316521432142302130512032105192506291326132603240314321423021304210321040316521432121305120421032102130321042939063519250622130 box5188_8_gram21_run0_eq (run_from_eq row5188Orientation.signs 8 34 0x5397549240314321754042305120b2655492536250629132613260324031432142303210403165214321423021305120321051925062913261326032403143214230213042103210403165214321213051204210 box5188_8_gram21_run8_eq (run_from_eq row5188Orientation.signs 8 26 0x5397549240314321754042305120b26554925362506291326132603240314321423032104031652143214230213051203210519250629132613260324031432142302130 box5188_8_gram21_run16_eq (run_from_eq row5188Orientation.signs 8 18 0x5397549240314321754042305120b265549253625062913261326032403143214230321040316521432142302130512032105192 box5188_8_gram21_run24_eq (run_from_eq row5188Orientation.signs 8 10 0x5397549240314321754042305120b2655492536250629132613260324031432142303210 box5188_8_gram21_run32_eq (run_from_eq row5188Orientation.signs 8 2 0x5397549240314321754042305120b26554925362 box5188_8_gram21_run40_eq (box5188_8_gram21_run48_eq))))))

private def box5188_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram21_run48 0 0 2 9 (45341255885944) false).map Grid.toRows)
private def box5188_8_gram21_left : Option (Grid 12) := box5188_8_gram21_leftRows.map Grid.ofRows
private theorem box5188_8_gram21_left_eq : splitChild? row5188Orientation.signs box5188_8_gram21_run48 0 0 2 9 (45341255885944) false = box5188_8_gram21_left := by decide +kernel

private def box5188_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram21_run48 0 0 2 9 (45341255885944) true).map Grid.toRows)
private def box5188_8_gram21_right : Option (Grid 12) := box5188_8_gram21_rightRows.map Grid.ofRows
private theorem box5188_8_gram21_right_eq : splitChild? row5188Orientation.signs box5188_8_gram21_run48 0 0 2 9 (45341255885944) true = box5188_8_gram21_right := by decide +kernel

private def box5188_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram21_left.bind (run row5188Orientation.signs 8 0x92b1b26161b5b165b194b453b152652143215490423053205397b396b36551925092905296329132903240319621432175404230))).map Grid.toRows)
private def box5188_8_gram22_run0 : Option (Grid 12) := box5188_8_gram22_run0Rows.map Grid.ofRows
private theorem box5188_8_gram22_run0_eq : (box5188_8_gram21_left.bind (run row5188Orientation.signs 8 0x92b1b26161b5b165b194b453b152652143215490423053205397b396b36551925092905296329132903240319621432175404230)) = box5188_8_gram22_run0 := by decide +kernel

private def box5188_8_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram22_run0.bind (run row5188Orientation.signs 8 0x92b1b26161b5b165b194b453b152652143215490423053205397b396b365519250929052))).map Grid.toRows)
private def box5188_8_gram22_run8 : Option (Grid 12) := box5188_8_gram22_run8Rows.map Grid.ofRows
private theorem box5188_8_gram22_run8_eq : (box5188_8_gram22_run0.bind (run row5188Orientation.signs 8 0x92b1b26161b5b165b194b453b152652143215490423053205397b396b365519250929052)) = box5188_8_gram22_run8 := by decide +kernel

private def box5188_8_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram22_run8.bind (run row5188Orientation.signs 8 0x92b1b26161b5b165b194b453b152652143215490))).map Grid.toRows)
private def box5188_8_gram22_run16 : Option (Grid 12) := box5188_8_gram22_run16Rows.map Grid.ofRows
private theorem box5188_8_gram22_run16_eq : (box5188_8_gram22_run8.bind (run row5188Orientation.signs 8 0x92b1b26161b5b165b194b453b152652143215490)) = box5188_8_gram22_run16 := by decide +kernel

private def box5188_8_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram22_run16.bind (run row5188Orientation.signs 2 0x92b1b261))).map Grid.toRows)
private def box5188_8_gram22_run24 : Option (Grid 12) := box5188_8_gram22_run24Rows.map Grid.ofRows
private theorem box5188_8_gram22_run24_eq : (box5188_8_gram22_run16.bind (run row5188Orientation.signs 2 0x92b1b261)) = box5188_8_gram22_run24 := by decide +kernel

private theorem box5188_8_gram22_run : box5188_8_gram21_left.bind (run row5188Orientation.signs 26 0x92b1b26161b5b165b194b453b152652143215490423053205397b396b36551925092905296329132903240319621432175404230) = box5188_8_gram22_run24 :=
  run_from_eq row5188Orientation.signs 8 18 0x92b1b26161b5b165b194b453b152652143215490423053205397b396b36551925092905296329132903240319621432175404230 box5188_8_gram22_run0_eq (run_from_eq row5188Orientation.signs 8 10 0x92b1b26161b5b165b194b453b152652143215490423053205397b396b365519250929052 box5188_8_gram22_run8_eq (run_from_eq row5188Orientation.signs 8 2 0x92b1b26161b5b165b194b453b152652143215490 box5188_8_gram22_run16_eq (box5188_8_gram22_run24_eq)))

def box5188_8_gram22 : Tree 12 := .close 26 0x92b1b26161b5b165b194b453b152652143215490423053205397b396b36551925092905296329132903240319621432175404230
private theorem box5188_8_gram22_checked : box5188_8_gram22.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box5188_8_gram22_run (by decide +kernel)

private def box5188_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram21_right.bind (run row5188Orientation.signs 8 0x41626152513264214230213064b95397329772957293b45375437243549264524031962143217540b365429354925392))).map Grid.toRows)
private def box5188_8_gram23_run0 : Option (Grid 12) := box5188_8_gram23_run0Rows.map Grid.ofRows
private theorem box5188_8_gram23_run0_eq : (box5188_8_gram21_right.bind (run row5188Orientation.signs 8 0x41626152513264214230213064b95397329772957293b45375437243549264524031962143217540b365429354925392)) = box5188_8_gram23_run0 := by decide +kernel

private def box5188_8_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram23_run0.bind (run row5188Orientation.signs 8 0x41626152513264214230213064b95397329772957293b4537543724354926452))).map Grid.toRows)
private def box5188_8_gram23_run8 : Option (Grid 12) := box5188_8_gram23_run8Rows.map Grid.ofRows
private theorem box5188_8_gram23_run8_eq : (box5188_8_gram23_run0.bind (run row5188Orientation.signs 8 0x41626152513264214230213064b95397329772957293b4537543724354926452)) = box5188_8_gram23_run8 := by decide +kernel

private def box5188_8_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram23_run8.bind (run row5188Orientation.signs 8 0x41626152513264214230213064b95397))).map Grid.toRows)
private def box5188_8_gram23_run16 : Option (Grid 12) := box5188_8_gram23_run16Rows.map Grid.ofRows
private theorem box5188_8_gram23_run16_eq : (box5188_8_gram23_run8.bind (run row5188Orientation.signs 8 0x41626152513264214230213064b95397)) = box5188_8_gram23_run16 := by decide +kernel

private theorem box5188_8_gram23_run : box5188_8_gram21_right.bind (run row5188Orientation.signs 24 0x41626152513264214230213064b95397329772957293b45375437243549264524031962143217540b365429354925392) = box5188_8_gram23_run16 :=
  run_from_eq row5188Orientation.signs 8 16 0x41626152513264214230213064b95397329772957293b45375437243549264524031962143217540b365429354925392 box5188_8_gram23_run0_eq (run_from_eq row5188Orientation.signs 8 8 0x41626152513264214230213064b95397329772957293b4537543724354926452 box5188_8_gram23_run8_eq (box5188_8_gram23_run16_eq))

def box5188_8_gram23 : Tree 12 := .close 24 0x41626152513264214230213064b95397329772957293b45375437243549264524031962143217540b365429354925392
private theorem box5188_8_gram23_checked : box5188_8_gram23.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box5188_8_gram23_run (by decide +kernel)

def box5188_8_gram21 : Tree 12 := .split 50 0x5397549240314321754042305120b265549253625062913261326032403143214230321040316521432142302130512032105192506291326132603240314321423021304210321040316521432121305120421032102130321042939063519250622130 2 9 (45341255885944) box5188_8_gram22 box5188_8_gram23
private theorem box5188_8_gram21_checked : box5188_8_gram21.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box5188_8_gram21_run box5188_8_gram21_left_eq box5188_8_gram21_right_eq box5188_8_gram22_checked box5188_8_gram23_checked

def box5188_8_gram17 : Tree 12 := .split 1 0x5397 2 3 (82735117254352) box5188_8_gram18 box5188_8_gram21
private theorem box5188_8_gram17_checked : box5188_8_gram17.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box5188_8_gram17_run box5188_8_gram17_left_eq box5188_8_gram17_right_eq box5188_8_gram18_checked box5188_8_gram21_checked

private def box5188_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram16_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_8_gram24_run0 : Option (Grid 12) := box5188_8_gram24_run0Rows.map Grid.ofRows
private theorem box5188_8_gram24_run0_eq : (box5188_8_gram16_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_8_gram24_run0 := by decide +kernel

private theorem box5188_8_gram24_run : box5188_8_gram16_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_8_gram24_run0 :=
  box5188_8_gram24_run0_eq

private def box5188_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram24_run0 0 0 2 3 (82735117254352) false).map Grid.toRows)
private def box5188_8_gram24_left : Option (Grid 12) := box5188_8_gram24_leftRows.map Grid.ofRows
private theorem box5188_8_gram24_left_eq : splitChild? row5188Orientation.signs box5188_8_gram24_run0 0 0 2 3 (82735117254352) false = box5188_8_gram24_left := by decide +kernel

private def box5188_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram24_run0 0 0 2 3 (82735117254352) true).map Grid.toRows)
private def box5188_8_gram24_right : Option (Grid 12) := box5188_8_gram24_rightRows.map Grid.ofRows
private theorem box5188_8_gram24_right_eq : splitChild? row5188Orientation.signs box5188_8_gram24_run0 0 0 2 3 (82735117254352) true = box5188_8_gram24_right := by decide +kernel

private def box5188_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram24_left.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b195516353626032326165216130516353626521519451635362913260323261652151205062652121305120506232616521613051205194216390635062963291326032326172302130))).map Grid.toRows)
private def box5188_8_gram25_run0 : Option (Grid 12) := box5188_8_gram25_run0Rows.map Grid.ofRows
private theorem box5188_8_gram25_run0_eq : (box5188_8_gram24_left.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b195516353626032326165216130516353626521519451635362913260323261652151205062652121305120506232616521613051205194216390635062963291326032326172302130)) = box5188_8_gram25_run0 := by decide +kernel

private def box5188_8_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram25_run0.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b1955163536260323261652161305163536265215194516353629132603232616521512050626521213051205062326165216130512051942163))).map Grid.toRows)
private def box5188_8_gram25_run8 : Option (Grid 12) := box5188_8_gram25_run8Rows.map Grid.ofRows
private theorem box5188_8_gram25_run8_eq : (box5188_8_gram25_run0.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b1955163536260323261652161305163536265215194516353629132603232616521512050626521213051205062326165216130512051942163)) = box5188_8_gram25_run8 := by decide +kernel

private def box5188_8_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram25_run8.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b19551635362603232616521613051635362652151945163536291326032326165215120506265212130))).map Grid.toRows)
private def box5188_8_gram25_run16 : Option (Grid 12) := box5188_8_gram25_run16Rows.map Grid.ofRows
private theorem box5188_8_gram25_run16_eq : (box5188_8_gram25_run8.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b19551635362603232616521613051635362652151945163536291326032326165215120506265212130)) = box5188_8_gram25_run16 := by decide +kernel

private def box5188_8_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram25_run16.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b195516353626032326165216130516353626521519451635362))).map Grid.toRows)
private def box5188_8_gram25_run24 : Option (Grid 12) := box5188_8_gram25_run24Rows.map Grid.ofRows
private theorem box5188_8_gram25_run24_eq : (box5188_8_gram25_run16.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b195516353626032326165216130516353626521519451635362)) = box5188_8_gram25_run24 := by decide +kernel

private def box5188_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram25_run24.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b1955163536260323261))).map Grid.toRows)
private def box5188_8_gram25_run32 : Option (Grid 12) := box5188_8_gram25_run32Rows.map Grid.ofRows
private theorem box5188_8_gram25_run32_eq : (box5188_8_gram25_run24.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b1955163536260323261)) = box5188_8_gram25_run32 := by decide +kernel

private def box5188_8_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram25_run32.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362))).map Grid.toRows)
private def box5188_8_gram25_run40 : Option (Grid 12) := box5188_8_gram25_run40Rows.map Grid.ofRows
private theorem box5188_8_gram25_run40_eq : (box5188_8_gram25_run32.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362)) = box5188_8_gram25_run40 := by decide +kernel

private def box5188_8_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram25_run40.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b3655163965353625062965291329032326165216130213051635362))).map Grid.toRows)
private def box5188_8_gram25_run48 : Option (Grid 12) := box5188_8_gram25_run48Rows.map Grid.ofRows
private theorem box5188_8_gram25_run48_eq : (box5188_8_gram25_run40.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b3655163965353625062965291329032326165216130213051635362)) = box5188_8_gram25_run48 := by decide +kernel

private def box5188_8_gram25_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram25_run48.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b36551639653536250629652))).map Grid.toRows)
private def box5188_8_gram25_run56 : Option (Grid 12) := box5188_8_gram25_run56Rows.map Grid.ofRows
private theorem box5188_8_gram25_run56_eq : (box5188_8_gram25_run48.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b7935163536265212130b396b36551639653536250629652)) = box5188_8_gram25_run56 := by decide +kernel

private def box5188_8_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram25_run56.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b793516353626521))).map Grid.toRows)
private def box5188_8_gram25_run64 : Option (Grid 12) := box5188_8_gram25_run64Rows.map Grid.ofRows
private theorem box5188_8_gram25_run64_eq : (box5188_8_gram25_run56.bind (run row5188Orientation.signs 8 0xb265b165b194516353626521b487b793516353626521)) = box5188_8_gram25_run64 := by decide +kernel

private def box5188_8_gram25_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram25_run64.bind (run row5188Orientation.signs 3 0xb265b165b194))).map Grid.toRows)
private def box5188_8_gram25_run72 : Option (Grid 12) := box5188_8_gram25_run72Rows.map Grid.ofRows
private theorem box5188_8_gram25_run72_eq : (box5188_8_gram25_run64.bind (run row5188Orientation.signs 3 0xb265b165b194)) = box5188_8_gram25_run72 := by decide +kernel

private theorem box5188_8_gram25_run : box5188_8_gram24_left.bind (run row5188Orientation.signs 75 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b195516353626032326165216130516353626521519451635362913260323261652151205062652121305120506232616521613051205194216390635062963291326032326172302130) = box5188_8_gram25_run72 :=
  run_from_eq row5188Orientation.signs 8 67 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b195516353626032326165216130516353626521519451635362913260323261652151205062652121305120506232616521613051205194216390635062963291326032326172302130 box5188_8_gram25_run0_eq (run_from_eq row5188Orientation.signs 8 59 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b1955163536260323261652161305163536265215194516353629132603232616521512050626521213051205062326165216130512051942163 box5188_8_gram25_run8_eq (run_from_eq row5188Orientation.signs 8 51 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b19551635362603232616521613051635362652151945163536291326032326165215120506265212130 box5188_8_gram25_run16_eq (run_from_eq row5188Orientation.signs 8 43 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b195516353626032326165216130516353626521519451635362 box5188_8_gram25_run24_eq (run_from_eq row5188Orientation.signs 8 35 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b1955163536260323261 box5188_8_gram25_run32_eq (run_from_eq row5188Orientation.signs 8 27 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362 box5188_8_gram25_run40_eq (run_from_eq row5188Orientation.signs 8 19 0xb265b165b194516353626521b487b7935163536265212130b396b3655163965353625062965291329032326165216130213051635362 box5188_8_gram25_run48_eq (run_from_eq row5188Orientation.signs 8 11 0xb265b165b194516353626521b487b7935163536265212130b396b36551639653536250629652 box5188_8_gram25_run56_eq (run_from_eq row5188Orientation.signs 8 3 0xb265b165b194516353626521b487b793516353626521 box5188_8_gram25_run64_eq (box5188_8_gram25_run72_eq)))))))))

private def box5188_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram25_run72 0 0 2 9 (45341255885944) false).map Grid.toRows)
private def box5188_8_gram25_left : Option (Grid 12) := box5188_8_gram25_leftRows.map Grid.ofRows
private theorem box5188_8_gram25_left_eq : splitChild? row5188Orientation.signs box5188_8_gram25_run72 0 0 2 9 (45341255885944) false = box5188_8_gram25_left := by decide +kernel

private def box5188_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram25_run72 0 0 2 9 (45341255885944) true).map Grid.toRows)
private def box5188_8_gram25_right : Option (Grid 12) := box5188_8_gram25_rightRows.map Grid.ofRows
private theorem box5188_8_gram25_right_eq : splitChild? row5188Orientation.signs box5188_8_gram25_run72 0 0 2 9 (45341255885944) true = box5188_8_gram25_right := by decide +kernel

private def box5188_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram25_left.bind (run row5188Orientation.signs 8 0xb165b194b45165215490b470b165b065b19451925092b062905291329032b291))).map Grid.toRows)
private def box5188_8_gram26_run0 : Option (Grid 12) := box5188_8_gram26_run0Rows.map Grid.ofRows
private theorem box5188_8_gram26_run0_eq : (box5188_8_gram25_left.bind (run row5188Orientation.signs 8 0xb165b194b45165215490b470b165b065b19451925092b062905291329032b291)) = box5188_8_gram26_run0 := by decide +kernel

private def box5188_8_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram26_run0.bind (run row5188Orientation.signs 8 0xb165b194b45165215490b470b165b065))).map Grid.toRows)
private def box5188_8_gram26_run8 : Option (Grid 12) := box5188_8_gram26_run8Rows.map Grid.ofRows
private theorem box5188_8_gram26_run8_eq : (box5188_8_gram26_run0.bind (run row5188Orientation.signs 8 0xb165b194b45165215490b470b165b065)) = box5188_8_gram26_run8 := by decide +kernel

private theorem box5188_8_gram26_run : box5188_8_gram25_left.bind (run row5188Orientation.signs 16 0xb165b194b45165215490b470b165b065b19451925092b062905291329032b291) = box5188_8_gram26_run8 :=
  run_from_eq row5188Orientation.signs 8 8 0xb165b194b45165215490b470b165b065b19451925092b062905291329032b291 box5188_8_gram26_run0_eq (box5188_8_gram26_run8_eq)

def box5188_8_gram26 : Tree 12 := .close 16 0xb165b194b45165215490b470b165b065b19451925092b062905291329032b291
private theorem box5188_8_gram26_checked : box5188_8_gram26.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box5188_8_gram26_run (by decide +kernel)

private def box5188_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram25_right.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655194b154549391b25492b261b25165214321b47051b6b194429340314321b470427072954295b165b0655194759350925362b062506291329032b25165214290))).map Grid.toRows)
private def box5188_8_gram27_run0 : Option (Grid 12) := box5188_8_gram27_run0Rows.map Grid.ofRows
private theorem box5188_8_gram27_run0_eq : (box5188_8_gram25_right.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655194b154549391b25492b261b25165214321b47051b6b194429340314321b470427072954295b165b0655194759350925362b062506291329032b25165214290)) = box5188_8_gram27_run0 := by decide +kernel

private def box5188_8_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram27_run0.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655194b154549391b25492b261b25165214321b47051b6b194429340314321b470427072954295b165b065519475935092))).map Grid.toRows)
private def box5188_8_gram27_run8 : Option (Grid 12) := box5188_8_gram27_run8Rows.map Grid.ofRows
private theorem box5188_8_gram27_run8_eq : (box5188_8_gram27_run0.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655194b154549391b25492b261b25165214321b47051b6b194429340314321b470427072954295b165b065519475935092)) = box5188_8_gram27_run8 := by decide +kernel

private def box5188_8_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram27_run8.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655194b154549391b25492b261b25165214321b47051b6b194429340314321b470))).map Grid.toRows)
private def box5188_8_gram27_run16 : Option (Grid 12) := box5188_8_gram27_run16Rows.map Grid.ofRows
private theorem box5188_8_gram27_run16_eq : (box5188_8_gram27_run8.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655194b154549391b25492b261b25165214321b47051b6b194429340314321b470)) = box5188_8_gram27_run16 := by decide +kernel

private def box5188_8_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram27_run16.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655194b154549391b25492b261b2516521))).map Grid.toRows)
private def box5188_8_gram27_run24 : Option (Grid 12) := box5188_8_gram27_run24Rows.map Grid.ofRows
private theorem box5188_8_gram27_run24_eq : (box5188_8_gram27_run16.bind (run row5188Orientation.signs 8 0xb541b52151b6b1655194b154549391b25492b261b2516521)) = box5188_8_gram27_run24 := by decide +kernel

private def box5188_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram27_run24.bind (run row5188Orientation.signs 4 0xb541b52151b6b165))).map Grid.toRows)
private def box5188_8_gram27_run32 : Option (Grid 12) := box5188_8_gram27_run32Rows.map Grid.ofRows
private theorem box5188_8_gram27_run32_eq : (box5188_8_gram27_run24.bind (run row5188Orientation.signs 4 0xb541b52151b6b165)) = box5188_8_gram27_run32 := by decide +kernel

private theorem box5188_8_gram27_run : box5188_8_gram25_right.bind (run row5188Orientation.signs 36 0xb541b52151b6b1655194b154549391b25492b261b25165214321b47051b6b194429340314321b470427072954295b165b0655194759350925362b062506291329032b25165214290) = box5188_8_gram27_run32 :=
  run_from_eq row5188Orientation.signs 8 28 0xb541b52151b6b1655194b154549391b25492b261b25165214321b47051b6b194429340314321b470427072954295b165b0655194759350925362b062506291329032b25165214290 box5188_8_gram27_run0_eq (run_from_eq row5188Orientation.signs 8 20 0xb541b52151b6b1655194b154549391b25492b261b25165214321b47051b6b194429340314321b470427072954295b165b065519475935092 box5188_8_gram27_run8_eq (run_from_eq row5188Orientation.signs 8 12 0xb541b52151b6b1655194b154549391b25492b261b25165214321b47051b6b194429340314321b470 box5188_8_gram27_run16_eq (run_from_eq row5188Orientation.signs 8 4 0xb541b52151b6b1655194b154549391b25492b261b2516521 box5188_8_gram27_run24_eq (box5188_8_gram27_run32_eq))))

def box5188_8_gram27 : Tree 12 := .close 36 0xb541b52151b6b1655194b154549391b25492b261b25165214321b47051b6b194429340314321b470427072954295b165b0655194759350925362b062506291329032b25165214290
private theorem box5188_8_gram27_checked : box5188_8_gram27.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box5188_8_gram27_run (by decide +kernel)

def box5188_8_gram25 : Tree 12 := .split 75 0xb265b165b194516353626521b487b7935163536265212130b396b365516396535362506296529132903232616521613021305163536260323261652151635362652151635362652161302130b195516353626032326165216130516353626521519451635362913260323261652151205062652121305120506232616521613051205194216390635062963291326032326172302130 2 9 (45341255885944) box5188_8_gram26 box5188_8_gram27
private theorem box5188_8_gram25_checked : box5188_8_gram25.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box5188_8_gram25_run box5188_8_gram25_left_eq box5188_8_gram25_right_eq box5188_8_gram26_checked box5188_8_gram27_checked

private def box5188_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram24_right.bind (run row5188Orientation.signs 8 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365b15290529132425165212130532051203210b26551925092506291326132903260326521213051203210b3969063539251925062963291326032213032102130))).map Grid.toRows)
private def box5188_8_gram28_run0 : Option (Grid 12) := box5188_8_gram28_run0Rows.map Grid.ofRows
private theorem box5188_8_gram28_run0_eq : (box5188_8_gram24_right.bind (run row5188Orientation.signs 8 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365b15290529132425165212130532051203210b26551925092506291326132903260326521213051203210b3969063539251925062963291326032213032102130)) = box5188_8_gram28_run0 := by decide +kernel

private def box5188_8_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram28_run0.bind (run row5188Orientation.signs 8 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365b15290529132425165212130532051203210b26551925092506291326132903260326521213051203210b39690635392))).map Grid.toRows)
private def box5188_8_gram28_run8 : Option (Grid 12) := box5188_8_gram28_run8Rows.map Grid.ofRows
private theorem box5188_8_gram28_run8_eq : (box5188_8_gram28_run0.bind (run row5188Orientation.signs 8 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365b15290529132425165212130532051203210b26551925092506291326132903260326521213051203210b39690635392)) = box5188_8_gram28_run8 := by decide +kernel

private def box5188_8_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram28_run8.bind (run row5188Orientation.signs 8 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365b15290529132425165212130532051203210b265519250925062913261329032))).map Grid.toRows)
private def box5188_8_gram28_run16 : Option (Grid 12) := box5188_8_gram28_run16Rows.map Grid.ofRows
private theorem box5188_8_gram28_run16_eq : (box5188_8_gram28_run8.bind (run row5188Orientation.signs 8 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365b15290529132425165212130532051203210b265519250925062913261329032)) = box5188_8_gram28_run16 := by decide +kernel

private def box5188_8_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram28_run16.bind (run row5188Orientation.signs 8 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365b1529052913242516521213053205120))).map Grid.toRows)
private def box5188_8_gram28_run24 : Option (Grid 12) := box5188_8_gram28_run24Rows.map Grid.ofRows
private theorem box5188_8_gram28_run24_eq : (box5188_8_gram28_run16.bind (run row5188Orientation.signs 8 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365b1529052913242516521213053205120)) = box5188_8_gram28_run24 := by decide +kernel

private def box5188_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram28_run24.bind (run row5188Orientation.signs 8 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365))).map Grid.toRows)
private def box5188_8_gram28_run32 : Option (Grid 12) := box5188_8_gram28_run32Rows.map Grid.ofRows
private theorem box5188_8_gram28_run32_eq : (box5188_8_gram28_run24.bind (run row5188Orientation.signs 8 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365)) = box5188_8_gram28_run32 := by decide +kernel

private def box5188_8_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram28_run32.bind (run row5188Orientation.signs 8 0x42514031652143214290213051203210b487b265b793519250626132903260324251))).map Grid.toRows)
private def box5188_8_gram28_run40 : Option (Grid 12) := box5188_8_gram28_run40Rows.map Grid.ofRows
private theorem box5188_8_gram28_run40_eq : (box5188_8_gram28_run32.bind (run row5188Orientation.signs 8 0x42514031652143214290213051203210b487b265b793519250626132903260324251)) = box5188_8_gram28_run40 := by decide +kernel

private def box5188_8_gram28_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram28_run40.bind (run row5188Orientation.signs 8 0x42514031652143214290213051203210b487))).map Grid.toRows)
private def box5188_8_gram28_run48 : Option (Grid 12) := box5188_8_gram28_run48Rows.map Grid.ofRows
private theorem box5188_8_gram28_run48_eq : (box5188_8_gram28_run40.bind (run row5188Orientation.signs 8 0x42514031652143214290213051203210b487)) = box5188_8_gram28_run48 := by decide +kernel

private def box5188_8_gram28_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram28_run48.bind (run row5188Orientation.signs 1 0x4251))).map Grid.toRows)
private def box5188_8_gram28_run56 : Option (Grid 12) := box5188_8_gram28_run56Rows.map Grid.ofRows
private theorem box5188_8_gram28_run56_eq : (box5188_8_gram28_run48.bind (run row5188Orientation.signs 1 0x4251)) = box5188_8_gram28_run56 := by decide +kernel

private theorem box5188_8_gram28_run : box5188_8_gram24_right.bind (run row5188Orientation.signs 57 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365b15290529132425165212130532051203210b26551925092506291326132903260326521213051203210b3969063539251925062963291326032213032102130) = box5188_8_gram28_run56 :=
  run_from_eq row5188Orientation.signs 8 49 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365b15290529132425165212130532051203210b26551925092506291326132903260326521213051203210b3969063539251925062963291326032213032102130 box5188_8_gram28_run0_eq (run_from_eq row5188Orientation.signs 8 41 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365b15290529132425165212130532051203210b26551925092506291326132903260326521213051203210b39690635392 box5188_8_gram28_run8_eq (run_from_eq row5188Orientation.signs 8 33 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365b15290529132425165212130532051203210b265519250925062913261329032 box5188_8_gram28_run16_eq (run_from_eq row5188Orientation.signs 8 25 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365b1529052913242516521213053205120 box5188_8_gram28_run24_eq (run_from_eq row5188Orientation.signs 8 17 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365 box5188_8_gram28_run32_eq (run_from_eq row5188Orientation.signs 8 9 0x42514031652143214290213051203210b487b265b793519250626132903260324251 box5188_8_gram28_run40_eq (run_from_eq row5188Orientation.signs 8 1 0x42514031652143214290213051203210b487 box5188_8_gram28_run48_eq (box5188_8_gram28_run56_eq)))))))

private def box5188_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram28_run56 0 0 2 9 (45341255885944) false).map Grid.toRows)
private def box5188_8_gram28_left : Option (Grid 12) := box5188_8_gram28_leftRows.map Grid.ofRows
private theorem box5188_8_gram28_left_eq : splitChild? row5188Orientation.signs box5188_8_gram28_run56 0 0 2 9 (45341255885944) false = box5188_8_gram28_left := by decide +kernel

private def box5188_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram28_run56 0 0 2 9 (45341255885944) true).map Grid.toRows)
private def box5188_8_gram28_right : Option (Grid 12) := box5188_8_gram28_rightRows.map Grid.ofRows
private theorem box5188_8_gram28_right_eq : splitChild? row5188Orientation.signs box5188_8_gram28_run56 0 0 2 9 (45341255885944) true = box5188_8_gram28_right := by decide +kernel

private def box5188_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram28_left.bind (run row5188Orientation.signs 8 0xb1545493b1626152b451b251432154904290b165b19451925092905291329032))).map Grid.toRows)
private def box5188_8_gram29_run0 : Option (Grid 12) := box5188_8_gram29_run0Rows.map Grid.ofRows
private theorem box5188_8_gram29_run0_eq : (box5188_8_gram28_left.bind (run row5188Orientation.signs 8 0xb1545493b1626152b451b251432154904290b165b19451925092905291329032)) = box5188_8_gram29_run0 := by decide +kernel

private def box5188_8_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram29_run0.bind (run row5188Orientation.signs 8 0xb1545493b1626152b451b25143215490))).map Grid.toRows)
private def box5188_8_gram29_run8 : Option (Grid 12) := box5188_8_gram29_run8Rows.map Grid.ofRows
private theorem box5188_8_gram29_run8_eq : (box5188_8_gram29_run0.bind (run row5188Orientation.signs 8 0xb1545493b1626152b451b25143215490)) = box5188_8_gram29_run8 := by decide +kernel

private theorem box5188_8_gram29_run : box5188_8_gram28_left.bind (run row5188Orientation.signs 16 0xb1545493b1626152b451b251432154904290b165b19451925092905291329032) = box5188_8_gram29_run8 :=
  run_from_eq row5188Orientation.signs 8 8 0xb1545493b1626152b451b251432154904290b165b19451925092905291329032 box5188_8_gram29_run0_eq (box5188_8_gram29_run8_eq)

def box5188_8_gram29 : Tree 12 := .close 16 0xb1545493b1626152b451b251432154904290b165b19451925092905291329032
private theorem box5188_8_gram29_checked : box5188_8_gram29.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box5188_8_gram29_run (by decide +kernel)

private def box5188_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram28_right.bind (run row5188Orientation.signs 8 0x645254b142b1b261b451b251652164b951b6b465b165b1945493429396526452b4324291b25196216521432154904230532064b94295b365b165b194539251925092963291329032403143214230))).map Grid.toRows)
private def box5188_8_gram30_run0 : Option (Grid 12) := box5188_8_gram30_run0Rows.map Grid.ofRows
private theorem box5188_8_gram30_run0_eq : (box5188_8_gram28_right.bind (run row5188Orientation.signs 8 0x645254b142b1b261b451b251652164b951b6b465b165b1945493429396526452b4324291b25196216521432154904230532064b94295b365b165b194539251925092963291329032403143214230)) = box5188_8_gram30_run0 := by decide +kernel

private def box5188_8_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram30_run0.bind (run row5188Orientation.signs 8 0x645254b142b1b261b451b251652164b951b6b465b165b1945493429396526452b4324291b25196216521432154904230532064b94295b365b165b1945392))).map Grid.toRows)
private def box5188_8_gram30_run8 : Option (Grid 12) := box5188_8_gram30_run8Rows.map Grid.ofRows
private theorem box5188_8_gram30_run8_eq : (box5188_8_gram30_run0.bind (run row5188Orientation.signs 8 0x645254b142b1b261b451b251652164b951b6b465b165b1945493429396526452b4324291b25196216521432154904230532064b94295b365b165b1945392)) = box5188_8_gram30_run8 := by decide +kernel

private def box5188_8_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram30_run8.bind (run row5188Orientation.signs 8 0x645254b142b1b261b451b251652164b951b6b465b165b1945493429396526452b4324291b2519621652143215490))).map Grid.toRows)
private def box5188_8_gram30_run16 : Option (Grid 12) := box5188_8_gram30_run16Rows.map Grid.ofRows
private theorem box5188_8_gram30_run16_eq : (box5188_8_gram30_run8.bind (run row5188Orientation.signs 8 0x645254b142b1b261b451b251652164b951b6b465b165b1945493429396526452b4324291b2519621652143215490)) = box5188_8_gram30_run16 := by decide +kernel

private def box5188_8_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram30_run16.bind (run row5188Orientation.signs 8 0x645254b142b1b261b451b251652164b951b6b465b165b194549342939652))).map Grid.toRows)
private def box5188_8_gram30_run24 : Option (Grid 12) := box5188_8_gram30_run24Rows.map Grid.ofRows
private theorem box5188_8_gram30_run24_eq : (box5188_8_gram30_run16.bind (run row5188Orientation.signs 8 0x645254b142b1b261b451b251652164b951b6b465b165b194549342939652)) = box5188_8_gram30_run24 := by decide +kernel

private def box5188_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram30_run24.bind (run row5188Orientation.signs 7 0x645254b142b1b261b451b2516521))).map Grid.toRows)
private def box5188_8_gram30_run32 : Option (Grid 12) := box5188_8_gram30_run32Rows.map Grid.ofRows
private theorem box5188_8_gram30_run32_eq : (box5188_8_gram30_run24.bind (run row5188Orientation.signs 7 0x645254b142b1b261b451b2516521)) = box5188_8_gram30_run32 := by decide +kernel

private theorem box5188_8_gram30_run : box5188_8_gram28_right.bind (run row5188Orientation.signs 39 0x645254b142b1b261b451b251652164b951b6b465b165b1945493429396526452b4324291b25196216521432154904230532064b94295b365b165b194539251925092963291329032403143214230) = box5188_8_gram30_run32 :=
  run_from_eq row5188Orientation.signs 8 31 0x645254b142b1b261b451b251652164b951b6b465b165b1945493429396526452b4324291b25196216521432154904230532064b94295b365b165b194539251925092963291329032403143214230 box5188_8_gram30_run0_eq (run_from_eq row5188Orientation.signs 8 23 0x645254b142b1b261b451b251652164b951b6b465b165b1945493429396526452b4324291b25196216521432154904230532064b94295b365b165b1945392 box5188_8_gram30_run8_eq (run_from_eq row5188Orientation.signs 8 15 0x645254b142b1b261b451b251652164b951b6b465b165b1945493429396526452b4324291b2519621652143215490 box5188_8_gram30_run16_eq (run_from_eq row5188Orientation.signs 8 7 0x645254b142b1b261b451b251652164b951b6b465b165b194549342939652 box5188_8_gram30_run24_eq (box5188_8_gram30_run32_eq))))

def box5188_8_gram30 : Tree 12 := .close 39 0x645254b142b1b261b451b251652164b951b6b465b165b1945493429396526452b4324291b25196216521432154904230532064b94295b365b165b194539251925092963291329032403143214230
private theorem box5188_8_gram30_checked : box5188_8_gram30.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box5188_8_gram30_run (by decide +kernel)

def box5188_8_gram28 : Tree 12 := .split 57 0x42514031652143214290213051203210b487b265b7935192506261329032603242514031652143214290213051203210b365b15290529132425165212130532051203210b26551925092506291326132903260326521213051203210b3969063539251925062963291326032213032102130 2 9 (45341255885944) box5188_8_gram29 box5188_8_gram30
private theorem box5188_8_gram28_checked : box5188_8_gram28.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box5188_8_gram28_run box5188_8_gram28_left_eq box5188_8_gram28_right_eq box5188_8_gram29_checked box5188_8_gram30_checked

def box5188_8_gram24 : Tree 12 := .split 1 0x5397 2 3 (82735117254352) box5188_8_gram25 box5188_8_gram28
private theorem box5188_8_gram24_checked : box5188_8_gram24.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box5188_8_gram24_run box5188_8_gram24_left_eq box5188_8_gram24_right_eq box5188_8_gram25_checked box5188_8_gram28_checked

def box5188_8_gram16 : Tree 12 := .split 0 0x0 3 9 (-66202668362982) box5188_8_gram17 box5188_8_gram24
private theorem box5188_8_gram16_checked : box5188_8_gram16.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box5188_8_gram16_run box5188_8_gram16_left_eq box5188_8_gram16_right_eq box5188_8_gram17_checked box5188_8_gram24_checked

private def box5188_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram15_right.bind (run row5188Orientation.signs 8 0x421040314321421040314321421040314321421040314321421040314321421072954295))).map Grid.toRows)
private def box5188_8_gram31_run0 : Option (Grid 12) := box5188_8_gram31_run0Rows.map Grid.ofRows
private theorem box5188_8_gram31_run0_eq : (box5188_8_gram15_right.bind (run row5188Orientation.signs 8 0x421040314321421040314321421040314321421040314321421040314321421072954295)) = box5188_8_gram31_run0 := by decide +kernel

private def box5188_8_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram31_run0.bind (run row5188Orientation.signs 8 0x4210403143214210403143214210403143214210))).map Grid.toRows)
private def box5188_8_gram31_run8 : Option (Grid 12) := box5188_8_gram31_run8Rows.map Grid.ofRows
private theorem box5188_8_gram31_run8_eq : (box5188_8_gram31_run0.bind (run row5188Orientation.signs 8 0x4210403143214210403143214210403143214210)) = box5188_8_gram31_run8 := by decide +kernel

private def box5188_8_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram31_run8.bind (run row5188Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box5188_8_gram31_run16 : Option (Grid 12) := box5188_8_gram31_run16Rows.map Grid.ofRows
private theorem box5188_8_gram31_run16_eq : (box5188_8_gram31_run8.bind (run row5188Orientation.signs 2 0x42104031)) = box5188_8_gram31_run16 := by decide +kernel

private theorem box5188_8_gram31_run : box5188_8_gram15_right.bind (run row5188Orientation.signs 18 0x421040314321421040314321421040314321421040314321421040314321421072954295) = box5188_8_gram31_run16 :=
  run_from_eq row5188Orientation.signs 8 10 0x421040314321421040314321421040314321421040314321421040314321421072954295 box5188_8_gram31_run0_eq (run_from_eq row5188Orientation.signs 8 2 0x4210403143214210403143214210403143214210 box5188_8_gram31_run8_eq (box5188_8_gram31_run16_eq))

private def box5188_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram31_run16 0 0 3 9 (-66202668362982) false).map Grid.toRows)
private def box5188_8_gram31_left : Option (Grid 12) := box5188_8_gram31_leftRows.map Grid.ofRows
private theorem box5188_8_gram31_left_eq : splitChild? row5188Orientation.signs box5188_8_gram31_run16 0 0 3 9 (-66202668362982) false = box5188_8_gram31_left := by decide +kernel

private def box5188_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram31_run16 0 0 3 9 (-66202668362982) true).map Grid.toRows)
private def box5188_8_gram31_right : Option (Grid 12) := box5188_8_gram31_rightRows.map Grid.ofRows
private theorem box5188_8_gram31_right_eq : splitChild? row5188Orientation.signs box5188_8_gram31_run16 0 0 3 9 (-66202668362982) true = box5188_8_gram31_right := by decide +kernel

private def box5188_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram31_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_8_gram32_run0 : Option (Grid 12) := box5188_8_gram32_run0Rows.map Grid.ofRows
private theorem box5188_8_gram32_run0_eq : (box5188_8_gram31_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_8_gram32_run0 := by decide +kernel

private theorem box5188_8_gram32_run : box5188_8_gram31_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_8_gram32_run0 :=
  box5188_8_gram32_run0_eq

private def box5188_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram32_run0 0 0 2 3 (82735117254352) false).map Grid.toRows)
private def box5188_8_gram32_left : Option (Grid 12) := box5188_8_gram32_leftRows.map Grid.ofRows
private theorem box5188_8_gram32_left_eq : splitChild? row5188Orientation.signs box5188_8_gram32_run0 0 0 2 3 (82735117254352) false = box5188_8_gram32_left := by decide +kernel

private def box5188_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram32_run0 0 0 2 3 (82735117254352) true).map Grid.toRows)
private def box5188_8_gram32_right : Option (Grid 12) := box5188_8_gram32_rightRows.map Grid.ofRows
private theorem box5188_8_gram32_right_eq : splitChild? row5188Orientation.signs box5188_8_gram32_run0 0 0 2 3 (82735117254352) true = box5188_8_gram32_right := by decide +kernel

private def box5188_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram32_left.bind (run row5188Orientation.signs 8 0x927332977295729375405492506260323261403143214270724340314321421021634031432172302130))).map Grid.toRows)
private def box5188_8_gram33_run0 : Option (Grid 12) := box5188_8_gram33_run0Rows.map Grid.ofRows
private theorem box5188_8_gram33_run0_eq : (box5188_8_gram32_left.bind (run row5188Orientation.signs 8 0x927332977295729375405492506260323261403143214270724340314321421021634031432172302130)) = box5188_8_gram33_run0 := by decide +kernel

private def box5188_8_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram33_run0.bind (run row5188Orientation.signs 8 0x9273329772957293754054925062603232614031432142707243))).map Grid.toRows)
private def box5188_8_gram33_run8 : Option (Grid 12) := box5188_8_gram33_run8Rows.map Grid.ofRows
private theorem box5188_8_gram33_run8_eq : (box5188_8_gram33_run0.bind (run row5188Orientation.signs 8 0x9273329772957293754054925062603232614031432142707243)) = box5188_8_gram33_run8 := by decide +kernel

private def box5188_8_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram33_run8.bind (run row5188Orientation.signs 5 0x92733297729572937540))).map Grid.toRows)
private def box5188_8_gram33_run16 : Option (Grid 12) := box5188_8_gram33_run16Rows.map Grid.ofRows
private theorem box5188_8_gram33_run16_eq : (box5188_8_gram33_run8.bind (run row5188Orientation.signs 5 0x92733297729572937540)) = box5188_8_gram33_run16 := by decide +kernel

private theorem box5188_8_gram33_run : box5188_8_gram32_left.bind (run row5188Orientation.signs 21 0x927332977295729375405492506260323261403143214270724340314321421021634031432172302130) = box5188_8_gram33_run16 :=
  run_from_eq row5188Orientation.signs 8 13 0x927332977295729375405492506260323261403143214270724340314321421021634031432172302130 box5188_8_gram33_run0_eq (run_from_eq row5188Orientation.signs 8 5 0x9273329772957293754054925062603232614031432142707243 box5188_8_gram33_run8_eq (box5188_8_gram33_run16_eq))

def box5188_8_gram33 : Tree 12 := .close 21 0x927332977295729375405492506260323261403143214270724340314321421021634031432172302130
private theorem box5188_8_gram33_checked : box5188_8_gram33.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box5188_8_gram33_run (by decide +kernel)

private def box5188_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram32_right.bind (run row5188Orientation.signs 8 0x9372935253205397329772957293754372435043549253624031652143214021423051203210519250626032403143212130421032102130))).map Grid.toRows)
private def box5188_8_gram34_run0 : Option (Grid 12) := box5188_8_gram34_run0Rows.map Grid.ofRows
private theorem box5188_8_gram34_run0_eq : (box5188_8_gram32_right.bind (run row5188Orientation.signs 8 0x9372935253205397329772957293754372435043549253624031652143214021423051203210519250626032403143212130421032102130)) = box5188_8_gram34_run0 := by decide +kernel

private def box5188_8_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram34_run0.bind (run row5188Orientation.signs 8 0x93729352532053973297729572937543724350435492536240316521432140214230512032105192))).map Grid.toRows)
private def box5188_8_gram34_run8 : Option (Grid 12) := box5188_8_gram34_run8Rows.map Grid.ofRows
private theorem box5188_8_gram34_run8_eq : (box5188_8_gram34_run0.bind (run row5188Orientation.signs 8 0x93729352532053973297729572937543724350435492536240316521432140214230512032105192)) = box5188_8_gram34_run8 := by decide +kernel

private def box5188_8_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram34_run8.bind (run row5188Orientation.signs 8 0x937293525320539732977295729375437243504354925362))).map Grid.toRows)
private def box5188_8_gram34_run16 : Option (Grid 12) := box5188_8_gram34_run16Rows.map Grid.ofRows
private theorem box5188_8_gram34_run16_eq : (box5188_8_gram34_run8.bind (run row5188Orientation.signs 8 0x937293525320539732977295729375437243504354925362)) = box5188_8_gram34_run16 := by decide +kernel

private def box5188_8_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram34_run16.bind (run row5188Orientation.signs 4 0x9372935253205397))).map Grid.toRows)
private def box5188_8_gram34_run24 : Option (Grid 12) := box5188_8_gram34_run24Rows.map Grid.ofRows
private theorem box5188_8_gram34_run24_eq : (box5188_8_gram34_run16.bind (run row5188Orientation.signs 4 0x9372935253205397)) = box5188_8_gram34_run24 := by decide +kernel

private theorem box5188_8_gram34_run : box5188_8_gram32_right.bind (run row5188Orientation.signs 28 0x9372935253205397329772957293754372435043549253624031652143214021423051203210519250626032403143212130421032102130) = box5188_8_gram34_run24 :=
  run_from_eq row5188Orientation.signs 8 20 0x9372935253205397329772957293754372435043549253624031652143214021423051203210519250626032403143212130421032102130 box5188_8_gram34_run0_eq (run_from_eq row5188Orientation.signs 8 12 0x93729352532053973297729572937543724350435492536240316521432140214230512032105192 box5188_8_gram34_run8_eq (run_from_eq row5188Orientation.signs 8 4 0x937293525320539732977295729375437243504354925362 box5188_8_gram34_run16_eq (box5188_8_gram34_run24_eq)))

def box5188_8_gram34 : Tree 12 := .close 28 0x9372935253205397329772957293754372435043549253624031652143214021423051203210519250626032403143212130421032102130
private theorem box5188_8_gram34_checked : box5188_8_gram34.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box5188_8_gram34_run (by decide +kernel)

def box5188_8_gram32 : Tree 12 := .split 1 0x5397 2 3 (82735117254352) box5188_8_gram33 box5188_8_gram34
private theorem box5188_8_gram32_checked : box5188_8_gram32.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box5188_8_gram32_run box5188_8_gram32_left_eq box5188_8_gram32_right_eq box5188_8_gram33_checked box5188_8_gram34_checked

private def box5188_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram31_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_8_gram35_run0 : Option (Grid 12) := box5188_8_gram35_run0Rows.map Grid.ofRows
private theorem box5188_8_gram35_run0_eq : (box5188_8_gram31_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_8_gram35_run0 := by decide +kernel

private theorem box5188_8_gram35_run : box5188_8_gram31_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_8_gram35_run0 :=
  box5188_8_gram35_run0_eq

private def box5188_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram35_run0 0 0 2 3 (82735117254352) false).map Grid.toRows)
private def box5188_8_gram35_left : Option (Grid 12) := box5188_8_gram35_leftRows.map Grid.ofRows
private theorem box5188_8_gram35_left_eq : splitChild? row5188Orientation.signs box5188_8_gram35_run0 0 0 2 3 (82735117254352) false = box5188_8_gram35_left := by decide +kernel

private def box5188_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram35_run0 0 0 2 3 (82735117254352) true).map Grid.toRows)
private def box5188_8_gram35_right : Option (Grid 12) := box5188_8_gram35_rightRows.map Grid.ofRows
private theorem box5188_8_gram35_right_eq : splitChild? row5188Orientation.signs box5188_8_gram35_run0 0 0 2 3 (82735117254352) true = box5188_8_gram35_right := by decide +kernel

private def box5188_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram35_left.bind (run row5188Orientation.signs 8 0x60323241213032955374549343727432432142707540213072957594549372435492539253625062326140316521432161305120519442932163506291326032326143212130))).map Grid.toRows)
private def box5188_8_gram36_run0 : Option (Grid 12) := box5188_8_gram36_run0Rows.map Grid.ofRows
private theorem box5188_8_gram36_run0_eq : (box5188_8_gram35_left.bind (run row5188Orientation.signs 8 0x60323241213032955374549343727432432142707540213072957594549372435492539253625062326140316521432161305120519442932163506291326032326143212130)) = box5188_8_gram36_run0 := by decide +kernel

private def box5188_8_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram36_run0.bind (run row5188Orientation.signs 8 0x603232412130329553745493437274324321427075402130729575945493724354925392536250623261403165214321613051205194))).map Grid.toRows)
private def box5188_8_gram36_run8 : Option (Grid 12) := box5188_8_gram36_run8Rows.map Grid.ofRows
private theorem box5188_8_gram36_run8_eq : (box5188_8_gram36_run0.bind (run row5188Orientation.signs 8 0x603232412130329553745493437274324321427075402130729575945493724354925392536250623261403165214321613051205194)) = box5188_8_gram36_run8 := by decide +kernel

private def box5188_8_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram36_run8.bind (run row5188Orientation.signs 8 0x6032324121303295537454934372743243214270754021307295759454937243549253925362))).map Grid.toRows)
private def box5188_8_gram36_run16 : Option (Grid 12) := box5188_8_gram36_run16Rows.map Grid.ofRows
private theorem box5188_8_gram36_run16_eq : (box5188_8_gram36_run8.bind (run row5188Orientation.signs 8 0x6032324121303295537454934372743243214270754021307295759454937243549253925362)) = box5188_8_gram36_run16 := by decide +kernel

private def box5188_8_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram36_run16.bind (run row5188Orientation.signs 8 0x60323241213032955374549343727432432142707540))).map Grid.toRows)
private def box5188_8_gram36_run24 : Option (Grid 12) := box5188_8_gram36_run24Rows.map Grid.ofRows
private theorem box5188_8_gram36_run24_eq : (box5188_8_gram36_run16.bind (run row5188Orientation.signs 8 0x60323241213032955374549343727432432142707540)) = box5188_8_gram36_run24 := by decide +kernel

private def box5188_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram36_run24.bind (run row5188Orientation.signs 3 0x603232412130))).map Grid.toRows)
private def box5188_8_gram36_run32 : Option (Grid 12) := box5188_8_gram36_run32Rows.map Grid.ofRows
private theorem box5188_8_gram36_run32_eq : (box5188_8_gram36_run24.bind (run row5188Orientation.signs 3 0x603232412130)) = box5188_8_gram36_run32 := by decide +kernel

private theorem box5188_8_gram36_run : box5188_8_gram35_left.bind (run row5188Orientation.signs 35 0x60323241213032955374549343727432432142707540213072957594549372435492539253625062326140316521432161305120519442932163506291326032326143212130) = box5188_8_gram36_run32 :=
  run_from_eq row5188Orientation.signs 8 27 0x60323241213032955374549343727432432142707540213072957594549372435492539253625062326140316521432161305120519442932163506291326032326143212130 box5188_8_gram36_run0_eq (run_from_eq row5188Orientation.signs 8 19 0x603232412130329553745493437274324321427075402130729575945493724354925392536250623261403165214321613051205194 box5188_8_gram36_run8_eq (run_from_eq row5188Orientation.signs 8 11 0x6032324121303295537454934372743243214270754021307295759454937243549253925362 box5188_8_gram36_run16_eq (run_from_eq row5188Orientation.signs 8 3 0x60323241213032955374549343727432432142707540 box5188_8_gram36_run24_eq (box5188_8_gram36_run32_eq))))

def box5188_8_gram36 : Tree 12 := .close 35 0x60323241213032955374549343727432432142707540213072957594549372435492539253625062326140316521432161305120519442932163506291326032326143212130
private theorem box5188_8_gram36_checked : box5188_8_gram36.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box5188_8_gram36_run (by decide +kernel)

private def box5188_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram35_right.bind (run row5188Orientation.signs 8 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b1945374507454937543724370435492539240324031752143214230213051203210b3965194724353625062913260324031962165214321213051204210321051925062913260322130))).map Grid.toRows)
private def box5188_8_gram37_run0 : Option (Grid 12) := box5188_8_gram37_run0Rows.map Grid.ofRows
private theorem box5188_8_gram37_run0_eq : (box5188_8_gram35_right.bind (run row5188Orientation.signs 8 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b1945374507454937543724370435492539240324031752143214230213051203210b3965194724353625062913260324031962165214321213051204210321051925062913260322130)) = box5188_8_gram37_run0 := by decide +kernel

private def box5188_8_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram37_run0.bind (run row5188Orientation.signs 8 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b1945374507454937543724370435492539240324031752143214230213051203210b39651947243536250629132603240319621652143212130))).map Grid.toRows)
private def box5188_8_gram37_run8 : Option (Grid 12) := box5188_8_gram37_run8Rows.map Grid.ofRows
private theorem box5188_8_gram37_run8_eq : (box5188_8_gram37_run0.bind (run row5188Orientation.signs 8 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b1945374507454937543724370435492539240324031752143214230213051203210b39651947243536250629132603240319621652143212130)) = box5188_8_gram37_run8 := by decide +kernel

private def box5188_8_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram37_run8.bind (run row5188Orientation.signs 8 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b1945374507454937543724370435492539240324031752143214230213051203210b396519472435362))).map Grid.toRows)
private def box5188_8_gram37_run16 : Option (Grid 12) := box5188_8_gram37_run16Rows.map Grid.ofRows
private theorem box5188_8_gram37_run16_eq : (box5188_8_gram37_run8.bind (run row5188Orientation.signs 8 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b1945374507454937543724370435492539240324031752143214230213051203210b396519472435362)) = box5188_8_gram37_run16 := by decide +kernel

private def box5188_8_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram37_run16.bind (run row5188Orientation.signs 8 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b194537450745493754372437043549253924032403175214321))).map Grid.toRows)
private def box5188_8_gram37_run24 : Option (Grid 12) := box5188_8_gram37_run24Rows.map Grid.ofRows
private theorem box5188_8_gram37_run24_eq : (box5188_8_gram37_run16.bind (run row5188Orientation.signs 8 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b194537450745493754372437043549253924032403175214321)) = box5188_8_gram37_run24 := by decide +kernel

private def box5188_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram37_run24.bind (run row5188Orientation.signs 8 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b1945374507454937543))).map Grid.toRows)
private def box5188_8_gram37_run32 : Option (Grid 12) := box5188_8_gram37_run32Rows.map Grid.ofRows
private theorem box5188_8_gram37_run32_eq : (box5188_8_gram37_run24.bind (run row5188Orientation.signs 8 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b1945374507454937543)) = box5188_8_gram37_run32 := by decide +kernel

private def box5188_8_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram37_run32.bind (run row5188Orientation.signs 8 0xb1655174b1545493b453519291727142653274327132613251326521432142305320))).map Grid.toRows)
private def box5188_8_gram37_run40 : Option (Grid 12) := box5188_8_gram37_run40Rows.map Grid.ofRows
private theorem box5188_8_gram37_run40_eq : (box5188_8_gram37_run32.bind (run row5188Orientation.signs 8 0xb1655174b1545493b453519291727142653274327132613251326521432142305320)) = box5188_8_gram37_run40 := by decide +kernel

private def box5188_8_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram37_run40.bind (run row5188Orientation.signs 8 0xb1655174b1545493b4535192917271426532))).map Grid.toRows)
private def box5188_8_gram37_run48 : Option (Grid 12) := box5188_8_gram37_run48Rows.map Grid.ofRows
private theorem box5188_8_gram37_run48_eq : (box5188_8_gram37_run40.bind (run row5188Orientation.signs 8 0xb1655174b1545493b4535192917271426532)) = box5188_8_gram37_run48 := by decide +kernel

private def box5188_8_gram37_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram37_run48.bind (run row5188Orientation.signs 1 0xb165))).map Grid.toRows)
private def box5188_8_gram37_run56 : Option (Grid 12) := box5188_8_gram37_run56Rows.map Grid.ofRows
private theorem box5188_8_gram37_run56_eq : (box5188_8_gram37_run48.bind (run row5188Orientation.signs 1 0xb165)) = box5188_8_gram37_run56 := by decide +kernel

private theorem box5188_8_gram37_run : box5188_8_gram35_right.bind (run row5188Orientation.signs 57 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b1945374507454937543724370435492539240324031752143214230213051203210b3965194724353625062913260324031962165214321213051204210321051925062913260322130) = box5188_8_gram37_run56 :=
  run_from_eq row5188Orientation.signs 8 49 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b1945374507454937543724370435492539240324031752143214230213051203210b3965194724353625062913260324031962165214321213051204210321051925062913260322130 box5188_8_gram37_run0_eq (run_from_eq row5188Orientation.signs 8 41 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b1945374507454937543724370435492539240324031752143214230213051203210b39651947243536250629132603240319621652143212130 box5188_8_gram37_run8_eq (run_from_eq row5188Orientation.signs 8 33 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b1945374507454937543724370435492539240324031752143214230213051203210b396519472435362 box5188_8_gram37_run16_eq (run_from_eq row5188Orientation.signs 8 25 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b194537450745493754372437043549253924032403175214321 box5188_8_gram37_run24_eq (run_from_eq row5188Orientation.signs 8 17 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b1945374507454937543 box5188_8_gram37_run32_eq (run_from_eq row5188Orientation.signs 8 9 0xb1655174b1545493b453519291727142653274327132613251326521432142305320 box5188_8_gram37_run40_eq (run_from_eq row5188Orientation.signs 8 1 0xb1655174b1545493b4535192917271426532 box5188_8_gram37_run48_eq (box5188_8_gram37_run56_eq)))))))

def box5188_8_gram37 : Tree 12 := .close 57 0xb1655174b1545493b453519291727142653274327132613251326521432142305320512032107295b1945374507454937543724370435492539240324031752143214230213051203210b3965194724353625062913260324031962165214321213051204210321051925062913260322130
private theorem box5188_8_gram37_checked : box5188_8_gram37.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box5188_8_gram37_run (by decide +kernel)

def box5188_8_gram35 : Tree 12 := .split 1 0x5397 2 3 (82735117254352) box5188_8_gram36 box5188_8_gram37
private theorem box5188_8_gram35_checked : box5188_8_gram35.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box5188_8_gram35_run box5188_8_gram35_left_eq box5188_8_gram35_right_eq box5188_8_gram36_checked box5188_8_gram37_checked

def box5188_8_gram31 : Tree 12 := .split 18 0x421040314321421040314321421040314321421040314321421040314321421072954295 3 9 (-66202668362982) box5188_8_gram32 box5188_8_gram35
private theorem box5188_8_gram31_checked : box5188_8_gram31.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box5188_8_gram31_run box5188_8_gram31_left_eq box5188_8_gram31_right_eq box5188_8_gram32_checked box5188_8_gram35_checked

def box5188_8_gram15 : Tree 12 := .split 0 0x0 2 9 (68451477373796) box5188_8_gram16 box5188_8_gram31
theorem box5188_8_gram15_checked : box5188_8_gram15.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box5188_8_gram15_run box5188_8_gram15_left_eq box5188_8_gram15_right_eq box5188_8_gram16_checked box5188_8_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
