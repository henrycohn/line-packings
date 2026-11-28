module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_22_gram363_run : box19941_22_gram362_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram362_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram362_left

private def box19941_22_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram362_left 0 0 3 11 (-80329771010591) false).map Grid.toRows)
private def box19941_22_gram363_left : Option (Grid 12) := box19941_22_gram363_leftRows.map Grid.ofRows
private theorem box19941_22_gram363_left_eq : splitChild? row19941Orientation.signs box19941_22_gram362_left 0 0 3 11 (-80329771010591) false = box19941_22_gram363_left := by decide +kernel

private def box19941_22_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram362_left 0 0 3 11 (-80329771010591) true).map Grid.toRows)
private def box19941_22_gram363_right : Option (Grid 12) := box19941_22_gram363_rightRows.map Grid.ofRows
private theorem box19941_22_gram363_right_eq : splitChild? row19941Orientation.signs box19941_22_gram362_left 0 0 3 11 (-80329771010591) true = box19941_22_gram363_right := by decide +kernel

private theorem box19941_22_gram364_run : box19941_22_gram363_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram363_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram363_left

private def box19941_22_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram363_left 0 0 4 11 (71131076820883) false).map Grid.toRows)
private def box19941_22_gram364_left : Option (Grid 12) := box19941_22_gram364_leftRows.map Grid.ofRows
private theorem box19941_22_gram364_left_eq : splitChild? row19941Orientation.signs box19941_22_gram363_left 0 0 4 11 (71131076820883) false = box19941_22_gram364_left := by decide +kernel

private def box19941_22_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram363_left 0 0 4 11 (71131076820883) true).map Grid.toRows)
private def box19941_22_gram364_right : Option (Grid 12) := box19941_22_gram364_rightRows.map Grid.ofRows
private theorem box19941_22_gram364_right_eq : splitChild? row19941Orientation.signs box19941_22_gram363_left 0 0 4 11 (71131076820883) true = box19941_22_gram364_right := by decide +kernel

private def box19941_22_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram364_left.bind (run row19941Orientation.signs 3 0xb041403143b1))).map Grid.toRows)
private def box19941_22_gram365_run0 : Option (Grid 12) := box19941_22_gram365_run0Rows.map Grid.ofRows
private theorem box19941_22_gram365_run0_eq : (box19941_22_gram364_left.bind (run row19941Orientation.signs 3 0xb041403143b1)) = box19941_22_gram365_run0 := by decide +kernel

private theorem box19941_22_gram365_run : box19941_22_gram364_left.bind (run row19941Orientation.signs 3 0xb041403143b1) = box19941_22_gram365_run0 :=
  box19941_22_gram365_run0_eq

private def box19941_22_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram365_run0 0 0 1 11 (148767297845997) false).map Grid.toRows)
private def box19941_22_gram365_left : Option (Grid 12) := box19941_22_gram365_leftRows.map Grid.ofRows
private theorem box19941_22_gram365_left_eq : splitChild? row19941Orientation.signs box19941_22_gram365_run0 0 0 1 11 (148767297845997) false = box19941_22_gram365_left := by decide +kernel

private def box19941_22_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram365_run0 0 0 1 11 (148767297845997) true).map Grid.toRows)
private def box19941_22_gram365_right : Option (Grid 12) := box19941_22_gram365_rightRows.map Grid.ofRows
private theorem box19941_22_gram365_right_eq : splitChild? row19941Orientation.signs box19941_22_gram365_run0 0 0 1 11 (148767297845997) true = box19941_22_gram365_right := by decide +kernel

private def box19941_22_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram365_left.bind (run row19941Orientation.signs 6 0xa243423143b1b251b051b731))).map Grid.toRows)
private def box19941_22_gram366_run0 : Option (Grid 12) := box19941_22_gram366_run0Rows.map Grid.ofRows
private theorem box19941_22_gram366_run0_eq : (box19941_22_gram365_left.bind (run row19941Orientation.signs 6 0xa243423143b1b251b051b731)) = box19941_22_gram366_run0 := by decide +kernel

private theorem box19941_22_gram366_run : box19941_22_gram365_left.bind (run row19941Orientation.signs 6 0xa243423143b1b251b051b731) = box19941_22_gram366_run0 :=
  box19941_22_gram366_run0_eq

private def box19941_22_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram366_run0 0 0 4 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram366_left : Option (Grid 12) := box19941_22_gram366_leftRows.map Grid.ofRows
private theorem box19941_22_gram366_left_eq : splitChild? row19941Orientation.signs box19941_22_gram366_run0 0 0 4 11 (48313523612990) false = box19941_22_gram366_left := by decide +kernel

private def box19941_22_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram366_run0 0 0 4 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram366_right : Option (Grid 12) := box19941_22_gram366_rightRows.map Grid.ofRows
private theorem box19941_22_gram366_right_eq : splitChild? row19941Orientation.signs box19941_22_gram366_run0 0 0 4 11 (48313523612990) true = box19941_22_gram366_right := by decide +kernel

private def box19941_22_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram366_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1))).map Grid.toRows)
private def box19941_22_gram367_run0 : Option (Grid 12) := box19941_22_gram367_run0Rows.map Grid.ofRows
private theorem box19941_22_gram367_run0_eq : (box19941_22_gram366_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1)) = box19941_22_gram367_run0 := by decide +kernel

private theorem box19941_22_gram367_run : box19941_22_gram366_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1) = box19941_22_gram367_run0 :=
  box19941_22_gram367_run0_eq

def box19941_22_gram367 : Tree 12 := .close 3 0xb031b3a443b1
private theorem box19941_22_gram367_checked : box19941_22_gram367.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram366_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram367_run (by decide +kernel)

private def box19941_22_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram366_right.bind (run row19941Orientation.signs 32 0x43ba60b46052b671b341b0414031612043bab6a760b450b4a632b671b341b041403164b06320612043bab6a7605250b4a653a2536532b341b04140316520632043ba50b4a5b36052b341a341b041a531403143baa5b4a1b450b454b1b341))).map Grid.toRows)
private def box19941_22_gram368_run0 : Option (Grid 12) := box19941_22_gram368_run0Rows.map Grid.ofRows
private theorem box19941_22_gram368_run0_eq : (box19941_22_gram366_right.bind (run row19941Orientation.signs 32 0x43ba60b46052b671b341b0414031612043bab6a760b450b4a632b671b341b041403164b06320612043bab6a7605250b4a653a2536532b341b04140316520632043ba50b4a5b36052b341a341b041a531403143baa5b4a1b450b454b1b341)) = box19941_22_gram368_run0 := by decide +kernel

private def box19941_22_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram368_run0.bind (run row19941Orientation.signs 15 0x43ba60b46052b671b341b0414031612043bab6a760b450b4a632b671b341))).map Grid.toRows)
private def box19941_22_gram368_run32 : Option (Grid 12) := box19941_22_gram368_run32Rows.map Grid.ofRows
private theorem box19941_22_gram368_run32_eq : (box19941_22_gram368_run0.bind (run row19941Orientation.signs 15 0x43ba60b46052b671b341b0414031612043bab6a760b450b4a632b671b341)) = box19941_22_gram368_run32 := by decide +kernel

private theorem box19941_22_gram368_run : box19941_22_gram366_right.bind (run row19941Orientation.signs 47 0x43ba60b46052b671b341b0414031612043bab6a760b450b4a632b671b341b041403164b06320612043bab6a7605250b4a653a2536532b341b04140316520632043ba50b4a5b36052b341a341b041a531403143baa5b4a1b450b454b1b341) = box19941_22_gram368_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x43ba60b46052b671b341b0414031612043bab6a760b450b4a632b671b341b041403164b06320612043bab6a7605250b4a653a2536532b341b04140316520632043ba50b4a5b36052b341a341b041a531403143baa5b4a1b450b454b1b341 box19941_22_gram368_run0_eq (box19941_22_gram368_run32_eq)

private def box19941_22_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram368_run32 0 0 1 11 (132766740541333) false).map Grid.toRows)
private def box19941_22_gram368_left : Option (Grid 12) := box19941_22_gram368_leftRows.map Grid.ofRows
private theorem box19941_22_gram368_left_eq : splitChild? row19941Orientation.signs box19941_22_gram368_run32 0 0 1 11 (132766740541333) false = box19941_22_gram368_left := by decide +kernel

private def box19941_22_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram368_run32 0 0 1 11 (132766740541333) true).map Grid.toRows)
private def box19941_22_gram368_right : Option (Grid 12) := box19941_22_gram368_rightRows.map Grid.ofRows
private theorem box19941_22_gram368_right_eq : splitChild? row19941Orientation.signs box19941_22_gram368_run32 0 0 1 11 (132766740541333) true = box19941_22_gram368_right := by decide +kernel

private def box19941_22_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram368_left.bind (run row19941Orientation.signs 32 0xa362a34163b0b630b620632060b4b253a25360524351b341a341b04150414031b62043ba60b4a5b3b253605254b143b150b1b671b051b341b041b73140316120))).map Grid.toRows)
private def box19941_22_gram369_run0 : Option (Grid 12) := box19941_22_gram369_run0Rows.map Grid.ofRows
private theorem box19941_22_gram369_run0_eq : (box19941_22_gram368_left.bind (run row19941Orientation.signs 32 0xa362a34163b0b630b620632060b4b253a25360524351b341a341b04150414031b62043ba60b4a5b3b253605254b143b150b1b671b051b341b041b73140316120)) = box19941_22_gram369_run0 := by decide +kernel

private theorem box19941_22_gram369_run : box19941_22_gram368_left.bind (run row19941Orientation.signs 32 0xa362a34163b0b630b620632060b4b253a25360524351b341a341b04150414031b62043ba60b4a5b3b253605254b143b150b1b671b051b341b041b73140316120) = box19941_22_gram369_run0 :=
  box19941_22_gram369_run0_eq

def box19941_22_gram369 : Tree 12 := .close 32 0xa362a34163b0b630b620632060b4b253a25360524351b341a341b04150414031b62043ba60b4a5b3b253605254b143b150b1b671b051b341b041b73140316120
private theorem box19941_22_gram369_checked : box19941_22_gram369.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram368_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram369_run (by decide +kernel)

private def box19941_22_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram368_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_22_gram370_run0 : Option (Grid 12) := box19941_22_gram370_run0Rows.map Grid.ofRows
private theorem box19941_22_gram370_run0_eq : (box19941_22_gram368_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_22_gram370_run0 := by decide +kernel

private theorem box19941_22_gram370_run : box19941_22_gram368_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_22_gram370_run0 :=
  box19941_22_gram370_run0_eq

def box19941_22_gram370 : Tree 12 := .close 1 0xb031
private theorem box19941_22_gram370_checked : box19941_22_gram370.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram368_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram370_run (by decide +kernel)

def box19941_22_gram368 : Tree 12 := .split 47 0x43ba60b46052b671b341b0414031612043bab6a760b450b4a632b671b341b041403164b06320612043bab6a7605250b4a653a2536532b341b04140316520632043ba50b4a5b36052b341a341b041a531403143baa5b4a1b450b454b1b341 1 11 (132766740541333) box19941_22_gram369 box19941_22_gram370
private theorem box19941_22_gram368_checked : box19941_22_gram368.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram366_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram368_run box19941_22_gram368_left_eq box19941_22_gram368_right_eq box19941_22_gram369_checked box19941_22_gram370_checked

def box19941_22_gram366 : Tree 12 := .split 6 0xa243423143b1b251b051b731 4 11 (48313523612990) box19941_22_gram367 box19941_22_gram368
private theorem box19941_22_gram366_checked : box19941_22_gram366.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram365_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram366_run box19941_22_gram366_left_eq box19941_22_gram366_right_eq box19941_22_gram367_checked box19941_22_gram368_checked

private def box19941_22_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram365_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_22_gram371_run0 : Option (Grid 12) := box19941_22_gram371_run0Rows.map Grid.ofRows
private theorem box19941_22_gram371_run0_eq : (box19941_22_gram365_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_22_gram371_run0 := by decide +kernel

private theorem box19941_22_gram371_run : box19941_22_gram365_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_22_gram371_run0 :=
  box19941_22_gram371_run0_eq

def box19941_22_gram371 : Tree 12 := .close 1 0xb031
private theorem box19941_22_gram371_checked : box19941_22_gram371.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram365_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram371_run (by decide +kernel)

def box19941_22_gram365 : Tree 12 := .split 3 0xb041403143b1 1 11 (148767297845997) box19941_22_gram366 box19941_22_gram371
private theorem box19941_22_gram365_checked : box19941_22_gram365.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram364_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram365_run box19941_22_gram365_left_eq box19941_22_gram365_right_eq box19941_22_gram366_checked box19941_22_gram371_checked

private theorem box19941_22_gram372_run : box19941_22_gram364_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram364_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram364_right

private def box19941_22_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram364_right 0 0 1 11 (147078872580742) false).map Grid.toRows)
private def box19941_22_gram372_left : Option (Grid 12) := box19941_22_gram372_leftRows.map Grid.ofRows
private theorem box19941_22_gram372_left_eq : splitChild? row19941Orientation.signs box19941_22_gram364_right 0 0 1 11 (147078872580742) false = box19941_22_gram372_left := by decide +kernel

private def box19941_22_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram364_right 0 0 1 11 (147078872580742) true).map Grid.toRows)
private def box19941_22_gram372_right : Option (Grid 12) := box19941_22_gram372_rightRows.map Grid.ofRows
private theorem box19941_22_gram372_right_eq : splitChild? row19941Orientation.signs box19941_22_gram364_right 0 0 1 11 (147078872580742) true = box19941_22_gram372_right := by decide +kernel

private def box19941_22_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram372_left.bind (run row19941Orientation.signs 6 0xa97474baa2b5a5b454b1b731))).map Grid.toRows)
private def box19941_22_gram373_run0 : Option (Grid 12) := box19941_22_gram373_run0Rows.map Grid.ofRows
private theorem box19941_22_gram373_run0_eq : (box19941_22_gram372_left.bind (run row19941Orientation.signs 6 0xa97474baa2b5a5b454b1b731)) = box19941_22_gram373_run0 := by decide +kernel

private theorem box19941_22_gram373_run : box19941_22_gram372_left.bind (run row19941Orientation.signs 6 0xa97474baa2b5a5b454b1b731) = box19941_22_gram373_run0 :=
  box19941_22_gram373_run0_eq

private def box19941_22_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram373_run0 0 0 4 11 (93948630028776) false).map Grid.toRows)
private def box19941_22_gram373_left : Option (Grid 12) := box19941_22_gram373_leftRows.map Grid.ofRows
private theorem box19941_22_gram373_left_eq : splitChild? row19941Orientation.signs box19941_22_gram373_run0 0 0 4 11 (93948630028776) false = box19941_22_gram373_left := by decide +kernel

private def box19941_22_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram373_run0 0 0 4 11 (93948630028776) true).map Grid.toRows)
private def box19941_22_gram373_right : Option (Grid 12) := box19941_22_gram373_rightRows.map Grid.ofRows
private theorem box19941_22_gram373_right_eq : splitChild? row19941Orientation.signs box19941_22_gram373_run0 0 0 4 11 (93948630028776) true = box19941_22_gram373_right := by decide +kernel

private def box19941_22_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram373_left.bind (run row19941Orientation.signs 3 0xb34191a4a1b4))).map Grid.toRows)
private def box19941_22_gram374_run0 : Option (Grid 12) := box19941_22_gram374_run0Rows.map Grid.ofRows
private theorem box19941_22_gram374_run0_eq : (box19941_22_gram373_left.bind (run row19941Orientation.signs 3 0xb34191a4a1b4)) = box19941_22_gram374_run0 := by decide +kernel

private theorem box19941_22_gram374_run : box19941_22_gram373_left.bind (run row19941Orientation.signs 3 0xb34191a4a1b4) = box19941_22_gram374_run0 :=
  box19941_22_gram374_run0_eq

private def box19941_22_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram374_run0 0 0 1 11 (131922527908705) false).map Grid.toRows)
private def box19941_22_gram374_left : Option (Grid 12) := box19941_22_gram374_leftRows.map Grid.ofRows
private theorem box19941_22_gram374_left_eq : splitChild? row19941Orientation.signs box19941_22_gram374_run0 0 0 1 11 (131922527908705) false = box19941_22_gram374_left := by decide +kernel

private def box19941_22_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram374_run0 0 0 1 11 (131922527908705) true).map Grid.toRows)
private def box19941_22_gram374_right : Option (Grid 12) := box19941_22_gram374_rightRows.map Grid.ofRows
private theorem box19941_22_gram374_right_eq : splitChild? row19941Orientation.signs box19941_22_gram374_run0 0 0 1 11 (131922527908705) true = box19941_22_gram374_right := by decide +kernel

private def box19941_22_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram374_left.bind (run row19941Orientation.signs 32 0x64b0b6a792b3a65365326320a5b3b253605265329371b3415041b0314031632043ba93b860526571b341a341904150414031612043bab974917460529781435174ba87b381b354b150b1b671b051b341b731b031))).map Grid.toRows)
private def box19941_22_gram375_run0 : Option (Grid 12) := box19941_22_gram375_run0Rows.map Grid.ofRows
private theorem box19941_22_gram375_run0_eq : (box19941_22_gram374_left.bind (run row19941Orientation.signs 32 0x64b0b6a792b3a65365326320a5b3b253605265329371b3415041b0314031632043ba93b860526571b341a341904150414031612043bab974917460529781435174ba87b381b354b150b1b671b051b341b731b031)) = box19941_22_gram375_run0 := by decide +kernel

private def box19941_22_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram375_run0.bind (run row19941Orientation.signs 10 0x64b0b6a792b3a65365326320a5b3b25360526532))).map Grid.toRows)
private def box19941_22_gram375_run32 : Option (Grid 12) := box19941_22_gram375_run32Rows.map Grid.ofRows
private theorem box19941_22_gram375_run32_eq : (box19941_22_gram375_run0.bind (run row19941Orientation.signs 10 0x64b0b6a792b3a65365326320a5b3b25360526532)) = box19941_22_gram375_run32 := by decide +kernel

private theorem box19941_22_gram375_run : box19941_22_gram374_left.bind (run row19941Orientation.signs 42 0x64b0b6a792b3a65365326320a5b3b253605265329371b3415041b0314031632043ba93b860526571b341a341904150414031612043bab974917460529781435174ba87b381b354b150b1b671b051b341b731b031) = box19941_22_gram375_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x64b0b6a792b3a65365326320a5b3b253605265329371b3415041b0314031632043ba93b860526571b341a341904150414031612043bab974917460529781435174ba87b381b354b150b1b671b051b341b731b031 box19941_22_gram375_run0_eq (box19941_22_gram375_run32_eq)

private def box19941_22_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram375_run32 0 0 4 11 (82539853424829) false).map Grid.toRows)
private def box19941_22_gram375_left : Option (Grid 12) := box19941_22_gram375_leftRows.map Grid.ofRows
private theorem box19941_22_gram375_left_eq : splitChild? row19941Orientation.signs box19941_22_gram375_run32 0 0 4 11 (82539853424829) false = box19941_22_gram375_left := by decide +kernel

private def box19941_22_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram375_run32 0 0 4 11 (82539853424829) true).map Grid.toRows)
private def box19941_22_gram375_right : Option (Grid 12) := box19941_22_gram375_rightRows.map Grid.ofRows
private theorem box19941_22_gram375_right_eq : splitChild? row19941Orientation.signs box19941_22_gram375_run32 0 0 4 11 (82539853424829) true = box19941_22_gram375_right := by decide +kernel

private def box19941_22_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram375_left.bind (run row19941Orientation.signs 23 0xa362a63263b0b630b62063206094b253a253906260529081b341a3415341b0415041403164b043baa5b4a1b454b1))).map Grid.toRows)
private def box19941_22_gram376_run0 : Option (Grid 12) := box19941_22_gram376_run0Rows.map Grid.ofRows
private theorem box19941_22_gram376_run0_eq : (box19941_22_gram375_left.bind (run row19941Orientation.signs 23 0xa362a63263b0b630b62063206094b253a253906260529081b341a3415341b0415041403164b043baa5b4a1b454b1)) = box19941_22_gram376_run0 := by decide +kernel

private theorem box19941_22_gram376_run : box19941_22_gram375_left.bind (run row19941Orientation.signs 23 0xa362a63263b0b630b62063206094b253a253906260529081b341a3415341b0415041403164b043baa5b4a1b454b1) = box19941_22_gram376_run0 :=
  box19941_22_gram376_run0_eq

def box19941_22_gram376 : Tree 12 := .close 23 0xa362a63263b0b630b62063206094b253a253906260529081b341a3415341b0415041403164b043baa5b4a1b454b1
private theorem box19941_22_gram376_checked : box19941_22_gram376.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram375_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram376_run (by decide +kernel)

private def box19941_22_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram375_right.bind (run row19941Orientation.signs 29 0xa276a67575b47294a5b3a2b372b3a653b25372535362653242b197816381b341612074ba43ba65a74296a5b475b487b381b361b3b25354b1b341))).map Grid.toRows)
private def box19941_22_gram377_run0 : Option (Grid 12) := box19941_22_gram377_run0Rows.map Grid.ofRows
private theorem box19941_22_gram377_run0_eq : (box19941_22_gram375_right.bind (run row19941Orientation.signs 29 0xa276a67575b47294a5b3a2b372b3a653b25372535362653242b197816381b341612074ba43ba65a74296a5b475b487b381b361b3b25354b1b341)) = box19941_22_gram377_run0 := by decide +kernel

private theorem box19941_22_gram377_run : box19941_22_gram375_right.bind (run row19941Orientation.signs 29 0xa276a67575b47294a5b3a2b372b3a653b25372535362653242b197816381b341612074ba43ba65a74296a5b475b487b381b361b3b25354b1b341) = box19941_22_gram377_run0 :=
  box19941_22_gram377_run0_eq

def box19941_22_gram377 : Tree 12 := .close 29 0xa276a67575b47294a5b3a2b372b3a653b25372535362653242b197816381b341612074ba43ba65a74296a5b475b487b381b361b3b25354b1b341
private theorem box19941_22_gram377_checked : box19941_22_gram377.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram375_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram377_run (by decide +kernel)

def box19941_22_gram375 : Tree 12 := .split 42 0x64b0b6a792b3a65365326320a5b3b253605265329371b3415041b0314031632043ba93b860526571b341a341904150414031612043bab974917460529781435174ba87b381b354b150b1b671b051b341b731b031 4 11 (82539853424829) box19941_22_gram376 box19941_22_gram377
private theorem box19941_22_gram375_checked : box19941_22_gram375.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram374_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram375_run box19941_22_gram375_left_eq box19941_22_gram375_right_eq box19941_22_gram376_checked box19941_22_gram377_checked

private def box19941_22_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram374_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_22_gram378_run0 : Option (Grid 12) := box19941_22_gram378_run0Rows.map Grid.ofRows
private theorem box19941_22_gram378_run0_eq : (box19941_22_gram374_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_22_gram378_run0 := by decide +kernel

private theorem box19941_22_gram378_run : box19941_22_gram374_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_22_gram378_run0 :=
  box19941_22_gram378_run0_eq

def box19941_22_gram378 : Tree 12 := .close 1 0xb031
private theorem box19941_22_gram378_checked : box19941_22_gram378.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram374_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram378_run (by decide +kernel)

def box19941_22_gram374 : Tree 12 := .split 3 0xb34191a4a1b4 1 11 (131922527908705) box19941_22_gram375 box19941_22_gram378
private theorem box19941_22_gram374_checked : box19941_22_gram374.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram373_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram374_run box19941_22_gram374_left_eq box19941_22_gram374_right_eq box19941_22_gram375_checked box19941_22_gram378_checked

private def box19941_22_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram373_right.bind (run row19941Orientation.signs 16 0x908190414031917481b39781b34191a4a974435174ba43baa1b487b381b3b341))).map Grid.toRows)
private def box19941_22_gram379_run0 : Option (Grid 12) := box19941_22_gram379_run0Rows.map Grid.ofRows
private theorem box19941_22_gram379_run0_eq : (box19941_22_gram373_right.bind (run row19941Orientation.signs 16 0x908190414031917481b39781b34191a4a974435174ba43baa1b487b381b3b341)) = box19941_22_gram379_run0 := by decide +kernel

private theorem box19941_22_gram379_run : box19941_22_gram373_right.bind (run row19941Orientation.signs 16 0x908190414031917481b39781b34191a4a974435174ba43baa1b487b381b3b341) = box19941_22_gram379_run0 :=
  box19941_22_gram379_run0_eq

private def box19941_22_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram379_run0 0 0 1 11 (131922527908705) false).map Grid.toRows)
private def box19941_22_gram379_left : Option (Grid 12) := box19941_22_gram379_leftRows.map Grid.ofRows
private theorem box19941_22_gram379_left_eq : splitChild? row19941Orientation.signs box19941_22_gram379_run0 0 0 1 11 (131922527908705) false = box19941_22_gram379_left := by decide +kernel

private def box19941_22_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram379_run0 0 0 1 11 (131922527908705) true).map Grid.toRows)
private def box19941_22_gram379_right : Option (Grid 12) := box19941_22_gram379_rightRows.map Grid.ofRows
private theorem box19941_22_gram379_right_eq : splitChild? row19941Orientation.signs box19941_22_gram379_run0 0 0 1 11 (131922527908705) true = box19941_22_gram379_right := by decide +kernel

private def box19941_22_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram379_left.bind (run row19941Orientation.signs 32 0xa372a362a2b1b291729163b097407240723021303210a29642962196a9b461b470946094b974a674917490626152b632653264b19761b74192b0612063b8b6a764a761b4a674917460b39062b63264b142b1b6916391978174ba93b8b6a764a7b974a6749174907487b3b2536152653292b19781b741b341403164b074ba63b8b6a7b974a674917487b39781b6714351b741612074baa1b4605254b143b150b1b051b741b031))).map Grid.toRows)
private def box19941_22_gram380_run0 : Option (Grid 12) := box19941_22_gram380_run0Rows.map Grid.ofRows
private theorem box19941_22_gram380_run0_eq : (box19941_22_gram379_left.bind (run row19941Orientation.signs 32 0xa372a362a2b1b291729163b097407240723021303210a29642962196a9b461b470946094b974a674917490626152b632653264b19761b74192b0612063b8b6a764a761b4a674917460b39062b63264b142b1b6916391978174ba93b8b6a764a7b974a6749174907487b3b2536152653292b19781b741b341403164b074ba63b8b6a7b974a674917487b39781b6714351b741612074baa1b4605254b143b150b1b051b741b031)) = box19941_22_gram380_run0 := by decide +kernel

private def box19941_22_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram380_run0.bind (run row19941Orientation.signs 32 0xa372a362a2b1b291729163b097407240723021303210a29642962196a9b461b470946094b974a674917490626152b632653264b19761b74192b0612063b8b6a764a761b4a674917460b39062b63264b142b1b6916391978174ba93b8b6a764a7b974a6749174))).map Grid.toRows)
private def box19941_22_gram380_run32 : Option (Grid 12) := box19941_22_gram380_run32Rows.map Grid.ofRows
private theorem box19941_22_gram380_run32_eq : (box19941_22_gram380_run0.bind (run row19941Orientation.signs 32 0xa372a362a2b1b291729163b097407240723021303210a29642962196a9b461b470946094b974a674917490626152b632653264b19761b74192b0612063b8b6a764a761b4a674917460b39062b63264b142b1b6916391978174ba93b8b6a764a7b974a6749174)) = box19941_22_gram380_run32 := by decide +kernel

private def box19941_22_gram380_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram380_run32.bind (run row19941Orientation.signs 19 0xa372a362a2b1b291729163b097407240723021303210a29642962196a9b461b470946094b974))).map Grid.toRows)
private def box19941_22_gram380_run64 : Option (Grid 12) := box19941_22_gram380_run64Rows.map Grid.ofRows
private theorem box19941_22_gram380_run64_eq : (box19941_22_gram380_run32.bind (run row19941Orientation.signs 19 0xa372a362a2b1b291729163b097407240723021303210a29642962196a9b461b470946094b974)) = box19941_22_gram380_run64 := by decide +kernel

private theorem box19941_22_gram380_run : box19941_22_gram379_left.bind (run row19941Orientation.signs 83 0xa372a362a2b1b291729163b097407240723021303210a29642962196a9b461b470946094b974a674917490626152b632653264b19761b74192b0612063b8b6a764a761b4a674917460b39062b63264b142b1b6916391978174ba93b8b6a764a7b974a6749174907487b3b2536152653292b19781b741b341403164b074ba63b8b6a7b974a674917487b39781b6714351b741612074baa1b4605254b143b150b1b051b741b031) = box19941_22_gram380_run64 :=
  run_from_eq row19941Orientation.signs 32 51 0xa372a362a2b1b291729163b097407240723021303210a29642962196a9b461b470946094b974a674917490626152b632653264b19761b74192b0612063b8b6a764a761b4a674917460b39062b63264b142b1b6916391978174ba93b8b6a764a7b974a6749174907487b3b2536152653292b19781b741b341403164b074ba63b8b6a7b974a674917487b39781b6714351b741612074baa1b4605254b143b150b1b051b741b031 box19941_22_gram380_run0_eq (run_from_eq row19941Orientation.signs 32 19 0xa372a362a2b1b291729163b097407240723021303210a29642962196a9b461b470946094b974a674917490626152b632653264b19761b74192b0612063b8b6a764a761b4a674917460b39062b63264b142b1b6916391978174ba93b8b6a764a7b974a6749174 box19941_22_gram380_run32_eq (box19941_22_gram380_run64_eq))

def box19941_22_gram380 : Tree 12 := .close 83 0xa372a362a2b1b291729163b097407240723021303210a29642962196a9b461b470946094b974a674917490626152b632653264b19761b74192b0612063b8b6a764a761b4a674917460b39062b63264b142b1b6916391978174ba93b8b6a764a7b974a6749174907487b3b2536152653292b19781b741b341403164b074ba63b8b6a7b974a674917487b39781b6714351b741612074baa1b4605254b143b150b1b051b741b031
private theorem box19941_22_gram380_checked : box19941_22_gram380.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram379_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram380_run (by decide +kernel)

private def box19941_22_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram379_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_22_gram381_run0 : Option (Grid 12) := box19941_22_gram381_run0Rows.map Grid.ofRows
private theorem box19941_22_gram381_run0_eq : (box19941_22_gram379_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_22_gram381_run0 := by decide +kernel

private theorem box19941_22_gram381_run : box19941_22_gram379_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_22_gram381_run0 :=
  box19941_22_gram381_run0_eq

def box19941_22_gram381 : Tree 12 := .close 1 0xb031
private theorem box19941_22_gram381_checked : box19941_22_gram381.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram379_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram381_run (by decide +kernel)

def box19941_22_gram379 : Tree 12 := .split 16 0x908190414031917481b39781b34191a4a974435174ba43baa1b487b381b3b341 1 11 (131922527908705) box19941_22_gram380 box19941_22_gram381
private theorem box19941_22_gram379_checked : box19941_22_gram379.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram373_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram379_run box19941_22_gram379_left_eq box19941_22_gram379_right_eq box19941_22_gram380_checked box19941_22_gram381_checked

def box19941_22_gram373 : Tree 12 := .split 6 0xa97474baa2b5a5b454b1b731 4 11 (93948630028776) box19941_22_gram374 box19941_22_gram379
private theorem box19941_22_gram373_checked : box19941_22_gram373.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram372_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram373_run box19941_22_gram373_left_eq box19941_22_gram373_right_eq box19941_22_gram374_checked box19941_22_gram379_checked

private def box19941_22_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram372_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_22_gram382_run0 : Option (Grid 12) := box19941_22_gram382_run0Rows.map Grid.ofRows
private theorem box19941_22_gram382_run0_eq : (box19941_22_gram372_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_22_gram382_run0 := by decide +kernel

private theorem box19941_22_gram382_run : box19941_22_gram372_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_22_gram382_run0 :=
  box19941_22_gram382_run0_eq

def box19941_22_gram382 : Tree 12 := .close 1 0xb031
private theorem box19941_22_gram382_checked : box19941_22_gram382.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram372_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram382_run (by decide +kernel)

def box19941_22_gram372 : Tree 12 := .split 0 0x0 1 11 (147078872580742) box19941_22_gram373 box19941_22_gram382
private theorem box19941_22_gram372_checked : box19941_22_gram372.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram364_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram372_run box19941_22_gram372_left_eq box19941_22_gram372_right_eq box19941_22_gram373_checked box19941_22_gram382_checked

def box19941_22_gram364 : Tree 12 := .split 0 0x0 4 11 (71131076820883) box19941_22_gram365 box19941_22_gram372
private theorem box19941_22_gram364_checked : box19941_22_gram364.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram363_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram364_run box19941_22_gram364_left_eq box19941_22_gram364_right_eq box19941_22_gram365_checked box19941_22_gram372_checked

private def box19941_22_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram363_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_22_gram383_run0 : Option (Grid 12) := box19941_22_gram383_run0Rows.map Grid.ofRows
private theorem box19941_22_gram383_run0_eq : (box19941_22_gram363_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_22_gram383_run0 := by decide +kernel

private theorem box19941_22_gram383_run : box19941_22_gram363_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_22_gram383_run0 :=
  box19941_22_gram383_run0_eq

private def box19941_22_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram383_run0 0 0 1 11 (162401289652454) false).map Grid.toRows)
private def box19941_22_gram383_left : Option (Grid 12) := box19941_22_gram383_leftRows.map Grid.ofRows
private theorem box19941_22_gram383_left_eq : splitChild? row19941Orientation.signs box19941_22_gram383_run0 0 0 1 11 (162401289652454) false = box19941_22_gram383_left := by decide +kernel

private def box19941_22_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram383_run0 0 0 1 11 (162401289652454) true).map Grid.toRows)
private def box19941_22_gram383_right : Option (Grid 12) := box19941_22_gram383_rightRows.map Grid.ofRows
private theorem box19941_22_gram383_right_eq : splitChild? row19941Orientation.signs box19941_22_gram383_run0 0 0 1 11 (162401289652454) true = box19941_22_gram383_right := by decide +kernel

private def box19941_22_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram383_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_22_gram384_run0 : Option (Grid 12) := box19941_22_gram384_run0Rows.map Grid.ofRows
private theorem box19941_22_gram384_run0_eq : (box19941_22_gram383_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_22_gram384_run0 := by decide +kernel

private theorem box19941_22_gram384_run : box19941_22_gram383_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_22_gram384_run0 :=
  box19941_22_gram384_run0_eq

private def box19941_22_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram384_run0 0 0 4 11 (71131076820883) false).map Grid.toRows)
private def box19941_22_gram384_left : Option (Grid 12) := box19941_22_gram384_leftRows.map Grid.ofRows
private theorem box19941_22_gram384_left_eq : splitChild? row19941Orientation.signs box19941_22_gram384_run0 0 0 4 11 (71131076820883) false = box19941_22_gram384_left := by decide +kernel

private def box19941_22_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram384_run0 0 0 4 11 (71131076820883) true).map Grid.toRows)
private def box19941_22_gram384_right : Option (Grid 12) := box19941_22_gram384_rightRows.map Grid.ofRows
private theorem box19941_22_gram384_right_eq : splitChild? row19941Orientation.signs box19941_22_gram384_run0 0 0 4 11 (71131076820883) true = box19941_22_gram384_right := by decide +kernel

private def box19941_22_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram384_left.bind (run row19941Orientation.signs 32 0x536263525341632054ba43ba65a7b4a5b354a5b3a65360526532a351435150416520632075ba54bab754a5b3b7a36052a532754150b4b35454b3a2b3a243a341b041a53174314231403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_22_gram385_run0 : Option (Grid 12) := box19941_22_gram385_run0Rows.map Grid.ofRows
private theorem box19941_22_gram385_run0_eq : (box19941_22_gram384_left.bind (run row19941Orientation.signs 32 0x536263525341632054ba43ba65a7b4a5b354a5b3a65360526532a351435150416520632075ba54bab754a5b3b7a36052a532754150b4b35454b3a2b3a243a341b041a53174314231403143ba43b5a1b454b1)) = box19941_22_gram385_run0 := by decide +kernel

private def box19941_22_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram385_run0.bind (run row19941Orientation.signs 9 0x536263525341632054ba43ba65a7b4a5b354))).map Grid.toRows)
private def box19941_22_gram385_run32 : Option (Grid 12) := box19941_22_gram385_run32Rows.map Grid.ofRows
private theorem box19941_22_gram385_run32_eq : (box19941_22_gram385_run0.bind (run row19941Orientation.signs 9 0x536263525341632054ba43ba65a7b4a5b354)) = box19941_22_gram385_run32 := by decide +kernel

private theorem box19941_22_gram385_run : box19941_22_gram384_left.bind (run row19941Orientation.signs 41 0x536263525341632054ba43ba65a7b4a5b354a5b3a65360526532a351435150416520632075ba54bab754a5b3b7a36052a532754150b4b35454b3a2b3a243a341b041a53174314231403143ba43b5a1b454b1) = box19941_22_gram385_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x536263525341632054ba43ba65a7b4a5b354a5b3a65360526532a351435150416520632075ba54bab754a5b3b7a36052a532754150b4b35454b3a2b3a243a341b041a53174314231403143ba43b5a1b454b1 box19941_22_gram385_run0_eq (box19941_22_gram385_run32_eq)

def box19941_22_gram385 : Tree 12 := .close 41 0x536263525341632054ba43ba65a7b4a5b354a5b3a65360526532a351435150416520632075ba54bab754a5b3b7a36052a532754150b4b35454b3a2b3a243a341b041a53174314231403143ba43b5a1b454b1
private theorem box19941_22_gram385_checked : box19941_22_gram385.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram384_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram385_run (by decide +kernel)

private def box19941_22_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram384_right.bind (run row19941Orientation.signs 4 0xa2b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_22_gram386_run0 : Option (Grid 12) := box19941_22_gram386_run0Rows.map Grid.ofRows
private theorem box19941_22_gram386_run0_eq : (box19941_22_gram384_right.bind (run row19941Orientation.signs 4 0xa2b5a5b4a1b454b1)) = box19941_22_gram386_run0 := by decide +kernel

private theorem box19941_22_gram386_run : box19941_22_gram384_right.bind (run row19941Orientation.signs 4 0xa2b5a5b4a1b454b1) = box19941_22_gram386_run0 :=
  box19941_22_gram386_run0_eq

private def box19941_22_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram386_run0 0 0 3 11 (-52912870707845) false).map Grid.toRows)
private def box19941_22_gram386_left : Option (Grid 12) := box19941_22_gram386_leftRows.map Grid.ofRows
private theorem box19941_22_gram386_left_eq : splitChild? row19941Orientation.signs box19941_22_gram386_run0 0 0 3 11 (-52912870707845) false = box19941_22_gram386_left := by decide +kernel

private def box19941_22_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram386_run0 0 0 3 11 (-52912870707845) true).map Grid.toRows)
private def box19941_22_gram386_right : Option (Grid 12) := box19941_22_gram386_rightRows.map Grid.ofRows
private theorem box19941_22_gram386_right_eq : splitChild? row19941Orientation.signs box19941_22_gram386_run0 0 0 3 11 (-52912870707845) true = box19941_22_gram386_right := by decide +kernel

private def box19941_22_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram386_left.bind (run row19941Orientation.signs 5 0x708187b381b3b253b731))).map Grid.toRows)
private def box19941_22_gram387_run0 : Option (Grid 12) := box19941_22_gram387_run0Rows.map Grid.ofRows
private theorem box19941_22_gram387_run0_eq : (box19941_22_gram386_left.bind (run row19941Orientation.signs 5 0x708187b381b3b253b731)) = box19941_22_gram387_run0 := by decide +kernel

private theorem box19941_22_gram387_run : box19941_22_gram386_left.bind (run row19941Orientation.signs 5 0x708187b381b3b253b731) = box19941_22_gram387_run0 :=
  box19941_22_gram387_run0_eq

private def box19941_22_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram387_run0 0 0 4 11 (93948630028776) false).map Grid.toRows)
private def box19941_22_gram387_left : Option (Grid 12) := box19941_22_gram387_leftRows.map Grid.ofRows
private theorem box19941_22_gram387_left_eq : splitChild? row19941Orientation.signs box19941_22_gram387_run0 0 0 4 11 (93948630028776) false = box19941_22_gram387_left := by decide +kernel

private def box19941_22_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram387_run0 0 0 4 11 (93948630028776) true).map Grid.toRows)
private def box19941_22_gram387_right : Option (Grid 12) := box19941_22_gram387_rightRows.map Grid.ofRows
private theorem box19941_22_gram387_right_eq : splitChild? row19941Orientation.signs box19941_22_gram387_run0 0 0 4 11 (93948630028776) true = box19941_22_gram387_right := by decide +kernel

private def box19941_22_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram387_left.bind (run row19941Orientation.signs 14 0xa5b3a35174a5a5b3a351a5b37541a3414031743043ba43b5a1b454b1))).map Grid.toRows)
private def box19941_22_gram388_run0 : Option (Grid 12) := box19941_22_gram388_run0Rows.map Grid.ofRows
private theorem box19941_22_gram388_run0_eq : (box19941_22_gram387_left.bind (run row19941Orientation.signs 14 0xa5b3a35174a5a5b3a351a5b37541a3414031743043ba43b5a1b454b1)) = box19941_22_gram388_run0 := by decide +kernel

private theorem box19941_22_gram388_run : box19941_22_gram387_left.bind (run row19941Orientation.signs 14 0xa5b3a35174a5a5b3a351a5b37541a3414031743043ba43b5a1b454b1) = box19941_22_gram388_run0 :=
  box19941_22_gram388_run0_eq

private def box19941_22_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram388_run0 0 0 1 11 (139583736444561) false).map Grid.toRows)
private def box19941_22_gram388_left : Option (Grid 12) := box19941_22_gram388_leftRows.map Grid.ofRows
private theorem box19941_22_gram388_left_eq : splitChild? row19941Orientation.signs box19941_22_gram388_run0 0 0 1 11 (139583736444561) false = box19941_22_gram388_left := by decide +kernel

private def box19941_22_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram388_run0 0 0 1 11 (139583736444561) true).map Grid.toRows)
private def box19941_22_gram388_right : Option (Grid 12) := box19941_22_gram388_rightRows.map Grid.ofRows
private theorem box19941_22_gram388_right_eq : splitChild? row19941Orientation.signs box19941_22_gram388_run0 0 0 1 11 (139583736444561) true = box19941_22_gram388_right := by decide +kernel

private def box19941_22_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram388_left.bind (run row19941Orientation.signs 32 0x653263b063203210b6a765a7a5b3a65321535362605265a775b4a6536532b730632074ba70b4605265326571b04150414031b7306320612074a575b470b460524351b0415041403143b0b73074a5a5b4b75454b1b051))).map Grid.toRows)
private def box19941_22_gram389_run0 : Option (Grid 12) := box19941_22_gram389_run0Rows.map Grid.ofRows
private theorem box19941_22_gram389_run0_eq : (box19941_22_gram388_left.bind (run row19941Orientation.signs 32 0x653263b063203210b6a765a7a5b3a65321535362605265a775b4a6536532b730632074ba70b4605265326571b04150414031b7306320612074a575b470b460524351b0415041403143b0b73074a5a5b4b75454b1b051)) = box19941_22_gram389_run0 := by decide +kernel

private def box19941_22_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram389_run0.bind (run row19941Orientation.signs 11 0x653263b063203210b6a765a7a5b3a653215353626052))).map Grid.toRows)
private def box19941_22_gram389_run32 : Option (Grid 12) := box19941_22_gram389_run32Rows.map Grid.ofRows
private theorem box19941_22_gram389_run32_eq : (box19941_22_gram389_run0.bind (run row19941Orientation.signs 11 0x653263b063203210b6a765a7a5b3a653215353626052)) = box19941_22_gram389_run32 := by decide +kernel

private theorem box19941_22_gram389_run : box19941_22_gram388_left.bind (run row19941Orientation.signs 43 0x653263b063203210b6a765a7a5b3a65321535362605265a775b4a6536532b730632074ba70b4605265326571b04150414031b7306320612074a575b470b460524351b0415041403143b0b73074a5a5b4b75454b1b051) = box19941_22_gram389_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x653263b063203210b6a765a7a5b3a65321535362605265a775b4a6536532b730632074ba70b4605265326571b04150414031b7306320612074a575b470b460524351b0415041403143b0b73074a5a5b4b75454b1b051 box19941_22_gram389_run0_eq (box19941_22_gram389_run32_eq)

def box19941_22_gram389 : Tree 12 := .close 43 0x653263b063203210b6a765a7a5b3a65321535362605265a775b4a6536532b730632074ba70b4605265326571b04150414031b7306320612074a575b470b460524351b0415041403143b0b73074a5a5b4b75454b1b051
private theorem box19941_22_gram389_checked : box19941_22_gram389.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram388_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram389_run (by decide +kernel)

private def box19941_22_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram388_right.bind (run row19941Orientation.signs 32 0x653263b0b630b62063b8b6a765a7a67575b4b754a5b3b7a3a653b253605265326381a351b04150414031612043ba74a5a5b475b4a1b4a5b381b3605254b143b150b1b051b341b041b731))).map Grid.toRows)
private def box19941_22_gram390_run0 : Option (Grid 12) := box19941_22_gram390_run0Rows.map Grid.ofRows
private theorem box19941_22_gram390_run0_eq : (box19941_22_gram388_right.bind (run row19941Orientation.signs 32 0x653263b0b630b62063b8b6a765a7a67575b4b754a5b3b7a3a653b253605265326381a351b04150414031612043ba74a5a5b475b4a1b4a5b381b3605254b143b150b1b051b341b041b731)) = box19941_22_gram390_run0 := by decide +kernel

private def box19941_22_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram390_run0.bind (run row19941Orientation.signs 5 0x653263b0b630b62063b8))).map Grid.toRows)
private def box19941_22_gram390_run32 : Option (Grid 12) := box19941_22_gram390_run32Rows.map Grid.ofRows
private theorem box19941_22_gram390_run32_eq : (box19941_22_gram390_run0.bind (run row19941Orientation.signs 5 0x653263b0b630b62063b8)) = box19941_22_gram390_run32 := by decide +kernel

private theorem box19941_22_gram390_run : box19941_22_gram388_right.bind (run row19941Orientation.signs 37 0x653263b0b630b62063b8b6a765a7a67575b4b754a5b3b7a3a653b253605265326381a351b04150414031612043ba74a5a5b475b4a1b4a5b381b3605254b143b150b1b051b341b041b731) = box19941_22_gram390_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x653263b0b630b62063b8b6a765a7a67575b4b754a5b3b7a3a653b253605265326381a351b04150414031612043ba74a5a5b475b4a1b4a5b381b3605254b143b150b1b051b341b041b731 box19941_22_gram390_run0_eq (box19941_22_gram390_run32_eq)

def box19941_22_gram390 : Tree 12 := .close 37 0x653263b0b630b62063b8b6a765a7a67575b4b754a5b3b7a3a653b253605265326381a351b04150414031612043ba74a5a5b475b4a1b4a5b381b3605254b143b150b1b051b341b041b731
private theorem box19941_22_gram390_checked : box19941_22_gram390.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram388_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram390_run (by decide +kernel)

def box19941_22_gram388 : Tree 12 := .split 14 0xa5b3a35174a5a5b3a351a5b37541a3414031743043ba43b5a1b454b1 1 11 (139583736444561) box19941_22_gram389 box19941_22_gram390
private theorem box19941_22_gram388_checked : box19941_22_gram388.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram387_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram388_run box19941_22_gram388_left_eq box19941_22_gram388_right_eq box19941_22_gram389_checked box19941_22_gram390_checked

private def box19941_22_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram387_right.bind (run row19941Orientation.signs 7 0xa5b3a351435174ba43baa5b4a1b4))).map Grid.toRows)
private def box19941_22_gram391_run0 : Option (Grid 12) := box19941_22_gram391_run0Rows.map Grid.ofRows
private theorem box19941_22_gram391_run0_eq : (box19941_22_gram387_right.bind (run row19941Orientation.signs 7 0xa5b3a351435174ba43baa5b4a1b4)) = box19941_22_gram391_run0 := by decide +kernel

private theorem box19941_22_gram391_run : box19941_22_gram387_right.bind (run row19941Orientation.signs 7 0xa5b3a351435174ba43baa5b4a1b4) = box19941_22_gram391_run0 :=
  box19941_22_gram391_run0_eq

private def box19941_22_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram391_run0 0 0 1 11 (139583736444561) false).map Grid.toRows)
private def box19941_22_gram391_left : Option (Grid 12) := box19941_22_gram391_leftRows.map Grid.ofRows
private theorem box19941_22_gram391_left_eq : splitChild? row19941Orientation.signs box19941_22_gram391_run0 0 0 1 11 (139583736444561) false = box19941_22_gram391_left := by decide +kernel

private def box19941_22_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram391_run0 0 0 1 11 (139583736444561) true).map Grid.toRows)
private def box19941_22_gram391_right : Option (Grid 12) := box19941_22_gram391_rightRows.map Grid.ofRows
private theorem box19941_22_gram391_right_eq : splitChild? row19941Orientation.signs box19941_22_gram391_run0 0 0 1 11 (139583736444561) true = box19941_22_gram391_right := by decide +kernel

private def box19941_22_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram391_left.bind (run row19941Orientation.signs 32 0xb0a3a073a362a63263b063b8b6a7a653b63265326391b671b74174baa2769174a2b39783a6536153615265326391b74174ba93b87296a37575b47094b974917487b3a5b3978390b2615265326391b74192b074ba93b8a37575b4b9749174907487b3978365b29062b671b74174ba93b8b97487b3a5b392b390819371b741904174ba91749783b74174ba93b891a4b974a97487b3b74174bab741403174ba4351a051b730b75454b1a351b051b731))).map Grid.toRows)
private def box19941_22_gram392_run0 : Option (Grid 12) := box19941_22_gram392_run0Rows.map Grid.ofRows
private theorem box19941_22_gram392_run0_eq : (box19941_22_gram391_left.bind (run row19941Orientation.signs 32 0xb0a3a073a362a63263b063b8b6a7a653b63265326391b671b74174baa2769174a2b39783a6536153615265326391b74174ba93b87296a37575b47094b974917487b3a5b3978390b2615265326391b74192b074ba93b8a37575b4b9749174907487b3978365b29062b671b74174ba93b8b97487b3a5b392b390819371b741904174ba91749783b74174ba93b891a4b974a97487b3b74174bab741403174ba4351a051b730b75454b1a351b051b731)) = box19941_22_gram392_run0 := by decide +kernel

private def box19941_22_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram392_run0.bind (run row19941Orientation.signs 32 0xb0a3a073a362a63263b063b8b6a7a653b63265326391b671b74174baa2769174a2b39783a6536153615265326391b74174ba93b87296a37575b47094b974917487b3a5b3978390b2615265326391b74192b074ba93b8a37575b4b9749174907487b3978365b29062b671b74174ba))).map Grid.toRows)
private def box19941_22_gram392_run32 : Option (Grid 12) := box19941_22_gram392_run32Rows.map Grid.ofRows
private theorem box19941_22_gram392_run32_eq : (box19941_22_gram392_run0.bind (run row19941Orientation.signs 32 0xb0a3a073a362a63263b063b8b6a7a653b63265326391b671b74174baa2769174a2b39783a6536153615265326391b74174ba93b87296a37575b47094b974917487b3a5b3978390b2615265326391b74192b074ba93b8a37575b4b9749174907487b3978365b29062b671b74174ba)) = box19941_22_gram392_run32 := by decide +kernel

private def box19941_22_gram392_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram392_run32.bind (run row19941Orientation.signs 23 0xb0a3a073a362a63263b063b8b6a7a653b63265326391b671b74174baa2769174a2b39783a6536153615265326391))).map Grid.toRows)
private def box19941_22_gram392_run64 : Option (Grid 12) := box19941_22_gram392_run64Rows.map Grid.ofRows
private theorem box19941_22_gram392_run64_eq : (box19941_22_gram392_run32.bind (run row19941Orientation.signs 23 0xb0a3a073a362a63263b063b8b6a7a653b63265326391b671b74174baa2769174a2b39783a6536153615265326391)) = box19941_22_gram392_run64 := by decide +kernel

private theorem box19941_22_gram392_run : box19941_22_gram391_left.bind (run row19941Orientation.signs 87 0xb0a3a073a362a63263b063b8b6a7a653b63265326391b671b74174baa2769174a2b39783a6536153615265326391b74174ba93b87296a37575b47094b974917487b3a5b3978390b2615265326391b74192b074ba93b8a37575b4b9749174907487b3978365b29062b671b74174ba93b8b97487b3a5b392b390819371b741904174ba91749783b74174ba93b891a4b974a97487b3b74174bab741403174ba4351a051b730b75454b1a351b051b731) = box19941_22_gram392_run64 :=
  run_from_eq row19941Orientation.signs 32 55 0xb0a3a073a362a63263b063b8b6a7a653b63265326391b671b74174baa2769174a2b39783a6536153615265326391b74174ba93b87296a37575b47094b974917487b3a5b3978390b2615265326391b74192b074ba93b8a37575b4b9749174907487b3978365b29062b671b74174ba93b8b97487b3a5b392b390819371b741904174ba91749783b74174ba93b891a4b974a97487b3b74174bab741403174ba4351a051b730b75454b1a351b051b731 box19941_22_gram392_run0_eq (run_from_eq row19941Orientation.signs 32 23 0xb0a3a073a362a63263b063b8b6a7a653b63265326391b671b74174baa2769174a2b39783a6536153615265326391b74174ba93b87296a37575b47094b974917487b3a5b3978390b2615265326391b74192b074ba93b8a37575b4b9749174907487b3978365b29062b671b74174ba box19941_22_gram392_run32_eq (box19941_22_gram392_run64_eq))

def box19941_22_gram392 : Tree 12 := .close 87 0xb0a3a073a362a63263b063b8b6a7a653b63265326391b671b74174baa2769174a2b39783a6536153615265326391b74174ba93b87296a37575b47094b974917487b3a5b3978390b2615265326391b74192b074ba93b8a37575b4b9749174907487b3978365b29062b671b74174ba93b8b97487b3a5b392b390819371b741904174ba91749783b74174ba93b891a4b974a97487b3b74174bab741403174ba4351a051b730b75454b1a351b051b731
private theorem box19941_22_gram392_checked : box19941_22_gram392.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram391_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram392_run (by decide +kernel)

private def box19941_22_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram391_right.bind (run row19941Orientation.signs 17 0x5362635265a775b4a5b3a65365326381a35174baa1b4a5b381b354b1a351b341b731))).map Grid.toRows)
private def box19941_22_gram393_run0 : Option (Grid 12) := box19941_22_gram393_run0Rows.map Grid.ofRows
private theorem box19941_22_gram393_run0_eq : (box19941_22_gram391_right.bind (run row19941Orientation.signs 17 0x5362635265a775b4a5b3a65365326381a35174baa1b4a5b381b354b1a351b341b731)) = box19941_22_gram393_run0 := by decide +kernel

private theorem box19941_22_gram393_run : box19941_22_gram391_right.bind (run row19941Orientation.signs 17 0x5362635265a775b4a5b3a65365326381a35174baa1b4a5b381b354b1a351b341b731) = box19941_22_gram393_run0 :=
  box19941_22_gram393_run0_eq

def box19941_22_gram393 : Tree 12 := .close 17 0x5362635265a775b4a5b3a65365326381a35174baa1b4a5b381b354b1a351b341b731
private theorem box19941_22_gram393_checked : box19941_22_gram393.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram391_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram393_run (by decide +kernel)

def box19941_22_gram391 : Tree 12 := .split 7 0xa5b3a351435174ba43baa5b4a1b4 1 11 (139583736444561) box19941_22_gram392 box19941_22_gram393
private theorem box19941_22_gram391_checked : box19941_22_gram391.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram387_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram391_run box19941_22_gram391_left_eq box19941_22_gram391_right_eq box19941_22_gram392_checked box19941_22_gram393_checked

def box19941_22_gram387 : Tree 12 := .split 5 0x708187b381b3b253b731 4 11 (93948630028776) box19941_22_gram388 box19941_22_gram391
private theorem box19941_22_gram387_checked : box19941_22_gram387.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram386_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram387_run box19941_22_gram387_left_eq box19941_22_gram387_right_eq box19941_22_gram388_checked box19941_22_gram391_checked

private def box19941_22_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram386_right.bind (run row19941Orientation.signs 25 0xba60b630a6306320a0b4a354a054a5b354b363b260b2a0326032b6714031b72132b043ba43b5a2b3b683b083b253a34143b0))).map Grid.toRows)
private def box19941_22_gram394_run0 : Option (Grid 12) := box19941_22_gram394_run0Rows.map Grid.ofRows
private theorem box19941_22_gram394_run0_eq : (box19941_22_gram386_right.bind (run row19941Orientation.signs 25 0xba60b630a6306320a0b4a354a054a5b354b363b260b2a0326032b6714031b72132b043ba43b5a2b3b683b083b253a34143b0)) = box19941_22_gram394_run0 := by decide +kernel

private theorem box19941_22_gram394_run : box19941_22_gram386_right.bind (run row19941Orientation.signs 25 0xba60b630a6306320a0b4a354a054a5b354b363b260b2a0326032b6714031b72132b043ba43b5a2b3b683b083b253a34143b0) = box19941_22_gram394_run0 :=
  box19941_22_gram394_run0_eq

def box19941_22_gram394 : Tree 12 := .close 25 0xba60b630a6306320a0b4a354a054a5b354b363b260b2a0326032b6714031b72132b043ba43b5a2b3b683b083b253a34143b0
private theorem box19941_22_gram394_checked : box19941_22_gram394.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram386_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram394_run (by decide +kernel)

def box19941_22_gram386 : Tree 12 := .split 4 0xa2b5a5b4a1b454b1 3 11 (-52912870707845) box19941_22_gram387 box19941_22_gram394
private theorem box19941_22_gram386_checked : box19941_22_gram386.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram384_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram386_run box19941_22_gram386_left_eq box19941_22_gram386_right_eq box19941_22_gram387_checked box19941_22_gram394_checked

def box19941_22_gram384 : Tree 12 := .split 1 0xb051 4 11 (71131076820883) box19941_22_gram385 box19941_22_gram386
private theorem box19941_22_gram384_checked : box19941_22_gram384.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram383_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram384_run box19941_22_gram384_left_eq box19941_22_gram384_right_eq box19941_22_gram385_checked box19941_22_gram386_checked

private def box19941_22_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram383_right.bind (run row19941Orientation.signs 28 0x63ba63b8b386b6326381a341b310a1b481b3b6526152653243b1b6816381b451b051b130b3106183b253615265326381b08181b3b351b051))).map Grid.toRows)
private def box19941_22_gram395_run0 : Option (Grid 12) := box19941_22_gram395_run0Rows.map Grid.ofRows
private theorem box19941_22_gram395_run0_eq : (box19941_22_gram383_right.bind (run row19941Orientation.signs 28 0x63ba63b8b386b6326381a341b310a1b481b3b6526152653243b1b6816381b451b051b130b3106183b253615265326381b08181b3b351b051)) = box19941_22_gram395_run0 := by decide +kernel

private theorem box19941_22_gram395_run : box19941_22_gram383_right.bind (run row19941Orientation.signs 28 0x63ba63b8b386b6326381a341b310a1b481b3b6526152653243b1b6816381b451b051b130b3106183b253615265326381b08181b3b351b051) = box19941_22_gram395_run0 :=
  box19941_22_gram395_run0_eq

def box19941_22_gram395 : Tree 12 := .close 28 0x63ba63b8b386b6326381a341b310a1b481b3b6526152653243b1b6816381b451b051b130b3106183b253615265326381b08181b3b351b051
private theorem box19941_22_gram395_checked : box19941_22_gram395.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram383_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram395_run (by decide +kernel)

def box19941_22_gram383 : Tree 12 := .split 2 0xb083b253 1 11 (162401289652454) box19941_22_gram384 box19941_22_gram395
private theorem box19941_22_gram383_checked : box19941_22_gram383.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram363_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram383_run box19941_22_gram383_left_eq box19941_22_gram383_right_eq box19941_22_gram384_checked box19941_22_gram395_checked

def box19941_22_gram363 : Tree 12 := .split 0 0x0 3 11 (-80329771010591) box19941_22_gram364 box19941_22_gram383
theorem box19941_22_gram363_checked : box19941_22_gram363.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram362_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram363_run box19941_22_gram363_left_eq box19941_22_gram363_right_eq box19941_22_gram364_checked box19941_22_gram383_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
