module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_23_gram391_run : box19941_23_gram390_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram390_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram390_left

private def box19941_23_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram390_left 0 0 3 11 (-80263517569960) false).map Grid.toRows)
private def box19941_23_gram391_left : Option (Grid 12) := box19941_23_gram391_leftRows.map Grid.ofRows
private theorem box19941_23_gram391_left_eq : splitChild? row19941Orientation.signs box19941_23_gram390_left 0 0 3 11 (-80263517569960) false = box19941_23_gram391_left := by decide +kernel

private def box19941_23_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram390_left 0 0 3 11 (-80263517569960) true).map Grid.toRows)
private def box19941_23_gram391_right : Option (Grid 12) := box19941_23_gram391_rightRows.map Grid.ofRows
private theorem box19941_23_gram391_right_eq : splitChild? row19941Orientation.signs box19941_23_gram390_left 0 0 3 11 (-80263517569960) true = box19941_23_gram391_right := by decide +kernel

private theorem box19941_23_gram392_run : box19941_23_gram391_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram391_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram391_left

private def box19941_23_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram391_left 0 0 4 11 (71586646132273) false).map Grid.toRows)
private def box19941_23_gram392_left : Option (Grid 12) := box19941_23_gram392_leftRows.map Grid.ofRows
private theorem box19941_23_gram392_left_eq : splitChild? row19941Orientation.signs box19941_23_gram391_left 0 0 4 11 (71586646132273) false = box19941_23_gram392_left := by decide +kernel

private def box19941_23_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram391_left 0 0 4 11 (71586646132273) true).map Grid.toRows)
private def box19941_23_gram392_right : Option (Grid 12) := box19941_23_gram392_rightRows.map Grid.ofRows
private theorem box19941_23_gram392_right_eq : splitChild? row19941Orientation.signs box19941_23_gram391_left 0 0 4 11 (71586646132273) true = box19941_23_gram392_right := by decide +kernel

private def box19941_23_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram392_left.bind (run row19941Orientation.signs 4 0xb0414231403143b1))).map Grid.toRows)
private def box19941_23_gram393_run0 : Option (Grid 12) := box19941_23_gram393_run0Rows.map Grid.ofRows
private theorem box19941_23_gram393_run0_eq : (box19941_23_gram392_left.bind (run row19941Orientation.signs 4 0xb0414231403143b1)) = box19941_23_gram393_run0 := by decide +kernel

private theorem box19941_23_gram393_run : box19941_23_gram392_left.bind (run row19941Orientation.signs 4 0xb0414231403143b1) = box19941_23_gram393_run0 :=
  box19941_23_gram393_run0_eq

private def box19941_23_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram393_run0 0 0 1 11 (148846244326313) false).map Grid.toRows)
private def box19941_23_gram393_left : Option (Grid 12) := box19941_23_gram393_leftRows.map Grid.ofRows
private theorem box19941_23_gram393_left_eq : splitChild? row19941Orientation.signs box19941_23_gram393_run0 0 0 1 11 (148846244326313) false = box19941_23_gram393_left := by decide +kernel

private def box19941_23_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram393_run0 0 0 1 11 (148846244326313) true).map Grid.toRows)
private def box19941_23_gram393_right : Option (Grid 12) := box19941_23_gram393_rightRows.map Grid.ofRows
private theorem box19941_23_gram393_right_eq : splitChild? row19941Orientation.signs box19941_23_gram393_run0 0 0 1 11 (148846244326313) true = box19941_23_gram393_right := by decide +kernel

private def box19941_23_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram393_left.bind (run row19941Orientation.signs 5 0xa24343b1b251b051b731))).map Grid.toRows)
private def box19941_23_gram394_run0 : Option (Grid 12) := box19941_23_gram394_run0Rows.map Grid.ofRows
private theorem box19941_23_gram394_run0_eq : (box19941_23_gram393_left.bind (run row19941Orientation.signs 5 0xa24343b1b251b051b731)) = box19941_23_gram394_run0 := by decide +kernel

private theorem box19941_23_gram394_run : box19941_23_gram393_left.bind (run row19941Orientation.signs 5 0xa24343b1b251b051b731) = box19941_23_gram394_run0 :=
  box19941_23_gram394_run0_eq

private def box19941_23_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram394_run0 0 0 4 11 (48814234817367) false).map Grid.toRows)
private def box19941_23_gram394_left : Option (Grid 12) := box19941_23_gram394_leftRows.map Grid.ofRows
private theorem box19941_23_gram394_left_eq : splitChild? row19941Orientation.signs box19941_23_gram394_run0 0 0 4 11 (48814234817367) false = box19941_23_gram394_left := by decide +kernel

private def box19941_23_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram394_run0 0 0 4 11 (48814234817367) true).map Grid.toRows)
private def box19941_23_gram394_right : Option (Grid 12) := box19941_23_gram394_rightRows.map Grid.ofRows
private theorem box19941_23_gram394_right_eq : splitChild? row19941Orientation.signs box19941_23_gram394_run0 0 0 4 11 (48814234817367) true = box19941_23_gram394_right := by decide +kernel

private def box19941_23_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram394_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1))).map Grid.toRows)
private def box19941_23_gram395_run0 : Option (Grid 12) := box19941_23_gram395_run0Rows.map Grid.ofRows
private theorem box19941_23_gram395_run0_eq : (box19941_23_gram394_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1)) = box19941_23_gram395_run0 := by decide +kernel

private theorem box19941_23_gram395_run : box19941_23_gram394_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1) = box19941_23_gram395_run0 :=
  box19941_23_gram395_run0_eq

def box19941_23_gram395 : Tree 12 := .close 3 0xb031b3a443b1
private theorem box19941_23_gram395_checked : box19941_23_gram395.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram394_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram395_run (by decide +kernel)

private def box19941_23_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram394_right.bind (run row19941Orientation.signs 29 0x43ba60b4b671b341612043bab6a7a653a25360526532b34140316520632043ba50b4a5b36052b341a341b041403143baa5b4a1b450b454b1b341))).map Grid.toRows)
private def box19941_23_gram396_run0 : Option (Grid 12) := box19941_23_gram396_run0Rows.map Grid.ofRows
private theorem box19941_23_gram396_run0_eq : (box19941_23_gram394_right.bind (run row19941Orientation.signs 29 0x43ba60b4b671b341612043bab6a7a653a25360526532b34140316520632043ba50b4a5b36052b341a341b041403143baa5b4a1b450b454b1b341)) = box19941_23_gram396_run0 := by decide +kernel

private theorem box19941_23_gram396_run : box19941_23_gram394_right.bind (run row19941Orientation.signs 29 0x43ba60b4b671b341612043bab6a7a653a25360526532b34140316520632043ba50b4a5b36052b341a341b041403143baa5b4a1b450b454b1b341) = box19941_23_gram396_run0 :=
  box19941_23_gram396_run0_eq

private def box19941_23_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram396_run0 0 0 1 11 (132988856544198) false).map Grid.toRows)
private def box19941_23_gram396_left : Option (Grid 12) := box19941_23_gram396_leftRows.map Grid.ofRows
private theorem box19941_23_gram396_left_eq : splitChild? row19941Orientation.signs box19941_23_gram396_run0 0 0 1 11 (132988856544198) false = box19941_23_gram396_left := by decide +kernel

private def box19941_23_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram396_run0 0 0 1 11 (132988856544198) true).map Grid.toRows)
private def box19941_23_gram396_right : Option (Grid 12) := box19941_23_gram396_rightRows.map Grid.ofRows
private theorem box19941_23_gram396_right_eq : splitChild? row19941Orientation.signs box19941_23_gram396_run0 0 0 1 11 (132988856544198) true = box19941_23_gram396_right := by decide +kernel

private def box19941_23_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram396_left.bind (run row19941Orientation.signs 24 0xa36263b0b630a253b632b341b620632043bab6a760b4a5b3b2536052a63250b1b671b051b341b041b731403163206120))).map Grid.toRows)
private def box19941_23_gram397_run0 : Option (Grid 12) := box19941_23_gram397_run0Rows.map Grid.ofRows
private theorem box19941_23_gram397_run0_eq : (box19941_23_gram396_left.bind (run row19941Orientation.signs 24 0xa36263b0b630a253b632b341b620632043bab6a760b4a5b3b2536052a63250b1b671b051b341b041b731403163206120)) = box19941_23_gram397_run0 := by decide +kernel

private theorem box19941_23_gram397_run : box19941_23_gram396_left.bind (run row19941Orientation.signs 24 0xa36263b0b630a253b632b341b620632043bab6a760b4a5b3b2536052a63250b1b671b051b341b041b731403163206120) = box19941_23_gram397_run0 :=
  box19941_23_gram397_run0_eq

def box19941_23_gram397 : Tree 12 := .close 24 0xa36263b0b630a253b632b341b620632043bab6a760b4a5b3b2536052a63250b1b671b051b341b041b731403163206120
private theorem box19941_23_gram397_checked : box19941_23_gram397.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram396_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram397_run (by decide +kernel)

private def box19941_23_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram396_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_23_gram398_run0 : Option (Grid 12) := box19941_23_gram398_run0Rows.map Grid.ofRows
private theorem box19941_23_gram398_run0_eq : (box19941_23_gram396_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_23_gram398_run0 := by decide +kernel

private theorem box19941_23_gram398_run : box19941_23_gram396_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_23_gram398_run0 :=
  box19941_23_gram398_run0_eq

def box19941_23_gram398 : Tree 12 := .close 1 0xb031
private theorem box19941_23_gram398_checked : box19941_23_gram398.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram396_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram398_run (by decide +kernel)

def box19941_23_gram396 : Tree 12 := .split 29 0x43ba60b4b671b341612043bab6a7a653a25360526532b34140316520632043ba50b4a5b36052b341a341b041403143baa5b4a1b450b454b1b341 1 11 (132988856544198) box19941_23_gram397 box19941_23_gram398
private theorem box19941_23_gram396_checked : box19941_23_gram396.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram394_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram396_run box19941_23_gram396_left_eq box19941_23_gram396_right_eq box19941_23_gram397_checked box19941_23_gram398_checked

def box19941_23_gram394 : Tree 12 := .split 5 0xa24343b1b251b051b731 4 11 (48814234817367) box19941_23_gram395 box19941_23_gram396
private theorem box19941_23_gram394_checked : box19941_23_gram394.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram393_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram394_run box19941_23_gram394_left_eq box19941_23_gram394_right_eq box19941_23_gram395_checked box19941_23_gram396_checked

private def box19941_23_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram393_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_23_gram399_run0 : Option (Grid 12) := box19941_23_gram399_run0Rows.map Grid.ofRows
private theorem box19941_23_gram399_run0_eq : (box19941_23_gram393_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_23_gram399_run0 := by decide +kernel

private theorem box19941_23_gram399_run : box19941_23_gram393_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_23_gram399_run0 :=
  box19941_23_gram399_run0_eq

def box19941_23_gram399 : Tree 12 := .close 1 0xb031
private theorem box19941_23_gram399_checked : box19941_23_gram399.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram393_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram399_run (by decide +kernel)

def box19941_23_gram393 : Tree 12 := .split 4 0xb0414231403143b1 1 11 (148846244326313) box19941_23_gram394 box19941_23_gram399
private theorem box19941_23_gram393_checked : box19941_23_gram393.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram392_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram393_run box19941_23_gram393_left_eq box19941_23_gram393_right_eq box19941_23_gram394_checked box19941_23_gram399_checked

private def box19941_23_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram392_right.bind (run row19941Orientation.signs 2 0xb251b153))).map Grid.toRows)
private def box19941_23_gram400_run0 : Option (Grid 12) := box19941_23_gram400_run0Rows.map Grid.ofRows
private theorem box19941_23_gram400_run0_eq : (box19941_23_gram392_right.bind (run row19941Orientation.signs 2 0xb251b153)) = box19941_23_gram400_run0 := by decide +kernel

private theorem box19941_23_gram400_run : box19941_23_gram392_right.bind (run row19941Orientation.signs 2 0xb251b153) = box19941_23_gram400_run0 :=
  box19941_23_gram400_run0_eq

private def box19941_23_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram400_run0 0 0 1 11 (147171948216628) false).map Grid.toRows)
private def box19941_23_gram400_left : Option (Grid 12) := box19941_23_gram400_leftRows.map Grid.ofRows
private theorem box19941_23_gram400_left_eq : splitChild? row19941Orientation.signs box19941_23_gram400_run0 0 0 1 11 (147171948216628) false = box19941_23_gram400_left := by decide +kernel

private def box19941_23_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram400_run0 0 0 1 11 (147171948216628) true).map Grid.toRows)
private def box19941_23_gram400_right : Option (Grid 12) := box19941_23_gram400_rightRows.map Grid.ofRows
private theorem box19941_23_gram400_right_eq : splitChild? row19941Orientation.signs box19941_23_gram400_run0 0 0 1 11 (147171948216628) true = box19941_23_gram400_right := by decide +kernel

private def box19941_23_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram400_left.bind (run row19941Orientation.signs 7 0xa97474baa2b5a5b454b1b051b731))).map Grid.toRows)
private def box19941_23_gram401_run0 : Option (Grid 12) := box19941_23_gram401_run0Rows.map Grid.ofRows
private theorem box19941_23_gram401_run0_eq : (box19941_23_gram400_left.bind (run row19941Orientation.signs 7 0xa97474baa2b5a5b454b1b051b731)) = box19941_23_gram401_run0 := by decide +kernel

private theorem box19941_23_gram401_run : box19941_23_gram400_left.bind (run row19941Orientation.signs 7 0xa97474baa2b5a5b454b1b051b731) = box19941_23_gram401_run0 :=
  box19941_23_gram401_run0_eq

private def box19941_23_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram401_run0 0 0 4 11 (94359057447178) false).map Grid.toRows)
private def box19941_23_gram401_left : Option (Grid 12) := box19941_23_gram401_leftRows.map Grid.ofRows
private theorem box19941_23_gram401_left_eq : splitChild? row19941Orientation.signs box19941_23_gram401_run0 0 0 4 11 (94359057447178) false = box19941_23_gram401_left := by decide +kernel

private def box19941_23_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram401_run0 0 0 4 11 (94359057447178) true).map Grid.toRows)
private def box19941_23_gram401_right : Option (Grid 12) := box19941_23_gram401_rightRows.map Grid.ofRows
private theorem box19941_23_gram401_right_eq : splitChild? row19941Orientation.signs box19941_23_gram401_run0 0 0 4 11 (94359057447178) true = box19941_23_gram401_right := by decide +kernel

private def box19941_23_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram401_left.bind (run row19941Orientation.signs 9 0x90419174978191a487b381b3b341a1b470b4))).map Grid.toRows)
private def box19941_23_gram402_run0 : Option (Grid 12) := box19941_23_gram402_run0Rows.map Grid.ofRows
private theorem box19941_23_gram402_run0_eq : (box19941_23_gram401_left.bind (run row19941Orientation.signs 9 0x90419174978191a487b381b3b341a1b470b4)) = box19941_23_gram402_run0 := by decide +kernel

private theorem box19941_23_gram402_run : box19941_23_gram401_left.bind (run row19941Orientation.signs 9 0x90419174978191a487b381b3b341a1b470b4) = box19941_23_gram402_run0 :=
  box19941_23_gram402_run0_eq

private def box19941_23_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram402_run0 0 0 1 11 (132151708489356) false).map Grid.toRows)
private def box19941_23_gram402_left : Option (Grid 12) := box19941_23_gram402_leftRows.map Grid.ofRows
private theorem box19941_23_gram402_left_eq : splitChild? row19941Orientation.signs box19941_23_gram402_run0 0 0 1 11 (132151708489356) false = box19941_23_gram402_left := by decide +kernel

private def box19941_23_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram402_run0 0 0 1 11 (132151708489356) true).map Grid.toRows)
private def box19941_23_gram402_right : Option (Grid 12) := box19941_23_gram402_rightRows.map Grid.ofRows
private theorem box19941_23_gram402_right_eq : splitChild? row19941Orientation.signs box19941_23_gram402_run0 0 0 1 11 (132151708489356) true = box19941_23_gram402_right := by decide +kernel

private def box19941_23_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram402_left.bind (run row19941Orientation.signs 32 0xa073a043a36263b060b3b632a6326381b62061206094b25390626094907481b361b39062605297819081b3415041b031403164b092b043bab6a7a276917487b3a2b392b372b38073a653b253906260526532978163819081b67193719271b341a3415041b0314031612043ba93b8b974917487b3a5b381b361838073605297814351b341a3415041403174ba43ba87b381b354b143b1b051b341b731))).map Grid.toRows)
private def box19941_23_gram403_run0 : Option (Grid 12) := box19941_23_gram403_run0Rows.map Grid.ofRows
private theorem box19941_23_gram403_run0_eq : (box19941_23_gram402_left.bind (run row19941Orientation.signs 32 0xa073a043a36263b060b3b632a6326381b62061206094b25390626094907481b361b39062605297819081b3415041b031403164b092b043bab6a7a276917487b3a2b392b372b38073a653b253906260526532978163819081b67193719271b341a3415041b0314031612043ba93b8b974917487b3a5b381b361838073605297814351b341a3415041403174ba43ba87b381b354b143b1b051b341b731)) = box19941_23_gram403_run0 := by decide +kernel

private def box19941_23_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram403_run0.bind (run row19941Orientation.signs 32 0xa073a043a36263b060b3b632a6326381b62061206094b25390626094907481b361b39062605297819081b3415041b031403164b092b043bab6a7a276917487b3a2b392b372b38073a653b253906260526532978163819081b6719371))).map Grid.toRows)
private def box19941_23_gram403_run32 : Option (Grid 12) := box19941_23_gram403_run32Rows.map Grid.ofRows
private theorem box19941_23_gram403_run32_eq : (box19941_23_gram403_run0.bind (run row19941Orientation.signs 32 0xa073a043a36263b060b3b632a6326381b62061206094b25390626094907481b361b39062605297819081b3415041b031403164b092b043bab6a7a276917487b3a2b392b372b38073a653b253906260526532978163819081b6719371)) = box19941_23_gram403_run32 := by decide +kernel

private def box19941_23_gram403_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram403_run32.bind (run row19941Orientation.signs 14 0xa073a043a36263b060b3b632a6326381b62061206094b25390626094))).map Grid.toRows)
private def box19941_23_gram403_run64 : Option (Grid 12) := box19941_23_gram403_run64Rows.map Grid.ofRows
private theorem box19941_23_gram403_run64_eq : (box19941_23_gram403_run32.bind (run row19941Orientation.signs 14 0xa073a043a36263b060b3b632a6326381b62061206094b25390626094)) = box19941_23_gram403_run64 := by decide +kernel

private theorem box19941_23_gram403_run : box19941_23_gram402_left.bind (run row19941Orientation.signs 78 0xa073a043a36263b060b3b632a6326381b62061206094b25390626094907481b361b39062605297819081b3415041b031403164b092b043bab6a7a276917487b3a2b392b372b38073a653b253906260526532978163819081b67193719271b341a3415041b0314031612043ba93b8b974917487b3a5b381b361838073605297814351b341a3415041403174ba43ba87b381b354b143b1b051b341b731) = box19941_23_gram403_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0xa073a043a36263b060b3b632a6326381b62061206094b25390626094907481b361b39062605297819081b3415041b031403164b092b043bab6a7a276917487b3a2b392b372b38073a653b253906260526532978163819081b67193719271b341a3415041b0314031612043ba93b8b974917487b3a5b381b361838073605297814351b341a3415041403174ba43ba87b381b354b143b1b051b341b731 box19941_23_gram403_run0_eq (run_from_eq row19941Orientation.signs 32 14 0xa073a043a36263b060b3b632a6326381b62061206094b25390626094907481b361b39062605297819081b3415041b031403164b092b043bab6a7a276917487b3a2b392b372b38073a653b253906260526532978163819081b6719371 box19941_23_gram403_run32_eq (box19941_23_gram403_run64_eq))

def box19941_23_gram403 : Tree 12 := .close 78 0xa073a043a36263b060b3b632a6326381b62061206094b25390626094907481b361b39062605297819081b3415041b031403164b092b043bab6a7a276917487b3a2b392b372b38073a653b253906260526532978163819081b67193719271b341a3415041b0314031612043ba93b8b974917487b3a5b381b361838073605297814351b341a3415041403174ba43ba87b381b354b143b1b051b341b731
private theorem box19941_23_gram403_checked : box19941_23_gram403.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram402_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram403_run (by decide +kernel)

private def box19941_23_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram402_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_23_gram404_run0 : Option (Grid 12) := box19941_23_gram404_run0Rows.map Grid.ofRows
private theorem box19941_23_gram404_run0_eq : (box19941_23_gram402_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_23_gram404_run0 := by decide +kernel

private theorem box19941_23_gram404_run : box19941_23_gram402_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_23_gram404_run0 :=
  box19941_23_gram404_run0_eq

def box19941_23_gram404 : Tree 12 := .close 1 0xb031
private theorem box19941_23_gram404_checked : box19941_23_gram404.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram402_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram404_run (by decide +kernel)

def box19941_23_gram402 : Tree 12 := .split 9 0x90419174978191a487b381b3b341a1b470b4 1 11 (132151708489356) box19941_23_gram403 box19941_23_gram404
private theorem box19941_23_gram402_checked : box19941_23_gram402.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram401_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram402_run box19941_23_gram402_left_eq box19941_23_gram402_right_eq box19941_23_gram403_checked box19941_23_gram404_checked

private def box19941_23_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram401_right.bind (run row19941Orientation.signs 19 0x92b3908193719041917481b3b2539781b34191a4b974a974435174baa1b487b381b354b1b341))).map Grid.toRows)
private def box19941_23_gram405_run0 : Option (Grid 12) := box19941_23_gram405_run0Rows.map Grid.ofRows
private theorem box19941_23_gram405_run0_eq : (box19941_23_gram401_right.bind (run row19941Orientation.signs 19 0x92b3908193719041917481b3b2539781b34191a4b974a974435174baa1b487b381b354b1b341)) = box19941_23_gram405_run0 := by decide +kernel

private theorem box19941_23_gram405_run : box19941_23_gram401_right.bind (run row19941Orientation.signs 19 0x92b3908193719041917481b3b2539781b34191a4b974a974435174baa1b487b381b354b1b341) = box19941_23_gram405_run0 :=
  box19941_23_gram405_run0_eq

private def box19941_23_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram405_run0 0 0 1 11 (132151708489356) false).map Grid.toRows)
private def box19941_23_gram405_left : Option (Grid 12) := box19941_23_gram405_leftRows.map Grid.ofRows
private theorem box19941_23_gram405_left_eq : splitChild? row19941Orientation.signs box19941_23_gram405_run0 0 0 1 11 (132151708489356) false = box19941_23_gram405_left := by decide +kernel

private def box19941_23_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram405_run0 0 0 1 11 (132151708489356) true).map Grid.toRows)
private def box19941_23_gram405_right : Option (Grid 12) := box19941_23_gram405_rightRows.map Grid.ofRows
private theorem box19941_23_gram405_right_eq : splitChild? row19941Orientation.signs box19941_23_gram405_run0 0 0 1 11 (132151708489356) true = box19941_23_gram405_right := by decide +kernel

private def box19941_23_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram405_left.bind (run row19941Orientation.signs 32 0xa263a653a253a372a362536265327291926163b09740724021306120321074bab6a7a296729642962196a9b461b47094a6749174a2b390626152b632653264b1b9819761b74192b0612074ba63b8a3b7b6a764a7a29661b4a674917460b36052b63250b1b69163919781b741b031403164b092b074ba93b8b6a764a7b974a6749174907487b3b253615265329781b741b34164b074ba63b8b6a7a674917487b3a5b164b19781b6714351b7414031612074bab6a7a1b4a67487b3605254b143b142b150b1b051b741b031))).map Grid.toRows)
private def box19941_23_gram406_run0 : Option (Grid 12) := box19941_23_gram406_run0Rows.map Grid.ofRows
private theorem box19941_23_gram406_run0_eq : (box19941_23_gram405_left.bind (run row19941Orientation.signs 32 0xa263a653a253a372a362536265327291926163b09740724021306120321074bab6a7a296729642962196a9b461b47094a6749174a2b390626152b632653264b1b9819761b74192b0612074ba63b8a3b7b6a764a7a29661b4a674917460b36052b63250b1b69163919781b741b031403164b092b074ba93b8b6a764a7b974a6749174907487b3b253615265329781b741b34164b074ba63b8b6a7a674917487b3a5b164b19781b6714351b7414031612074bab6a7a1b4a67487b3605254b143b142b150b1b051b741b031)) = box19941_23_gram406_run0 := by decide +kernel

private def box19941_23_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram406_run0.bind (run row19941Orientation.signs 32 0xa263a653a253a372a362536265327291926163b09740724021306120321074bab6a7a296729642962196a9b461b47094a6749174a2b390626152b632653264b1b9819761b74192b0612074ba63b8a3b7b6a764a7a29661b4a674917460b36052b63250b1b69163919781b741b031403164b092b074ba93b8b6a764a7b974a6749174907487b3b2536152))).map Grid.toRows)
private def box19941_23_gram406_run32 : Option (Grid 12) := box19941_23_gram406_run32Rows.map Grid.ofRows
private theorem box19941_23_gram406_run32_eq : (box19941_23_gram406_run0.bind (run row19941Orientation.signs 32 0xa263a653a253a372a362536265327291926163b09740724021306120321074bab6a7a296729642962196a9b461b47094a6749174a2b390626152b632653264b1b9819761b74192b0612074ba63b8a3b7b6a764a7a29661b4a674917460b36052b63250b1b69163919781b741b031403164b092b074ba93b8b6a764a7b974a6749174907487b3b2536152)) = box19941_23_gram406_run32 := by decide +kernel

private def box19941_23_gram406_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram406_run32.bind (run row19941Orientation.signs 32 0xa263a653a253a372a362536265327291926163b09740724021306120321074bab6a7a296729642962196a9b461b47094a6749174a2b390626152b632653264b1b9819761b74192b06120))).map Grid.toRows)
private def box19941_23_gram406_run64 : Option (Grid 12) := box19941_23_gram406_run64Rows.map Grid.ofRows
private theorem box19941_23_gram406_run64_eq : (box19941_23_gram406_run32.bind (run row19941Orientation.signs 32 0xa263a653a253a372a362536265327291926163b09740724021306120321074bab6a7a296729642962196a9b461b47094a6749174a2b390626152b632653264b1b9819761b74192b06120)) = box19941_23_gram406_run64 := by decide +kernel

private def box19941_23_gram406_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram406_run64.bind (run row19941Orientation.signs 5 0xa263a653a253a372a362))).map Grid.toRows)
private def box19941_23_gram406_run96 : Option (Grid 12) := box19941_23_gram406_run96Rows.map Grid.ofRows
private theorem box19941_23_gram406_run96_eq : (box19941_23_gram406_run64.bind (run row19941Orientation.signs 5 0xa263a653a253a372a362)) = box19941_23_gram406_run96 := by decide +kernel

private theorem box19941_23_gram406_run : box19941_23_gram405_left.bind (run row19941Orientation.signs 101 0xa263a653a253a372a362536265327291926163b09740724021306120321074bab6a7a296729642962196a9b461b47094a6749174a2b390626152b632653264b1b9819761b74192b0612074ba63b8a3b7b6a764a7a29661b4a674917460b36052b63250b1b69163919781b741b031403164b092b074ba93b8b6a764a7b974a6749174907487b3b253615265329781b741b34164b074ba63b8b6a7a674917487b3a5b164b19781b6714351b7414031612074bab6a7a1b4a67487b3605254b143b142b150b1b051b741b031) = box19941_23_gram406_run96 :=
  run_from_eq row19941Orientation.signs 32 69 0xa263a653a253a372a362536265327291926163b09740724021306120321074bab6a7a296729642962196a9b461b47094a6749174a2b390626152b632653264b1b9819761b74192b0612074ba63b8a3b7b6a764a7a29661b4a674917460b36052b63250b1b69163919781b741b031403164b092b074ba93b8b6a764a7b974a6749174907487b3b253615265329781b741b34164b074ba63b8b6a7a674917487b3a5b164b19781b6714351b7414031612074bab6a7a1b4a67487b3605254b143b142b150b1b051b741b031 box19941_23_gram406_run0_eq (run_from_eq row19941Orientation.signs 32 37 0xa263a653a253a372a362536265327291926163b09740724021306120321074bab6a7a296729642962196a9b461b47094a6749174a2b390626152b632653264b1b9819761b74192b0612074ba63b8a3b7b6a764a7a29661b4a674917460b36052b63250b1b69163919781b741b031403164b092b074ba93b8b6a764a7b974a6749174907487b3b2536152 box19941_23_gram406_run32_eq (run_from_eq row19941Orientation.signs 32 5 0xa263a653a253a372a362536265327291926163b09740724021306120321074bab6a7a296729642962196a9b461b47094a6749174a2b390626152b632653264b1b9819761b74192b06120 box19941_23_gram406_run64_eq (box19941_23_gram406_run96_eq)))

def box19941_23_gram406 : Tree 12 := .close 101 0xa263a653a253a372a362536265327291926163b09740724021306120321074bab6a7a296729642962196a9b461b47094a6749174a2b390626152b632653264b1b9819761b74192b0612074ba63b8a3b7b6a764a7a29661b4a674917460b36052b63250b1b69163919781b741b031403164b092b074ba93b8b6a764a7b974a6749174907487b3b253615265329781b741b34164b074ba63b8b6a7a674917487b3a5b164b19781b6714351b7414031612074bab6a7a1b4a67487b3605254b143b142b150b1b051b741b031
private theorem box19941_23_gram406_checked : box19941_23_gram406.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram405_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram406_run (by decide +kernel)

private def box19941_23_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram405_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_23_gram407_run0 : Option (Grid 12) := box19941_23_gram407_run0Rows.map Grid.ofRows
private theorem box19941_23_gram407_run0_eq : (box19941_23_gram405_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_23_gram407_run0 := by decide +kernel

private theorem box19941_23_gram407_run : box19941_23_gram405_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_23_gram407_run0 :=
  box19941_23_gram407_run0_eq

def box19941_23_gram407 : Tree 12 := .close 1 0xb031
private theorem box19941_23_gram407_checked : box19941_23_gram407.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram405_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram407_run (by decide +kernel)

def box19941_23_gram405 : Tree 12 := .split 19 0x92b3908193719041917481b3b2539781b34191a4b974a974435174baa1b487b381b354b1b341 1 11 (132151708489356) box19941_23_gram406 box19941_23_gram407
private theorem box19941_23_gram405_checked : box19941_23_gram405.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram401_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram405_run box19941_23_gram405_left_eq box19941_23_gram405_right_eq box19941_23_gram406_checked box19941_23_gram407_checked

def box19941_23_gram401 : Tree 12 := .split 7 0xa97474baa2b5a5b454b1b051b731 4 11 (94359057447178) box19941_23_gram402 box19941_23_gram405
private theorem box19941_23_gram401_checked : box19941_23_gram401.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram400_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram401_run box19941_23_gram401_left_eq box19941_23_gram401_right_eq box19941_23_gram402_checked box19941_23_gram405_checked

private def box19941_23_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram400_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_23_gram408_run0 : Option (Grid 12) := box19941_23_gram408_run0Rows.map Grid.ofRows
private theorem box19941_23_gram408_run0_eq : (box19941_23_gram400_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_23_gram408_run0 := by decide +kernel

private theorem box19941_23_gram408_run : box19941_23_gram400_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_23_gram408_run0 :=
  box19941_23_gram408_run0_eq

def box19941_23_gram408 : Tree 12 := .close 1 0xb031
private theorem box19941_23_gram408_checked : box19941_23_gram408.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram400_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram408_run (by decide +kernel)

def box19941_23_gram400 : Tree 12 := .split 2 0xb251b153 1 11 (147171948216628) box19941_23_gram401 box19941_23_gram408
private theorem box19941_23_gram400_checked : box19941_23_gram400.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram392_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram400_run box19941_23_gram400_left_eq box19941_23_gram400_right_eq box19941_23_gram401_checked box19941_23_gram408_checked

def box19941_23_gram392 : Tree 12 := .split 0 0x0 4 11 (71586646132273) box19941_23_gram393 box19941_23_gram400
private theorem box19941_23_gram392_checked : box19941_23_gram392.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram391_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram392_run box19941_23_gram392_left_eq box19941_23_gram392_right_eq box19941_23_gram393_checked box19941_23_gram400_checked

private def box19941_23_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram391_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_23_gram409_run0 : Option (Grid 12) := box19941_23_gram409_run0Rows.map Grid.ofRows
private theorem box19941_23_gram409_run0_eq : (box19941_23_gram391_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_23_gram409_run0 := by decide +kernel

private theorem box19941_23_gram409_run : box19941_23_gram391_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_23_gram409_run0 :=
  box19941_23_gram409_run0_eq

private def box19941_23_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram409_run0 0 0 1 11 (162676291391895) false).map Grid.toRows)
private def box19941_23_gram409_left : Option (Grid 12) := box19941_23_gram409_leftRows.map Grid.ofRows
private theorem box19941_23_gram409_left_eq : splitChild? row19941Orientation.signs box19941_23_gram409_run0 0 0 1 11 (162676291391895) false = box19941_23_gram409_left := by decide +kernel

private def box19941_23_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram409_run0 0 0 1 11 (162676291391895) true).map Grid.toRows)
private def box19941_23_gram409_right : Option (Grid 12) := box19941_23_gram409_rightRows.map Grid.ofRows
private theorem box19941_23_gram409_right_eq : splitChild? row19941Orientation.signs box19941_23_gram409_run0 0 0 1 11 (162676291391895) true = box19941_23_gram409_right := by decide +kernel

private def box19941_23_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram409_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_23_gram410_run0 : Option (Grid 12) := box19941_23_gram410_run0Rows.map Grid.ofRows
private theorem box19941_23_gram410_run0_eq : (box19941_23_gram409_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_23_gram410_run0 := by decide +kernel

private theorem box19941_23_gram410_run : box19941_23_gram409_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_23_gram410_run0 :=
  box19941_23_gram410_run0_eq

private def box19941_23_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram410_run0 0 0 4 11 (71586646132273) false).map Grid.toRows)
private def box19941_23_gram410_left : Option (Grid 12) := box19941_23_gram410_leftRows.map Grid.ofRows
private theorem box19941_23_gram410_left_eq : splitChild? row19941Orientation.signs box19941_23_gram410_run0 0 0 4 11 (71586646132273) false = box19941_23_gram410_left := by decide +kernel

private def box19941_23_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram410_run0 0 0 4 11 (71586646132273) true).map Grid.toRows)
private def box19941_23_gram410_right : Option (Grid 12) := box19941_23_gram410_rightRows.map Grid.ofRows
private theorem box19941_23_gram410_right_eq : splitChild? row19941Orientation.signs box19941_23_gram410_run0 0 0 4 11 (71586646132273) true = box19941_23_gram410_right := by decide +kernel

private def box19941_23_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram410_left.bind (run row19941Orientation.signs 32 0x536263525341632054ba43ba65a7b4a5b354a5b3a65360526532a35150416520632075ba54bab754a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_23_gram411_run0 : Option (Grid 12) := box19941_23_gram411_run0Rows.map Grid.ofRows
private theorem box19941_23_gram411_run0_eq : (box19941_23_gram410_left.bind (run row19941Orientation.signs 32 0x536263525341632054ba43ba65a7b4a5b354a5b3a65360526532a35150416520632075ba54bab754a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1)) = box19941_23_gram411_run0 := by decide +kernel

private def box19941_23_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram411_run0.bind (run row19941Orientation.signs 10 0x536263525341632054ba43ba65a7b4a5b354a5b3))).map Grid.toRows)
private def box19941_23_gram411_run32 : Option (Grid 12) := box19941_23_gram411_run32Rows.map Grid.ofRows
private theorem box19941_23_gram411_run32_eq : (box19941_23_gram411_run0.bind (run row19941Orientation.signs 10 0x536263525341632054ba43ba65a7b4a5b354a5b3)) = box19941_23_gram411_run32 := by decide +kernel

private theorem box19941_23_gram411_run : box19941_23_gram410_left.bind (run row19941Orientation.signs 42 0x536263525341632054ba43ba65a7b4a5b354a5b3a65360526532a35150416520632075ba54bab754a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1) = box19941_23_gram411_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x536263525341632054ba43ba65a7b4a5b354a5b3a65360526532a35150416520632075ba54bab754a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1 box19941_23_gram411_run0_eq (box19941_23_gram411_run32_eq)

def box19941_23_gram411 : Tree 12 := .close 42 0x536263525341632054ba43ba65a7b4a5b354a5b3a65360526532a35150416520632075ba54bab754a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1
private theorem box19941_23_gram411_checked : box19941_23_gram411.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram410_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram411_run (by decide +kernel)

private def box19941_23_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram410_right.bind (run row19941Orientation.signs 4 0x4351a2b5a5b454b1))).map Grid.toRows)
private def box19941_23_gram412_run0 : Option (Grid 12) := box19941_23_gram412_run0Rows.map Grid.ofRows
private theorem box19941_23_gram412_run0_eq : (box19941_23_gram410_right.bind (run row19941Orientation.signs 4 0x4351a2b5a5b454b1)) = box19941_23_gram412_run0 := by decide +kernel

private theorem box19941_23_gram412_run : box19941_23_gram410_right.bind (run row19941Orientation.signs 4 0x4351a2b5a5b454b1) = box19941_23_gram412_run0 :=
  box19941_23_gram412_run0_eq

private def box19941_23_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram412_run0 0 0 3 11 (-53152670536211) false).map Grid.toRows)
private def box19941_23_gram412_left : Option (Grid 12) := box19941_23_gram412_leftRows.map Grid.ofRows
private theorem box19941_23_gram412_left_eq : splitChild? row19941Orientation.signs box19941_23_gram412_run0 0 0 3 11 (-53152670536211) false = box19941_23_gram412_left := by decide +kernel

private def box19941_23_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram412_run0 0 0 3 11 (-53152670536211) true).map Grid.toRows)
private def box19941_23_gram412_right : Option (Grid 12) := box19941_23_gram412_rightRows.map Grid.ofRows
private theorem box19941_23_gram412_right_eq : splitChild? row19941Orientation.signs box19941_23_gram412_run0 0 0 3 11 (-53152670536211) true = box19941_23_gram412_right := by decide +kernel

private def box19941_23_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram412_left.bind (run row19941Orientation.signs 3 0x43ba81b3b253))).map Grid.toRows)
private def box19941_23_gram413_run0 : Option (Grid 12) := box19941_23_gram413_run0Rows.map Grid.ofRows
private theorem box19941_23_gram413_run0_eq : (box19941_23_gram412_left.bind (run row19941Orientation.signs 3 0x43ba81b3b253)) = box19941_23_gram413_run0 := by decide +kernel

private theorem box19941_23_gram413_run : box19941_23_gram412_left.bind (run row19941Orientation.signs 3 0x43ba81b3b253) = box19941_23_gram413_run0 :=
  box19941_23_gram413_run0_eq

private def box19941_23_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram413_run0 0 0 1 11 (139903880076989) false).map Grid.toRows)
private def box19941_23_gram413_left : Option (Grid 12) := box19941_23_gram413_leftRows.map Grid.ofRows
private theorem box19941_23_gram413_left_eq : splitChild? row19941Orientation.signs box19941_23_gram413_run0 0 0 1 11 (139903880076989) false = box19941_23_gram413_left := by decide +kernel

private def box19941_23_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram413_run0 0 0 1 11 (139903880076989) true).map Grid.toRows)
private def box19941_23_gram413_right : Option (Grid 12) := box19941_23_gram413_rightRows.map Grid.ofRows
private theorem box19941_23_gram413_right_eq : splitChild? row19941Orientation.signs box19941_23_gram413_run0 0 0 1 11 (139903880076989) true = box19941_23_gram413_right := by decide +kernel

private def box19941_23_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram413_left.bind (run row19941Orientation.signs 19 0x75b470b474bab730b754403174a5a5b3748370814351754184b0a5b4a35487b354b1b051b731))).map Grid.toRows)
private def box19941_23_gram414_run0 : Option (Grid 12) := box19941_23_gram414_run0Rows.map Grid.ofRows
private theorem box19941_23_gram414_run0_eq : (box19941_23_gram413_left.bind (run row19941Orientation.signs 19 0x75b470b474bab730b754403174a5a5b3748370814351754184b0a5b4a35487b354b1b051b731)) = box19941_23_gram414_run0 := by decide +kernel

private theorem box19941_23_gram414_run : box19941_23_gram413_left.bind (run row19941Orientation.signs 19 0x75b470b474bab730b754403174a5a5b3748370814351754184b0a5b4a35487b354b1b051b731) = box19941_23_gram414_run0 :=
  box19941_23_gram414_run0_eq

private def box19941_23_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram414_run0 0 0 4 11 (94359057447178) false).map Grid.toRows)
private def box19941_23_gram414_left : Option (Grid 12) := box19941_23_gram414_leftRows.map Grid.ofRows
private theorem box19941_23_gram414_left_eq : splitChild? row19941Orientation.signs box19941_23_gram414_run0 0 0 4 11 (94359057447178) false = box19941_23_gram414_left := by decide +kernel

private def box19941_23_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram414_run0 0 0 4 11 (94359057447178) true).map Grid.toRows)
private def box19941_23_gram414_right : Option (Grid 12) := box19941_23_gram414_rightRows.map Grid.ofRows
private theorem box19941_23_gram414_right_eq : splitChild? row19941Orientation.signs box19941_23_gram414_run0 0 0 4 11 (94359057447178) true = box19941_23_gram414_right := by decide +kernel

private def box19941_23_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram414_left.bind (run row19941Orientation.signs 32 0x53626320321065a775b4a5b321535362605274ba65a775b4a5b3a6536532a351b730632074baa5b3605265326571a341b04150414031b7306320612070b460524351b0415041403143b0b73074ba43baa1b470b4b75454b1))).map Grid.toRows)
private def box19941_23_gram415_run0 : Option (Grid 12) := box19941_23_gram415_run0Rows.map Grid.ofRows
private theorem box19941_23_gram415_run0_eq : (box19941_23_gram414_left.bind (run row19941Orientation.signs 32 0x53626320321065a775b4a5b321535362605274ba65a775b4a5b3a6536532a351b730632074baa5b3605265326571a341b04150414031b7306320612070b460524351b0415041403143b0b73074ba43baa1b470b4b75454b1)) = box19941_23_gram415_run0 := by decide +kernel

private def box19941_23_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram415_run0.bind (run row19941Orientation.signs 12 0x53626320321065a775b4a5b321535362605274ba65a775b4))).map Grid.toRows)
private def box19941_23_gram415_run32 : Option (Grid 12) := box19941_23_gram415_run32Rows.map Grid.ofRows
private theorem box19941_23_gram415_run32_eq : (box19941_23_gram415_run0.bind (run row19941Orientation.signs 12 0x53626320321065a775b4a5b321535362605274ba65a775b4)) = box19941_23_gram415_run32 := by decide +kernel

private theorem box19941_23_gram415_run : box19941_23_gram414_left.bind (run row19941Orientation.signs 44 0x53626320321065a775b4a5b321535362605274ba65a775b4a5b3a6536532a351b730632074baa5b3605265326571a341b04150414031b7306320612070b460524351b0415041403143b0b73074ba43baa1b470b4b75454b1) = box19941_23_gram415_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x53626320321065a775b4a5b321535362605274ba65a775b4a5b3a6536532a351b730632074baa5b3605265326571a341b04150414031b7306320612070b460524351b0415041403143b0b73074ba43baa1b470b4b75454b1 box19941_23_gram415_run0_eq (box19941_23_gram415_run32_eq)

def box19941_23_gram415 : Tree 12 := .close 44 0x53626320321065a775b4a5b321535362605274ba65a775b4a5b3a6536532a351b730632074baa5b3605265326571a341b04150414031b7306320612070b460524351b0415041403143b0b73074ba43baa1b470b4b75454b1
private theorem box19941_23_gram415_checked : box19941_23_gram415.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram414_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram415_run (by decide +kernel)

private def box19941_23_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram414_right.bind (run row19941Orientation.signs 32 0x63b8b6a7a296b632a6326391b671a296a37575b49174a5b3a2b39783a653615361526532639174ba93b8a37575b4b974917497836153615265326391b74192b074ba93b8b974917487b3a5b397836153615265326391b74174ba93b8b9749174907487b39783b74174ba93b8a37575b4b97487b3a5b3b74174ba9062b74174ba92b19081b741904174ba91749783b74174ba93b891a4b974a974a35487b3a5b3b74174baa051b74174ba43baa9b4a1b4a35454b1b730))).map Grid.toRows)
private def box19941_23_gram416_run0 : Option (Grid 12) := box19941_23_gram416_run0Rows.map Grid.ofRows
private theorem box19941_23_gram416_run0_eq : (box19941_23_gram414_right.bind (run row19941Orientation.signs 32 0x63b8b6a7a296b632a6326391b671a296a37575b49174a5b3a2b39783a653615361526532639174ba93b8a37575b4b974917497836153615265326391b74192b074ba93b8b974917487b3a5b397836153615265326391b74174ba93b8b9749174907487b39783b74174ba93b8a37575b4b97487b3a5b3b74174ba9062b74174ba92b19081b741904174ba91749783b74174ba93b891a4b974a974a35487b3a5b3b74174baa051b74174ba43baa9b4a1b4a35454b1b730)) = box19941_23_gram416_run0 := by decide +kernel

private def box19941_23_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram416_run0.bind (run row19941Orientation.signs 32 0x63b8b6a7a296b632a6326391b671a296a37575b49174a5b3a2b39783a653615361526532639174ba93b8a37575b4b974917497836153615265326391b74192b074ba93b8b974917487b3a5b397836153615265326391b74174ba93b8b9749174907487b39783b74174ba93b8a37575b4b97487b3a5b3))).map Grid.toRows)
private def box19941_23_gram416_run32 : Option (Grid 12) := box19941_23_gram416_run32Rows.map Grid.ofRows
private theorem box19941_23_gram416_run32_eq : (box19941_23_gram416_run0.bind (run row19941Orientation.signs 32 0x63b8b6a7a296b632a6326391b671a296a37575b49174a5b3a2b39783a653615361526532639174ba93b8a37575b4b974917497836153615265326391b74192b074ba93b8b974917487b3a5b397836153615265326391b74174ba93b8b9749174907487b39783b74174ba93b8a37575b4b97487b3a5b3)) = box19941_23_gram416_run32 := by decide +kernel

private def box19941_23_gram416_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram416_run32.bind (run row19941Orientation.signs 27 0x63b8b6a7a296b632a6326391b671a296a37575b49174a5b3a2b39783a653615361526532639174ba93b8a37575b4b974917497836153))).map Grid.toRows)
private def box19941_23_gram416_run64 : Option (Grid 12) := box19941_23_gram416_run64Rows.map Grid.ofRows
private theorem box19941_23_gram416_run64_eq : (box19941_23_gram416_run32.bind (run row19941Orientation.signs 27 0x63b8b6a7a296b632a6326391b671a296a37575b49174a5b3a2b39783a653615361526532639174ba93b8a37575b4b974917497836153)) = box19941_23_gram416_run64 := by decide +kernel

private theorem box19941_23_gram416_run : box19941_23_gram414_right.bind (run row19941Orientation.signs 91 0x63b8b6a7a296b632a6326391b671a296a37575b49174a5b3a2b39783a653615361526532639174ba93b8a37575b4b974917497836153615265326391b74192b074ba93b8b974917487b3a5b397836153615265326391b74174ba93b8b9749174907487b39783b74174ba93b8a37575b4b97487b3a5b3b74174ba9062b74174ba92b19081b741904174ba91749783b74174ba93b891a4b974a974a35487b3a5b3b74174baa051b74174ba43baa9b4a1b4a35454b1b730) = box19941_23_gram416_run64 :=
  run_from_eq row19941Orientation.signs 32 59 0x63b8b6a7a296b632a6326391b671a296a37575b49174a5b3a2b39783a653615361526532639174ba93b8a37575b4b974917497836153615265326391b74192b074ba93b8b974917487b3a5b397836153615265326391b74174ba93b8b9749174907487b39783b74174ba93b8a37575b4b97487b3a5b3b74174ba9062b74174ba92b19081b741904174ba91749783b74174ba93b891a4b974a974a35487b3a5b3b74174baa051b74174ba43baa9b4a1b4a35454b1b730 box19941_23_gram416_run0_eq (run_from_eq row19941Orientation.signs 32 27 0x63b8b6a7a296b632a6326391b671a296a37575b49174a5b3a2b39783a653615361526532639174ba93b8a37575b4b974917497836153615265326391b74192b074ba93b8b974917487b3a5b397836153615265326391b74174ba93b8b9749174907487b39783b74174ba93b8a37575b4b97487b3a5b3 box19941_23_gram416_run32_eq (box19941_23_gram416_run64_eq))

private def box19941_23_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram416_run64 0 0 3 11 (-66708094053086) false).map Grid.toRows)
private def box19941_23_gram416_left : Option (Grid 12) := box19941_23_gram416_leftRows.map Grid.ofRows
private theorem box19941_23_gram416_left_eq : splitChild? row19941Orientation.signs box19941_23_gram416_run64 0 0 3 11 (-66708094053086) false = box19941_23_gram416_left := by decide +kernel

private def box19941_23_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram416_run64 0 0 3 11 (-66708094053086) true).map Grid.toRows)
private def box19941_23_gram416_right : Option (Grid 12) := box19941_23_gram416_rightRows.map Grid.ofRows
private theorem box19941_23_gram416_right_eq : splitChild? row19941Orientation.signs box19941_23_gram416_run64 0 0 3 11 (-66708094053086) true = box19941_23_gram416_right := by decide +kernel

private def box19941_23_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram416_left.bind (run row19941Orientation.signs 7 0xb0a3a073706363b2a362b63263b0))).map Grid.toRows)
private def box19941_23_gram417_run0 : Option (Grid 12) := box19941_23_gram417_run0Rows.map Grid.ofRows
private theorem box19941_23_gram417_run0_eq : (box19941_23_gram416_left.bind (run row19941Orientation.signs 7 0xb0a3a073706363b2a362b63263b0)) = box19941_23_gram417_run0 := by decide +kernel

private theorem box19941_23_gram417_run : box19941_23_gram416_left.bind (run row19941Orientation.signs 7 0xb0a3a073706363b2a362b63263b0) = box19941_23_gram417_run0 :=
  box19941_23_gram417_run0_eq

def box19941_23_gram417 : Tree 12 := .close 7 0xb0a3a073706363b2a362b63263b0
private theorem box19941_23_gram417_checked : box19941_23_gram417.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram416_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram417_run (by decide +kernel)

private def box19941_23_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram416_right.bind (run row19941Orientation.signs 5 0xb683b65363b2653263b0))).map Grid.toRows)
private def box19941_23_gram418_run0 : Option (Grid 12) := box19941_23_gram418_run0Rows.map Grid.ofRows
private theorem box19941_23_gram418_run0_eq : (box19941_23_gram416_right.bind (run row19941Orientation.signs 5 0xb683b65363b2653263b0)) = box19941_23_gram418_run0 := by decide +kernel

private theorem box19941_23_gram418_run : box19941_23_gram416_right.bind (run row19941Orientation.signs 5 0xb683b65363b2653263b0) = box19941_23_gram418_run0 :=
  box19941_23_gram418_run0_eq

def box19941_23_gram418 : Tree 12 := .close 5 0xb683b65363b2653263b0
private theorem box19941_23_gram418_checked : box19941_23_gram418.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram416_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram418_run (by decide +kernel)

def box19941_23_gram416 : Tree 12 := .split 91 0x63b8b6a7a296b632a6326391b671a296a37575b49174a5b3a2b39783a653615361526532639174ba93b8a37575b4b974917497836153615265326391b74192b074ba93b8b974917487b3a5b397836153615265326391b74174ba93b8b9749174907487b39783b74174ba93b8a37575b4b97487b3a5b3b74174ba9062b74174ba92b19081b741904174ba91749783b74174ba93b891a4b974a974a35487b3a5b3b74174baa051b74174ba43baa9b4a1b4a35454b1b730 3 11 (-66708094053086) box19941_23_gram417 box19941_23_gram418
private theorem box19941_23_gram416_checked : box19941_23_gram416.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram414_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram416_run box19941_23_gram416_left_eq box19941_23_gram416_right_eq box19941_23_gram417_checked box19941_23_gram418_checked

def box19941_23_gram414 : Tree 12 := .split 19 0x75b470b474bab730b754403174a5a5b3748370814351754184b0a5b4a35487b354b1b051b731 4 11 (94359057447178) box19941_23_gram415 box19941_23_gram416
private theorem box19941_23_gram414_checked : box19941_23_gram414.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram413_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram414_run box19941_23_gram414_left_eq box19941_23_gram414_right_eq box19941_23_gram415_checked box19941_23_gram416_checked

private def box19941_23_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram413_right.bind (run row19941Orientation.signs 32 0xa3b5a365a563a653653263b8a354a5b3b6326381b671b730a354b253615265326381b081708161526532638161836152653263814351b34143ba81b354b1b051b341))).map Grid.toRows)
private def box19941_23_gram419_run0 : Option (Grid 12) := box19941_23_gram419_run0Rows.map Grid.ofRows
private theorem box19941_23_gram419_run0_eq : (box19941_23_gram413_right.bind (run row19941Orientation.signs 32 0xa3b5a365a563a653653263b8a354a5b3b6326381b671b730a354b253615265326381b081708161526532638161836152653263814351b34143ba81b354b1b051b341)) = box19941_23_gram419_run0 := by decide +kernel

private def box19941_23_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram419_run0.bind (run row19941Orientation.signs 1 0xa3b5))).map Grid.toRows)
private def box19941_23_gram419_run32 : Option (Grid 12) := box19941_23_gram419_run32Rows.map Grid.ofRows
private theorem box19941_23_gram419_run32_eq : (box19941_23_gram419_run0.bind (run row19941Orientation.signs 1 0xa3b5)) = box19941_23_gram419_run32 := by decide +kernel

private theorem box19941_23_gram419_run : box19941_23_gram413_right.bind (run row19941Orientation.signs 33 0xa3b5a365a563a653653263b8a354a5b3b6326381b671b730a354b253615265326381b081708161526532638161836152653263814351b34143ba81b354b1b051b341) = box19941_23_gram419_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xa3b5a365a563a653653263b8a354a5b3b6326381b671b730a354b253615265326381b081708161526532638161836152653263814351b34143ba81b354b1b051b341 box19941_23_gram419_run0_eq (box19941_23_gram419_run32_eq)

def box19941_23_gram419 : Tree 12 := .close 33 0xa3b5a365a563a653653263b8a354a5b3b6326381b671b730a354b253615265326381b081708161526532638161836152653263814351b34143ba81b354b1b051b341
private theorem box19941_23_gram419_checked : box19941_23_gram419.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram413_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram419_run (by decide +kernel)

def box19941_23_gram413 : Tree 12 := .split 3 0x43ba81b3b253 1 11 (139903880076989) box19941_23_gram414 box19941_23_gram419
private theorem box19941_23_gram413_checked : box19941_23_gram413.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram412_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram413_run box19941_23_gram413_left_eq box19941_23_gram413_right_eq box19941_23_gram414_checked box19941_23_gram419_checked

private def box19941_23_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram412_right.bind (run row19941Orientation.signs 13 0x653163b06130632063b260b26032b671b72132b0b683b083b253))).map Grid.toRows)
private def box19941_23_gram420_run0 : Option (Grid 12) := box19941_23_gram420_run0Rows.map Grid.ofRows
private theorem box19941_23_gram420_run0_eq : (box19941_23_gram412_right.bind (run row19941Orientation.signs 13 0x653163b06130632063b260b26032b671b72132b0b683b083b253)) = box19941_23_gram420_run0 := by decide +kernel

private theorem box19941_23_gram420_run : box19941_23_gram412_right.bind (run row19941Orientation.signs 13 0x653163b06130632063b260b26032b671b72132b0b683b083b253) = box19941_23_gram420_run0 :=
  box19941_23_gram420_run0_eq

def box19941_23_gram420 : Tree 12 := .close 13 0x653163b06130632063b260b26032b671b72132b0b683b083b253
private theorem box19941_23_gram420_checked : box19941_23_gram420.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram412_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram420_run (by decide +kernel)

def box19941_23_gram412 : Tree 12 := .split 4 0x4351a2b5a5b454b1 3 11 (-53152670536211) box19941_23_gram413 box19941_23_gram420
private theorem box19941_23_gram412_checked : box19941_23_gram412.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram410_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram412_run box19941_23_gram412_left_eq box19941_23_gram412_right_eq box19941_23_gram413_checked box19941_23_gram420_checked

def box19941_23_gram410 : Tree 12 := .split 1 0xb051 4 11 (71586646132273) box19941_23_gram411 box19941_23_gram412
private theorem box19941_23_gram410_checked : box19941_23_gram410.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram409_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram410_run box19941_23_gram410_left_eq box19941_23_gram410_right_eq box19941_23_gram411_checked box19941_23_gram412_checked

private def box19941_23_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram409_right.bind (run row19941Orientation.signs 25 0x60b3b683607363b260b2b65260526532b68163817081b130b31050b46183b253615265326381b08181b354b1b451b351b051))).map Grid.toRows)
private def box19941_23_gram421_run0 : Option (Grid 12) := box19941_23_gram421_run0Rows.map Grid.ofRows
private theorem box19941_23_gram421_run0_eq : (box19941_23_gram409_right.bind (run row19941Orientation.signs 25 0x60b3b683607363b260b2b65260526532b68163817081b130b31050b46183b253615265326381b08181b354b1b451b351b051)) = box19941_23_gram421_run0 := by decide +kernel

private theorem box19941_23_gram421_run : box19941_23_gram409_right.bind (run row19941Orientation.signs 25 0x60b3b683607363b260b2b65260526532b68163817081b130b31050b46183b253615265326381b08181b354b1b451b351b051) = box19941_23_gram421_run0 :=
  box19941_23_gram421_run0_eq

def box19941_23_gram421 : Tree 12 := .close 25 0x60b3b683607363b260b2b65260526532b68163817081b130b31050b46183b253615265326381b08181b354b1b451b351b051
private theorem box19941_23_gram421_checked : box19941_23_gram421.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram409_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram421_run (by decide +kernel)

def box19941_23_gram409 : Tree 12 := .split 2 0xb083b253 1 11 (162676291391895) box19941_23_gram410 box19941_23_gram421
private theorem box19941_23_gram409_checked : box19941_23_gram409.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram391_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram409_run box19941_23_gram409_left_eq box19941_23_gram409_right_eq box19941_23_gram410_checked box19941_23_gram421_checked

def box19941_23_gram391 : Tree 12 := .split 0 0x0 3 11 (-80263517569960) box19941_23_gram392 box19941_23_gram409
theorem box19941_23_gram391_checked : box19941_23_gram391.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram390_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram391_run box19941_23_gram391_left_eq box19941_23_gram391_right_eq box19941_23_gram392_checked box19941_23_gram409_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
