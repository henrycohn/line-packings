module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram2669_run : box27686_27_gram2668_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2668_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2668_left

private def box27686_27_gram2669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2668_left 0 0 1 7 (-52355199739324) false).map Grid.toRows)
private def box27686_27_gram2669_left : Option (Grid 12) := box27686_27_gram2669_leftRows.map Grid.ofRows
private theorem box27686_27_gram2669_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2668_left 0 0 1 7 (-52355199739324) false = box27686_27_gram2669_left := by decide +kernel

private def box27686_27_gram2669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2668_left 0 0 1 7 (-52355199739324) true).map Grid.toRows)
private def box27686_27_gram2669_right : Option (Grid 12) := box27686_27_gram2669_rightRows.map Grid.ofRows
private theorem box27686_27_gram2669_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2668_left 0 0 1 7 (-52355199739324) true = box27686_27_gram2669_right := by decide +kernel

private def box27686_27_gram2670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2669_left.bind (run row27686Orientation.signs 3 0x71a881a78731))).map Grid.toRows)
private def box27686_27_gram2670_run0 : Option (Grid 12) := box27686_27_gram2670_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2670_run0_eq : (box27686_27_gram2669_left.bind (run row27686Orientation.signs 3 0x71a881a78731)) = box27686_27_gram2670_run0 := by decide +kernel

private theorem box27686_27_gram2670_run : box27686_27_gram2669_left.bind (run row27686Orientation.signs 3 0x71a881a78731) = box27686_27_gram2670_run0 :=
  box27686_27_gram2670_run0_eq

def box27686_27_gram2670 : Tree 12 := .close 3 0x71a881a78731
private theorem box27686_27_gram2670_checked : box27686_27_gram2670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2669_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2670_run (by decide +kernel)

private def box27686_27_gram2671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2669_right.bind (run row27686Orientation.signs 4 0x914387a143718731))).map Grid.toRows)
private def box27686_27_gram2671_run0 : Option (Grid 12) := box27686_27_gram2671_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2671_run0_eq : (box27686_27_gram2669_right.bind (run row27686Orientation.signs 4 0x914387a143718731)) = box27686_27_gram2671_run0 := by decide +kernel

private theorem box27686_27_gram2671_run : box27686_27_gram2669_right.bind (run row27686Orientation.signs 4 0x914387a143718731) = box27686_27_gram2671_run0 :=
  box27686_27_gram2671_run0_eq

private def box27686_27_gram2671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2671_run0 0 0 3 7 (138299053264921) false).map Grid.toRows)
private def box27686_27_gram2671_left : Option (Grid 12) := box27686_27_gram2671_leftRows.map Grid.ofRows
private theorem box27686_27_gram2671_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2671_run0 0 0 3 7 (138299053264921) false = box27686_27_gram2671_left := by decide +kernel

private def box27686_27_gram2671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2671_run0 0 0 3 7 (138299053264921) true).map Grid.toRows)
private def box27686_27_gram2671_right : Option (Grid 12) := box27686_27_gram2671_rightRows.map Grid.ofRows
private theorem box27686_27_gram2671_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2671_run0 0 0 3 7 (138299053264921) true = box27686_27_gram2671_right := by decide +kernel

private def box27686_27_gram2672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2671_left.bind (run row27686Orientation.signs 10 0xb183b3989831b78391839830b083817380737031))).map Grid.toRows)
private def box27686_27_gram2672_run0 : Option (Grid 12) := box27686_27_gram2672_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2672_run0_eq : (box27686_27_gram2671_left.bind (run row27686Orientation.signs 10 0xb183b3989831b78391839830b083817380737031)) = box27686_27_gram2672_run0 := by decide +kernel

private theorem box27686_27_gram2672_run : box27686_27_gram2671_left.bind (run row27686Orientation.signs 10 0xb183b3989831b78391839830b083817380737031) = box27686_27_gram2672_run0 :=
  box27686_27_gram2672_run0_eq

private def box27686_27_gram2672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2672_run0 0 0 1 10 (50821322375375) false).map Grid.toRows)
private def box27686_27_gram2672_left : Option (Grid 12) := box27686_27_gram2672_leftRows.map Grid.ofRows
private theorem box27686_27_gram2672_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2672_run0 0 0 1 10 (50821322375375) false = box27686_27_gram2672_left := by decide +kernel

private def box27686_27_gram2672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2672_run0 0 0 1 10 (50821322375375) true).map Grid.toRows)
private def box27686_27_gram2672_right : Option (Grid 12) := box27686_27_gram2672_rightRows.map Grid.ofRows
private theorem box27686_27_gram2672_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2672_run0 0 0 1 10 (50821322375375) true = box27686_27_gram2672_right := by decide +kernel

private def box27686_27_gram2673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2672_left.bind (run row27686Orientation.signs 28 0xb072b781b281b0818731803182702130b198b098b197918371838273817387a1b78173818271974198319731b193918371837083817387a1))).map Grid.toRows)
private def box27686_27_gram2673_run0 : Option (Grid 12) := box27686_27_gram2673_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2673_run0_eq : (box27686_27_gram2672_left.bind (run row27686Orientation.signs 28 0xb072b781b281b0818731803182702130b198b098b197918371838273817387a1b78173818271974198319731b193918371837083817387a1)) = box27686_27_gram2673_run0 := by decide +kernel

private theorem box27686_27_gram2673_run : box27686_27_gram2672_left.bind (run row27686Orientation.signs 28 0xb072b781b281b0818731803182702130b198b098b197918371838273817387a1b78173818271974198319731b193918371837083817387a1) = box27686_27_gram2673_run0 :=
  box27686_27_gram2673_run0_eq

def box27686_27_gram2673 : Tree 12 := .close 28 0xb072b781b281b0818731803182702130b198b098b197918371838273817387a1b78173818271974198319731b193918371837083817387a1
private theorem box27686_27_gram2673_checked : box27686_27_gram2673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2672_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2673_run (by decide +kernel)

private def box27686_27_gram2674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2672_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_27_gram2674_run0 : Option (Grid 12) := box27686_27_gram2674_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2674_run0_eq : (box27686_27_gram2672_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_27_gram2674_run0 := by decide +kernel

private theorem box27686_27_gram2674_run : box27686_27_gram2672_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_27_gram2674_run0 :=
  box27686_27_gram2674_run0_eq

private def box27686_27_gram2674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2674_run0 0 0 3 7 (126522231169812) false).map Grid.toRows)
private def box27686_27_gram2674_left : Option (Grid 12) := box27686_27_gram2674_leftRows.map Grid.ofRows
private theorem box27686_27_gram2674_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2674_run0 0 0 3 7 (126522231169812) false = box27686_27_gram2674_left := by decide +kernel

private def box27686_27_gram2674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2674_run0 0 0 3 7 (126522231169812) true).map Grid.toRows)
private def box27686_27_gram2674_right : Option (Grid 12) := box27686_27_gram2674_rightRows.map Grid.ofRows
private theorem box27686_27_gram2674_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2674_run0 0 0 3 7 (126522231169812) true = box27686_27_gram2674_right := by decide +kernel

private def box27686_27_gram2675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2674_left.bind (run row27686Orientation.signs 32 0xb197b781b197b7812130b198b197978387a1b781983187313270b1979783918371837083817387a1b7818731b180b098b197978371839831903191838173a07380737031))).map Grid.toRows)
private def box27686_27_gram2675_run0 : Option (Grid 12) := box27686_27_gram2675_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2675_run0_eq : (box27686_27_gram2674_left.bind (run row27686Orientation.signs 32 0xb197b781b197b7812130b198b197978387a1b781983187313270b1979783918371837083817387a1b7818731b180b098b197978371839831903191838173a07380737031)) = box27686_27_gram2675_run0 := by decide +kernel

private def box27686_27_gram2675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2675_run0.bind (run row27686Orientation.signs 2 0xb197b781))).map Grid.toRows)
private def box27686_27_gram2675_run32 : Option (Grid 12) := box27686_27_gram2675_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2675_run32_eq : (box27686_27_gram2675_run0.bind (run row27686Orientation.signs 2 0xb197b781)) = box27686_27_gram2675_run32 := by decide +kernel

private theorem box27686_27_gram2675_run : box27686_27_gram2674_left.bind (run row27686Orientation.signs 34 0xb197b781b197b7812130b198b197978387a1b781983187313270b1979783918371837083817387a1b7818731b180b098b197978371839831903191838173a07380737031) = box27686_27_gram2675_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb197b781b197b7812130b198b197978387a1b781983187313270b1979783918371837083817387a1b7818731b180b098b197978371839831903191838173a07380737031 box27686_27_gram2675_run0_eq (box27686_27_gram2675_run32_eq)

private def box27686_27_gram2675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2675_run32 0 0 1 10 (62116941193960) false).map Grid.toRows)
private def box27686_27_gram2675_left : Option (Grid 12) := box27686_27_gram2675_leftRows.map Grid.ofRows
private theorem box27686_27_gram2675_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2675_run32 0 0 1 10 (62116941193960) false = box27686_27_gram2675_left := by decide +kernel

private def box27686_27_gram2675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2675_run32 0 0 1 10 (62116941193960) true).map Grid.toRows)
private def box27686_27_gram2675_right : Option (Grid 12) := box27686_27_gram2675_rightRows.map Grid.ofRows
private theorem box27686_27_gram2675_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2675_run32 0 0 1 10 (62116941193960) true = box27686_27_gram2675_right := by decide +kernel

private def box27686_27_gram2676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2675_left.bind (run row27686Orientation.signs 13 0x90b8b072b781b281708182719831b197978391838273817387a1))).map Grid.toRows)
private def box27686_27_gram2676_run0 : Option (Grid 12) := box27686_27_gram2676_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2676_run0_eq : (box27686_27_gram2675_left.bind (run row27686Orientation.signs 13 0x90b8b072b781b281708182719831b197978391838273817387a1)) = box27686_27_gram2676_run0 := by decide +kernel

private theorem box27686_27_gram2676_run : box27686_27_gram2675_left.bind (run row27686Orientation.signs 13 0x90b8b072b781b281708182719831b197978391838273817387a1) = box27686_27_gram2676_run0 :=
  box27686_27_gram2676_run0_eq

def box27686_27_gram2676 : Tree 12 := .close 13 0x90b8b072b781b281708182719831b197978391838273817387a1
private theorem box27686_27_gram2676_checked : box27686_27_gram2676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2675_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2676_run (by decide +kernel)

private def box27686_27_gram2677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2675_right.bind (run row27686Orientation.signs 32 0x90b8b072b2a1b781b180b1a9b0a9b1a2a971a27121a0ba80a980b098b072b781a081a271b19797839183718370838173807387a1b781b28198318731703121a071838273817387a182a1ba81a081ba71a271))).map Grid.toRows)
private def box27686_27_gram2677_run0 : Option (Grid 12) := box27686_27_gram2677_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2677_run0_eq : (box27686_27_gram2675_right.bind (run row27686Orientation.signs 32 0x90b8b072b2a1b781b180b1a9b0a9b1a2a971a27121a0ba80a980b098b072b781a081a271b19797839183718370838173807387a1b781b28198318731703121a071838273817387a182a1ba81a081ba71a271)) = box27686_27_gram2677_run0 := by decide +kernel

private def box27686_27_gram2677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2677_run0.bind (run row27686Orientation.signs 9 0x90b8b072b2a1b781b180b1a9b0a9b1a2a971))).map Grid.toRows)
private def box27686_27_gram2677_run32 : Option (Grid 12) := box27686_27_gram2677_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2677_run32_eq : (box27686_27_gram2677_run0.bind (run row27686Orientation.signs 9 0x90b8b072b2a1b781b180b1a9b0a9b1a2a971)) = box27686_27_gram2677_run32 := by decide +kernel

private theorem box27686_27_gram2677_run : box27686_27_gram2675_right.bind (run row27686Orientation.signs 41 0x90b8b072b2a1b781b180b1a9b0a9b1a2a971a27121a0ba80a980b098b072b781a081a271b19797839183718370838173807387a1b781b28198318731703121a071838273817387a182a1ba81a081ba71a271) = box27686_27_gram2677_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x90b8b072b2a1b781b180b1a9b0a9b1a2a971a27121a0ba80a980b098b072b781a081a271b19797839183718370838173807387a1b781b28198318731703121a071838273817387a182a1ba81a081ba71a271 box27686_27_gram2677_run0_eq (box27686_27_gram2677_run32_eq)

def box27686_27_gram2677 : Tree 12 := .close 41 0x90b8b072b2a1b781b180b1a9b0a9b1a2a971a27121a0ba80a980b098b072b781a081a271b19797839183718370838173807387a1b781b28198318731703121a071838273817387a182a1ba81a081ba71a271
private theorem box27686_27_gram2677_checked : box27686_27_gram2677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2675_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2677_run (by decide +kernel)

def box27686_27_gram2675 : Tree 12 := .split 34 0xb197b781b197b7812130b198b197978387a1b781983187313270b1979783918371837083817387a1b7818731b180b098b197978371839831903191838173a07380737031 1 10 (62116941193960) box27686_27_gram2676 box27686_27_gram2677
private theorem box27686_27_gram2675_checked : box27686_27_gram2675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2674_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2675_run box27686_27_gram2675_left_eq box27686_27_gram2675_right_eq box27686_27_gram2676_checked box27686_27_gram2677_checked

private def box27686_27_gram2678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2674_right.bind (run row27686Orientation.signs 5 0x97419731918371838173))).map Grid.toRows)
private def box27686_27_gram2678_run0 : Option (Grid 12) := box27686_27_gram2678_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2678_run0_eq : (box27686_27_gram2674_right.bind (run row27686Orientation.signs 5 0x97419731918371838173)) = box27686_27_gram2678_run0 := by decide +kernel

private theorem box27686_27_gram2678_run : box27686_27_gram2674_right.bind (run row27686Orientation.signs 5 0x97419731918371838173) = box27686_27_gram2678_run0 :=
  box27686_27_gram2678_run0_eq

def box27686_27_gram2678 : Tree 12 := .close 5 0x97419731918371838173
private theorem box27686_27_gram2678_checked : box27686_27_gram2678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2674_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2678_run (by decide +kernel)

def box27686_27_gram2674 : Tree 12 := .split 1 0x87a1 3 7 (126522231169812) box27686_27_gram2675 box27686_27_gram2678
private theorem box27686_27_gram2674_checked : box27686_27_gram2674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2672_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2674_run box27686_27_gram2674_left_eq box27686_27_gram2674_right_eq box27686_27_gram2675_checked box27686_27_gram2678_checked

def box27686_27_gram2672 : Tree 12 := .split 10 0xb183b3989831b78391839830b083817380737031 1 10 (50821322375375) box27686_27_gram2673 box27686_27_gram2674
private theorem box27686_27_gram2672_checked : box27686_27_gram2672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2671_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2672_run box27686_27_gram2672_left_eq box27686_27_gram2672_right_eq box27686_27_gram2673_checked box27686_27_gram2674_checked

private def box27686_27_gram2679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2671_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_27_gram2679_run0 : Option (Grid 12) := box27686_27_gram2679_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2679_run0_eq : (box27686_27_gram2671_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_27_gram2679_run0 := by decide +kernel

private theorem box27686_27_gram2679_run : box27686_27_gram2671_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_27_gram2679_run0 :=
  box27686_27_gram2679_run0_eq

def box27686_27_gram2679 : Tree 12 := .close 1 0x8731
private theorem box27686_27_gram2679_checked : box27686_27_gram2679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2671_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2679_run (by decide +kernel)

def box27686_27_gram2671 : Tree 12 := .split 4 0x914387a143718731 3 7 (138299053264921) box27686_27_gram2672 box27686_27_gram2679
private theorem box27686_27_gram2671_checked : box27686_27_gram2671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2669_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2671_run box27686_27_gram2671_left_eq box27686_27_gram2671_right_eq box27686_27_gram2672_checked box27686_27_gram2679_checked

def box27686_27_gram2669 : Tree 12 := .split 0 0x0 1 7 (-52355199739324) box27686_27_gram2670 box27686_27_gram2671
theorem box27686_27_gram2669_checked : box27686_27_gram2669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2668_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2669_run box27686_27_gram2669_left_eq box27686_27_gram2669_right_eq box27686_27_gram2670_checked box27686_27_gram2671_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
