module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds

/-! # Gram checks for row 27689 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram0_right.bind (run row27689Orientation.signs 7 0x3210213032102130321021303271))).map Grid.toRows)
private def box27689_12_gram104_run0 : Option (Grid 12) := box27689_12_gram104_run0Rows.map Grid.ofRows
private theorem box27689_12_gram104_run0_eq : (box27689_12_gram0_right.bind (run row27689Orientation.signs 7 0x3210213032102130321021303271)) = box27689_12_gram104_run0 := by decide +kernel

private theorem box27689_12_gram104_run : box27689_12_gram0_right.bind (run row27689Orientation.signs 7 0x3210213032102130321021303271) = box27689_12_gram104_run0 :=
  box27689_12_gram104_run0_eq

private def box27689_12_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram104_run0 0 0 1 7 (-72355002777368) false).map Grid.toRows)
private def box27689_12_gram104_left : Option (Grid 12) := box27689_12_gram104_leftRows.map Grid.ofRows
private theorem box27689_12_gram104_left_eq : splitChild? row27689Orientation.signs box27689_12_gram104_run0 0 0 1 7 (-72355002777368) false = box27689_12_gram104_left := by decide +kernel

private def box27689_12_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram104_run0 0 0 1 7 (-72355002777368) true).map Grid.toRows)
private def box27689_12_gram104_right : Option (Grid 12) := box27689_12_gram104_rightRows.map Grid.ofRows
private theorem box27689_12_gram104_right_eq : splitChild? row27689Orientation.signs box27689_12_gram104_run0 0 0 1 7 (-72355002777368) true = box27689_12_gram104_right := by decide +kernel

private def box27689_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram104_left.bind (run row27689Orientation.signs 5 0x71a5a132713232717531))).map Grid.toRows)
private def box27689_12_gram105_run0 : Option (Grid 12) := box27689_12_gram105_run0Rows.map Grid.ofRows
private theorem box27689_12_gram105_run0_eq : (box27689_12_gram104_left.bind (run row27689Orientation.signs 5 0x71a5a132713232717531)) = box27689_12_gram105_run0 := by decide +kernel

private theorem box27689_12_gram105_run : box27689_12_gram104_left.bind (run row27689Orientation.signs 5 0x71a5a132713232717531) = box27689_12_gram105_run0 :=
  box27689_12_gram105_run0_eq

def box27689_12_gram105 : Tree 12 := .close 5 0x71a5a132713232717531
private theorem box27689_12_gram105_checked : box27689_12_gram105.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram104_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram105_run (by decide +kernel)

private theorem box27689_12_gram106_run : box27689_12_gram104_right.bind (run row27689Orientation.signs 0 0x0) = box27689_12_gram104_right :=
  run_from_zero row27689Orientation.signs 0 box27689_12_gram104_right

private def box27689_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram104_right 0 0 3 7 (164106066822922) false).map Grid.toRows)
private def box27689_12_gram106_left : Option (Grid 12) := box27689_12_gram106_leftRows.map Grid.ofRows
private theorem box27689_12_gram106_left_eq : splitChild? row27689Orientation.signs box27689_12_gram104_right 0 0 3 7 (164106066822922) false = box27689_12_gram106_left := by decide +kernel

private def box27689_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram104_right 0 0 3 7 (164106066822922) true).map Grid.toRows)
private def box27689_12_gram106_right : Option (Grid 12) := box27689_12_gram106_rightRows.map Grid.ofRows
private theorem box27689_12_gram106_right_eq : splitChild? row27689Orientation.signs box27689_12_gram104_right 0 0 3 7 (164106066822922) true = box27689_12_gram106_right := by decide +kernel

private def box27689_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram106_left.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_12_gram107_run0 : Option (Grid 12) := box27689_12_gram107_run0Rows.map Grid.ofRows
private theorem box27689_12_gram107_run0_eq : (box27689_12_gram106_left.bind (run row27689Orientation.signs 1 0xa387)) = box27689_12_gram107_run0 := by decide +kernel

private theorem box27689_12_gram107_run : box27689_12_gram106_left.bind (run row27689Orientation.signs 1 0xa387) = box27689_12_gram107_run0 :=
  box27689_12_gram107_run0_eq

private def box27689_12_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram107_run0 0 0 1 7 (-49471582130913) false).map Grid.toRows)
private def box27689_12_gram107_left : Option (Grid 12) := box27689_12_gram107_leftRows.map Grid.ofRows
private theorem box27689_12_gram107_left_eq : splitChild? row27689Orientation.signs box27689_12_gram107_run0 0 0 1 7 (-49471582130913) false = box27689_12_gram107_left := by decide +kernel

private def box27689_12_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram107_run0 0 0 1 7 (-49471582130913) true).map Grid.toRows)
private def box27689_12_gram107_right : Option (Grid 12) := box27689_12_gram107_rightRows.map Grid.ofRows
private theorem box27689_12_gram107_right_eq : splitChild? row27689Orientation.signs box27689_12_gram107_run0 0 0 1 7 (-49471582130913) true = box27689_12_gram107_right := by decide +kernel

private def box27689_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram107_left.bind (run row27689Orientation.signs 17 0x53a7a38773a575a37521732153212130321052a353212130321052a3217332717531))).map Grid.toRows)
private def box27689_12_gram108_run0 : Option (Grid 12) := box27689_12_gram108_run0Rows.map Grid.ofRows
private theorem box27689_12_gram108_run0_eq : (box27689_12_gram107_left.bind (run row27689Orientation.signs 17 0x53a7a38773a575a37521732153212130321052a353212130321052a3217332717531)) = box27689_12_gram108_run0 := by decide +kernel

private theorem box27689_12_gram108_run : box27689_12_gram107_left.bind (run row27689Orientation.signs 17 0x53a7a38773a575a37521732153212130321052a353212130321052a3217332717531) = box27689_12_gram108_run0 :=
  box27689_12_gram108_run0_eq

def box27689_12_gram108 : Tree 12 := .close 17 0x53a7a38773a575a37521732153212130321052a353212130321052a3217332717531
private theorem box27689_12_gram108_checked : box27689_12_gram108.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram107_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram108_run (by decide +kernel)

private def box27689_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram107_right.bind (run row27689Orientation.signs 3 0x75a1a1874371))).map Grid.toRows)
private def box27689_12_gram109_run0 : Option (Grid 12) := box27689_12_gram109_run0Rows.map Grid.ofRows
private theorem box27689_12_gram109_run0_eq : (box27689_12_gram107_right.bind (run row27689Orientation.signs 3 0x75a1a1874371)) = box27689_12_gram109_run0 := by decide +kernel

private theorem box27689_12_gram109_run : box27689_12_gram107_right.bind (run row27689Orientation.signs 3 0x75a1a1874371) = box27689_12_gram109_run0 :=
  box27689_12_gram109_run0_eq

private def box27689_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram109_run0 0 0 3 7 (141863825270063) false).map Grid.toRows)
private def box27689_12_gram109_left : Option (Grid 12) := box27689_12_gram109_leftRows.map Grid.ofRows
private theorem box27689_12_gram109_left_eq : splitChild? row27689Orientation.signs box27689_12_gram109_run0 0 0 3 7 (141863825270063) false = box27689_12_gram109_left := by decide +kernel

private def box27689_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram109_run0 0 0 3 7 (141863825270063) true).map Grid.toRows)
private def box27689_12_gram109_right : Option (Grid 12) := box27689_12_gram109_rightRows.map Grid.ofRows
private theorem box27689_12_gram109_right_eq : splitChild? row27689Orientation.signs box27689_12_gram109_run0 0 0 3 7 (141863825270063) true = box27689_12_gram109_right := by decide +kernel

private def box27689_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram109_left.bind (run row27689Orientation.signs 27 0x98404031435154a391438043a471537143905487a1758573807375a35371705140515031548775a3857350735471537175a3a3877031))).map Grid.toRows)
private def box27689_12_gram110_run0 : Option (Grid 12) := box27689_12_gram110_run0Rows.map Grid.ofRows
private theorem box27689_12_gram110_run0_eq : (box27689_12_gram109_left.bind (run row27689Orientation.signs 27 0x98404031435154a391438043a471537143905487a1758573807375a35371705140515031548775a3857350735471537175a3a3877031)) = box27689_12_gram110_run0 := by decide +kernel

private theorem box27689_12_gram110_run : box27689_12_gram109_left.bind (run row27689Orientation.signs 27 0x98404031435154a391438043a471537143905487a1758573807375a35371705140515031548775a3857350735471537175a3a3877031) = box27689_12_gram110_run0 :=
  box27689_12_gram110_run0_eq

private def box27689_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram110_run0 0 0 1 7 (-38029871807686) false).map Grid.toRows)
private def box27689_12_gram110_left : Option (Grid 12) := box27689_12_gram110_leftRows.map Grid.ofRows
private theorem box27689_12_gram110_left_eq : splitChild? row27689Orientation.signs box27689_12_gram110_run0 0 0 1 7 (-38029871807686) false = box27689_12_gram110_left := by decide +kernel

private def box27689_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram110_run0 0 0 1 7 (-38029871807686) true).map Grid.toRows)
private def box27689_12_gram110_right : Option (Grid 12) := box27689_12_gram110_rightRows.map Grid.ofRows
private theorem box27689_12_gram110_right_eq : splitChild? row27689Orientation.signs box27689_12_gram110_run0 0 0 1 7 (-38029871807686) true = box27689_12_gram110_right := by decide +kernel

private def box27689_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram110_left.bind (run row27689Orientation.signs 5 0x758385a775a353717531))).map Grid.toRows)
private def box27689_12_gram111_run0 : Option (Grid 12) := box27689_12_gram111_run0Rows.map Grid.ofRows
private theorem box27689_12_gram111_run0_eq : (box27689_12_gram110_left.bind (run row27689Orientation.signs 5 0x758385a775a353717531)) = box27689_12_gram111_run0 := by decide +kernel

private theorem box27689_12_gram111_run : box27689_12_gram110_left.bind (run row27689Orientation.signs 5 0x758385a775a353717531) = box27689_12_gram111_run0 :=
  box27689_12_gram111_run0_eq

def box27689_12_gram111 : Tree 12 := .close 5 0x758385a775a353717531
private theorem box27689_12_gram111_checked : box27689_12_gram111.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram110_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram111_run (by decide +kernel)

private def box27689_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram110_right.bind (run row27689Orientation.signs 8 0x87318174819398739843847143719741))).map Grid.toRows)
private def box27689_12_gram112_run0 : Option (Grid 12) := box27689_12_gram112_run0Rows.map Grid.ofRows
private theorem box27689_12_gram112_run0_eq : (box27689_12_gram110_right.bind (run row27689Orientation.signs 8 0x87318174819398739843847143719741)) = box27689_12_gram112_run0 := by decide +kernel

private theorem box27689_12_gram112_run : box27689_12_gram110_right.bind (run row27689Orientation.signs 8 0x87318174819398739843847143719741) = box27689_12_gram112_run0 :=
  box27689_12_gram112_run0_eq

def box27689_12_gram112 : Tree 12 := .close 8 0x87318174819398739843847143719741
private theorem box27689_12_gram112_checked : box27689_12_gram112.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram110_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram112_run (by decide +kernel)

def box27689_12_gram110 : Tree 12 := .split 27 0x98404031435154a391438043a471537143905487a1758573807375a35371705140515031548775a3857350735471537175a3a3877031 1 7 (-38029871807686) box27689_12_gram111 box27689_12_gram112
private theorem box27689_12_gram110_checked : box27689_12_gram110.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram109_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram110_run box27689_12_gram110_left_eq box27689_12_gram110_right_eq box27689_12_gram111_checked box27689_12_gram112_checked

private def box27689_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram109_right.bind (run row27689Orientation.signs 5 0x71a57531a18771a57531))).map Grid.toRows)
private def box27689_12_gram113_run0 : Option (Grid 12) := box27689_12_gram113_run0Rows.map Grid.ofRows
private theorem box27689_12_gram113_run0_eq : (box27689_12_gram109_right.bind (run row27689Orientation.signs 5 0x71a57531a18771a57531)) = box27689_12_gram113_run0 := by decide +kernel

private theorem box27689_12_gram113_run : box27689_12_gram109_right.bind (run row27689Orientation.signs 5 0x71a57531a18771a57531) = box27689_12_gram113_run0 :=
  box27689_12_gram113_run0_eq

def box27689_12_gram113 : Tree 12 := .close 5 0x71a57531a18771a57531
private theorem box27689_12_gram113_checked : box27689_12_gram113.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram109_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram113_run (by decide +kernel)

def box27689_12_gram109 : Tree 12 := .split 3 0x75a1a1874371 3 7 (141863825270063) box27689_12_gram110 box27689_12_gram113
private theorem box27689_12_gram109_checked : box27689_12_gram109.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram107_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram109_run box27689_12_gram109_left_eq box27689_12_gram109_right_eq box27689_12_gram110_checked box27689_12_gram113_checked

def box27689_12_gram107 : Tree 12 := .split 1 0xa387 1 7 (-49471582130913) box27689_12_gram108 box27689_12_gram109
private theorem box27689_12_gram107_checked : box27689_12_gram107.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram106_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram107_run box27689_12_gram107_left_eq box27689_12_gram107_right_eq box27689_12_gram108_checked box27689_12_gram109_checked

private def box27689_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram106_right.bind (run row27689Orientation.signs 1 0x9731))).map Grid.toRows)
private def box27689_12_gram114_run0 : Option (Grid 12) := box27689_12_gram114_run0Rows.map Grid.ofRows
private theorem box27689_12_gram114_run0_eq : (box27689_12_gram106_right.bind (run row27689Orientation.signs 1 0x9731)) = box27689_12_gram114_run0 := by decide +kernel

private theorem box27689_12_gram114_run : box27689_12_gram106_right.bind (run row27689Orientation.signs 1 0x9731) = box27689_12_gram114_run0 :=
  box27689_12_gram114_run0_eq

def box27689_12_gram114 : Tree 12 := .close 1 0x9731
private theorem box27689_12_gram114_checked : box27689_12_gram114.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram106_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram114_run (by decide +kernel)

def box27689_12_gram106 : Tree 12 := .split 0 0x0 3 7 (164106066822922) box27689_12_gram107 box27689_12_gram114
private theorem box27689_12_gram106_checked : box27689_12_gram106.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram104_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram106_run box27689_12_gram106_left_eq box27689_12_gram106_right_eq box27689_12_gram107_checked box27689_12_gram114_checked

def box27689_12_gram104 : Tree 12 := .split 7 0x3210213032102130321021303271 1 7 (-72355002777368) box27689_12_gram105 box27689_12_gram106
theorem box27689_12_gram104_checked : box27689_12_gram104.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram104_run box27689_12_gram104_left_eq box27689_12_gram104_right_eq box27689_12_gram105_checked box27689_12_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
