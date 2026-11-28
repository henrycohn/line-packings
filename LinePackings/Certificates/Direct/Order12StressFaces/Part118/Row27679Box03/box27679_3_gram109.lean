module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

/-! # Gram checks for row 27679 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_3_gram109_run : box27679_3_gram71_right.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram71_right :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram71_right

private def box27679_3_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram71_right 0 0 1 7 (-80181485769810) false).map Grid.toRows)
private def box27679_3_gram109_left : Option (Grid 12) := box27679_3_gram109_leftRows.map Grid.ofRows
private theorem box27679_3_gram109_left_eq : splitChild? row27679Orientation.signs box27679_3_gram71_right 0 0 1 7 (-80181485769810) false = box27679_3_gram109_left := by decide +kernel

private def box27679_3_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram71_right 0 0 1 7 (-80181485769810) true).map Grid.toRows)
private def box27679_3_gram109_right : Option (Grid 12) := box27679_3_gram109_rightRows.map Grid.ofRows
private theorem box27679_3_gram109_right_eq : splitChild? row27679Orientation.signs box27679_3_gram71_right 0 0 1 7 (-80181485769810) true = box27679_3_gram109_right := by decide +kernel

private theorem box27679_3_gram110_run : box27679_3_gram109_left.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram109_left :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram109_left

private def box27679_3_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram109_left 0 0 3 4 (182135516281922) false).map Grid.toRows)
private def box27679_3_gram110_left : Option (Grid 12) := box27679_3_gram110_leftRows.map Grid.ofRows
private theorem box27679_3_gram110_left_eq : splitChild? row27679Orientation.signs box27679_3_gram109_left 0 0 3 4 (182135516281922) false = box27679_3_gram110_left := by decide +kernel

private def box27679_3_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram109_left 0 0 3 4 (182135516281922) true).map Grid.toRows)
private def box27679_3_gram110_right : Option (Grid 12) := box27679_3_gram110_rightRows.map Grid.ofRows
private theorem box27679_3_gram110_right_eq : splitChild? row27679Orientation.signs box27679_3_gram109_left 0 0 3 4 (182135516281922) true = box27679_3_gram110_right := by decide +kernel

private def box27679_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram110_left.bind (run row27679Orientation.signs 3 0x914091434031))).map Grid.toRows)
private def box27679_3_gram111_run0 : Option (Grid 12) := box27679_3_gram111_run0Rows.map Grid.ofRows
private theorem box27679_3_gram111_run0_eq : (box27679_3_gram110_left.bind (run row27679Orientation.signs 3 0x914091434031)) = box27679_3_gram111_run0 := by decide +kernel

private theorem box27679_3_gram111_run : box27679_3_gram110_left.bind (run row27679Orientation.signs 3 0x914091434031) = box27679_3_gram111_run0 :=
  box27679_3_gram111_run0_eq

private def box27679_3_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram111_run0 0 0 1 7 (-90740355872005) false).map Grid.toRows)
private def box27679_3_gram111_left : Option (Grid 12) := box27679_3_gram111_leftRows.map Grid.ofRows
private theorem box27679_3_gram111_left_eq : splitChild? row27679Orientation.signs box27679_3_gram111_run0 0 0 1 7 (-90740355872005) false = box27679_3_gram111_left := by decide +kernel

private def box27679_3_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram111_run0 0 0 1 7 (-90740355872005) true).map Grid.toRows)
private def box27679_3_gram111_right : Option (Grid 12) := box27679_3_gram111_rightRows.map Grid.ofRows
private theorem box27679_3_gram111_right_eq : splitChild? row27679Orientation.signs box27679_3_gram111_run0 0 0 1 7 (-90740355872005) true = box27679_3_gram111_right := by decide +kernel

private def box27679_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram111_left.bind (run row27679Orientation.signs 6 0x3270a397a387974173417041))).map Grid.toRows)
private def box27679_3_gram112_run0 : Option (Grid 12) := box27679_3_gram112_run0Rows.map Grid.ofRows
private theorem box27679_3_gram112_run0_eq : (box27679_3_gram111_left.bind (run row27679Orientation.signs 6 0x3270a397a387974173417041)) = box27679_3_gram112_run0 := by decide +kernel

private theorem box27679_3_gram112_run : box27679_3_gram111_left.bind (run row27679Orientation.signs 6 0x3270a397a387974173417041) = box27679_3_gram112_run0 :=
  box27679_3_gram112_run0_eq

private def box27679_3_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram112_run0 0 0 3 4 (173417381784565) false).map Grid.toRows)
private def box27679_3_gram112_left : Option (Grid 12) := box27679_3_gram112_leftRows.map Grid.ofRows
private theorem box27679_3_gram112_left_eq : splitChild? row27679Orientation.signs box27679_3_gram112_run0 0 0 3 4 (173417381784565) false = box27679_3_gram112_left := by decide +kernel

private def box27679_3_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram112_run0 0 0 3 4 (173417381784565) true).map Grid.toRows)
private def box27679_3_gram112_right : Option (Grid 12) := box27679_3_gram112_rightRows.map Grid.ofRows
private theorem box27679_3_gram112_right_eq : splitChild? row27679Orientation.signs box27679_3_gram112_run0 0 0 3 4 (173417381784565) true = box27679_3_gram112_right := by decide +kernel

private def box27679_3_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram112_left.bind (run row27679Orientation.signs 32 0x9174917397b1b7a1b1a7a187a165a673a173b781a371a821b190b1a7a365a165b084a673a321b490a165b084a673a132b781b790b490a3976197b184b084b19321737632847182719741b490327097409140b0848193b083984391439043804370414031))).map Grid.toRows)
private def box27679_3_gram113_run0 : Option (Grid 12) := box27679_3_gram113_run0Rows.map Grid.ofRows
private theorem box27679_3_gram113_run0_eq : (box27679_3_gram112_left.bind (run row27679Orientation.signs 32 0x9174917397b1b7a1b1a7a187a165a673a173b781a371a821b190b1a7a365a165b084a673a321b490a165b084a673a132b781b790b490a3976197b184b084b19321737632847182719741b490327097409140b0848193b083984391439043804370414031)) = box27679_3_gram113_run0 := by decide +kernel

private def box27679_3_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram113_run0.bind (run row27679Orientation.signs 18 0x9174917397b1b7a1b1a7a187a165a673a173b781a371a821b190b1a7a365a165b084a673))).map Grid.toRows)
private def box27679_3_gram113_run32 : Option (Grid 12) := box27679_3_gram113_run32Rows.map Grid.ofRows
private theorem box27679_3_gram113_run32_eq : (box27679_3_gram113_run0.bind (run row27679Orientation.signs 18 0x9174917397b1b7a1b1a7a187a165a673a173b781a371a821b190b1a7a365a165b084a673)) = box27679_3_gram113_run32 := by decide +kernel

private theorem box27679_3_gram113_run : box27679_3_gram112_left.bind (run row27679Orientation.signs 50 0x9174917397b1b7a1b1a7a187a165a673a173b781a371a821b190b1a7a365a165b084a673a321b490a165b084a673a132b781b790b490a3976197b184b084b19321737632847182719741b490327097409140b0848193b083984391439043804370414031) = box27679_3_gram113_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0x9174917397b1b7a1b1a7a187a165a673a173b781a371a821b190b1a7a365a165b084a673a321b490a165b084a673a132b781b790b490a3976197b184b084b19321737632847182719741b490327097409140b0848193b083984391439043804370414031 box27679_3_gram113_run0_eq (box27679_3_gram113_run32_eq)

def box27679_3_gram113 : Tree 12 := .close 50 0x9174917397b1b7a1b1a7a187a165a673a173b781a371a821b190b1a7a365a165b084a673a321b490a165b084a673a132b781b790b490a3976197b184b084b19321737632847182719741b490327097409140b0848193b083984391439043804370414031
private theorem box27679_3_gram113_checked : box27679_3_gram113.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram112_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram113_run (by decide +kernel)

private def box27679_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram112_right.bind (run row27679Orientation.signs 32 0xb1a7b7a5a16575a3a673b781b571b521a321b290b190a3976197b296a165b084b673a673927361732173756352637632a132b781b790b49032709740a387b184b084b1938193847321739843914390438043734170414031))).map Grid.toRows)
private def box27679_3_gram114_run0 : Option (Grid 12) := box27679_3_gram114_run0Rows.map Grid.ofRows
private theorem box27679_3_gram114_run0_eq : (box27679_3_gram112_right.bind (run row27679Orientation.signs 32 0xb1a7b7a5a16575a3a673b781b571b521a321b290b190a3976197b296a165b084b673a673927361732173756352637632a132b781b790b49032709740a387b184b084b1938193847321739843914390438043734170414031)) = box27679_3_gram114_run0 := by decide +kernel

private def box27679_3_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram114_run0.bind (run row27679Orientation.signs 12 0xb1a7b7a5a16575a3a673b781b571b521a321b290b190a397))).map Grid.toRows)
private def box27679_3_gram114_run32 : Option (Grid 12) := box27679_3_gram114_run32Rows.map Grid.ofRows
private theorem box27679_3_gram114_run32_eq : (box27679_3_gram114_run0.bind (run row27679Orientation.signs 12 0xb1a7b7a5a16575a3a673b781b571b521a321b290b190a397)) = box27679_3_gram114_run32 := by decide +kernel

private theorem box27679_3_gram114_run : box27679_3_gram112_right.bind (run row27679Orientation.signs 44 0xb1a7b7a5a16575a3a673b781b571b521a321b290b190a3976197b296a165b084b673a673927361732173756352637632a132b781b790b49032709740a387b184b084b1938193847321739843914390438043734170414031) = box27679_3_gram114_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0xb1a7b7a5a16575a3a673b781b571b521a321b290b190a3976197b296a165b084b673a673927361732173756352637632a132b781b790b49032709740a387b184b084b1938193847321739843914390438043734170414031 box27679_3_gram114_run0_eq (box27679_3_gram114_run32_eq)

def box27679_3_gram114 : Tree 12 := .close 44 0xb1a7b7a5a16575a3a673b781b571b521a321b290b190a3976197b296a165b084b673a673927361732173756352637632a132b781b790b49032709740a387b184b084b1938193847321739843914390438043734170414031
private theorem box27679_3_gram114_checked : box27679_3_gram114.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram112_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram114_run (by decide +kernel)

def box27679_3_gram112 : Tree 12 := .split 6 0x3270a397a387974173417041 3 4 (173417381784565) box27679_3_gram113 box27679_3_gram114
private theorem box27679_3_gram112_checked : box27679_3_gram112.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram111_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram112_run box27679_3_gram112_left_eq box27679_3_gram112_right_eq box27679_3_gram113_checked box27679_3_gram114_checked

private def box27679_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram111_right.bind (run row27679Orientation.signs 4 0xa397a38797417341))).map Grid.toRows)
private def box27679_3_gram115_run0 : Option (Grid 12) := box27679_3_gram115_run0Rows.map Grid.ofRows
private theorem box27679_3_gram115_run0_eq : (box27679_3_gram111_right.bind (run row27679Orientation.signs 4 0xa397a38797417341)) = box27679_3_gram115_run0 := by decide +kernel

private theorem box27679_3_gram115_run : box27679_3_gram111_right.bind (run row27679Orientation.signs 4 0xa397a38797417341) = box27679_3_gram115_run0 :=
  box27679_3_gram115_run0_eq

private def box27679_3_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram115_run0 0 0 3 4 (173417381784565) false).map Grid.toRows)
private def box27679_3_gram115_left : Option (Grid 12) := box27679_3_gram115_leftRows.map Grid.ofRows
private theorem box27679_3_gram115_left_eq : splitChild? row27679Orientation.signs box27679_3_gram115_run0 0 0 3 4 (173417381784565) false = box27679_3_gram115_left := by decide +kernel

private def box27679_3_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram115_run0 0 0 3 4 (173417381784565) true).map Grid.toRows)
private def box27679_3_gram115_right : Option (Grid 12) := box27679_3_gram115_rightRows.map Grid.ofRows
private theorem box27679_3_gram115_right_eq : splitChild? row27679Orientation.signs box27679_3_gram115_run0 0 0 3 4 (173417381784565) true = box27679_3_gram115_right := by decide +kernel

private def box27679_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram115_left.bind (run row27679Orientation.signs 25 0xa781a871a187a165a673a173a365a673a821a321a165a673a132a39761978273217376329741327091409143904370414031))).map Grid.toRows)
private def box27679_3_gram116_run0 : Option (Grid 12) := box27679_3_gram116_run0Rows.map Grid.ofRows
private theorem box27679_3_gram116_run0_eq : (box27679_3_gram115_left.bind (run row27679Orientation.signs 25 0xa781a871a187a165a673a173a365a673a821a321a165a673a132a39761978273217376329741327091409143904370414031)) = box27679_3_gram116_run0 := by decide +kernel

private theorem box27679_3_gram116_run : box27679_3_gram115_left.bind (run row27679Orientation.signs 25 0xa781a871a187a165a673a173a365a673a821a321a165a673a132a39761978273217376329741327091409143904370414031) = box27679_3_gram116_run0 :=
  box27679_3_gram116_run0_eq

def box27679_3_gram116 : Tree 12 := .close 25 0xa781a871a187a165a673a173a365a673a821a321a165a673a132a39761978273217376329741327091409143904370414031
private theorem box27679_3_gram116_checked : box27679_3_gram116.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram115_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram116_run (by decide +kernel)

private def box27679_3_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram115_right.bind (run row27679Orientation.signs 24 0x719661a5a673a1737632a132a3213270a397a165a6736173217376329741703132709140a38791439043734170414031))).map Grid.toRows)
private def box27679_3_gram117_run0 : Option (Grid 12) := box27679_3_gram117_run0Rows.map Grid.ofRows
private theorem box27679_3_gram117_run0_eq : (box27679_3_gram115_right.bind (run row27679Orientation.signs 24 0x719661a5a673a1737632a132a3213270a397a165a6736173217376329741703132709140a38791439043734170414031)) = box27679_3_gram117_run0 := by decide +kernel

private theorem box27679_3_gram117_run : box27679_3_gram115_right.bind (run row27679Orientation.signs 24 0x719661a5a673a1737632a132a3213270a397a165a6736173217376329741703132709140a38791439043734170414031) = box27679_3_gram117_run0 :=
  box27679_3_gram117_run0_eq

def box27679_3_gram117 : Tree 12 := .close 24 0x719661a5a673a1737632a132a3213270a397a165a6736173217376329741703132709140a38791439043734170414031
private theorem box27679_3_gram117_checked : box27679_3_gram117.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram115_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram117_run (by decide +kernel)

def box27679_3_gram115 : Tree 12 := .split 4 0xa397a38797417341 3 4 (173417381784565) box27679_3_gram116 box27679_3_gram117
private theorem box27679_3_gram115_checked : box27679_3_gram115.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram111_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram115_run box27679_3_gram115_left_eq box27679_3_gram115_right_eq box27679_3_gram116_checked box27679_3_gram117_checked

def box27679_3_gram111 : Tree 12 := .split 3 0x914091434031 1 7 (-90740355872005) box27679_3_gram112 box27679_3_gram115
private theorem box27679_3_gram111_checked : box27679_3_gram111.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram110_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram111_run box27679_3_gram111_left_eq box27679_3_gram111_right_eq box27679_3_gram112_checked box27679_3_gram115_checked

private def box27679_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram110_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_3_gram118_run0 : Option (Grid 12) := box27679_3_gram118_run0Rows.map Grid.ofRows
private theorem box27679_3_gram118_run0_eq : (box27679_3_gram110_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_3_gram118_run0 := by decide +kernel

private theorem box27679_3_gram118_run : box27679_3_gram110_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_3_gram118_run0 :=
  box27679_3_gram118_run0_eq

def box27679_3_gram118 : Tree 12 := .close 1 0x7043
private theorem box27679_3_gram118_checked : box27679_3_gram118.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram110_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram118_run (by decide +kernel)

def box27679_3_gram110 : Tree 12 := .split 0 0x0 3 4 (182135516281922) box27679_3_gram111 box27679_3_gram118
private theorem box27679_3_gram110_checked : box27679_3_gram110.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram109_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram110_run box27679_3_gram110_left_eq box27679_3_gram110_right_eq box27679_3_gram111_checked box27679_3_gram118_checked

private def box27679_3_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram109_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_3_gram119_run0 : Option (Grid 12) := box27679_3_gram119_run0Rows.map Grid.ofRows
private theorem box27679_3_gram119_run0_eq : (box27679_3_gram109_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_3_gram119_run0 := by decide +kernel

private theorem box27679_3_gram119_run : box27679_3_gram109_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_3_gram119_run0 :=
  box27679_3_gram119_run0_eq

private def box27679_3_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram119_run0 0 0 3 4 (181438134420496) false).map Grid.toRows)
private def box27679_3_gram119_left : Option (Grid 12) := box27679_3_gram119_leftRows.map Grid.ofRows
private theorem box27679_3_gram119_left_eq : splitChild? row27679Orientation.signs box27679_3_gram119_run0 0 0 3 4 (181438134420496) false = box27679_3_gram119_left := by decide +kernel

private def box27679_3_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram119_run0 0 0 3 4 (181438134420496) true).map Grid.toRows)
private def box27679_3_gram119_right : Option (Grid 12) := box27679_3_gram119_rightRows.map Grid.ofRows
private theorem box27679_3_gram119_right_eq : splitChild? row27679Orientation.signs box27679_3_gram119_run0 0 0 3 4 (181438134420496) true = box27679_3_gram119_right := by decide +kernel

private def box27679_3_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram119_left.bind (run row27679Orientation.signs 5 0x32709140914390434031))).map Grid.toRows)
private def box27679_3_gram120_run0 : Option (Grid 12) := box27679_3_gram120_run0Rows.map Grid.ofRows
private theorem box27679_3_gram120_run0_eq : (box27679_3_gram119_left.bind (run row27679Orientation.signs 5 0x32709140914390434031)) = box27679_3_gram120_run0 := by decide +kernel

private theorem box27679_3_gram120_run : box27679_3_gram119_left.bind (run row27679Orientation.signs 5 0x32709140914390434031) = box27679_3_gram120_run0 :=
  box27679_3_gram120_run0_eq

private def box27679_3_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram120_run0 0 0 1 7 (-69622615667616) false).map Grid.toRows)
private def box27679_3_gram120_left : Option (Grid 12) := box27679_3_gram120_leftRows.map Grid.ofRows
private theorem box27679_3_gram120_left_eq : splitChild? row27679Orientation.signs box27679_3_gram120_run0 0 0 1 7 (-69622615667616) false = box27679_3_gram120_left := by decide +kernel

private def box27679_3_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram120_run0 0 0 1 7 (-69622615667616) true).map Grid.toRows)
private def box27679_3_gram120_right : Option (Grid 12) := box27679_3_gram120_rightRows.map Grid.ofRows
private theorem box27679_3_gram120_right_eq : splitChild? row27679Orientation.signs box27679_3_gram120_run0 0 0 1 7 (-69622615667616) true = box27679_3_gram120_right := by decide +kernel

private def box27679_3_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram120_left.bind (run row27679Orientation.signs 7 0x763232707031a397a38797417341))).map Grid.toRows)
private def box27679_3_gram121_run0 : Option (Grid 12) := box27679_3_gram121_run0Rows.map Grid.ofRows
private theorem box27679_3_gram121_run0_eq : (box27679_3_gram120_left.bind (run row27679Orientation.signs 7 0x763232707031a397a38797417341)) = box27679_3_gram121_run0 := by decide +kernel

private theorem box27679_3_gram121_run : box27679_3_gram120_left.bind (run row27679Orientation.signs 7 0x763232707031a397a38797417341) = box27679_3_gram121_run0 :=
  box27679_3_gram121_run0_eq

private def box27679_3_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram121_run0 0 0 3 4 (173068690853852) false).map Grid.toRows)
private def box27679_3_gram121_left : Option (Grid 12) := box27679_3_gram121_leftRows.map Grid.ofRows
private theorem box27679_3_gram121_left_eq : splitChild? row27679Orientation.signs box27679_3_gram121_run0 0 0 3 4 (173068690853852) false = box27679_3_gram121_left := by decide +kernel

private def box27679_3_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram121_run0 0 0 3 4 (173068690853852) true).map Grid.toRows)
private def box27679_3_gram121_right : Option (Grid 12) := box27679_3_gram121_rightRows.map Grid.ofRows
private theorem box27679_3_gram121_right_eq : splitChild? row27679Orientation.signs box27679_3_gram121_run0 0 0 3 4 (173068690853852) true = box27679_3_gram121_right := by decide +kernel

private def box27679_3_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram121_left.bind (run row27679Orientation.signs 19 0xa187a165a673a371a821a365a165a6732130a397617376329741827032709143804370414031))).map Grid.toRows)
private def box27679_3_gram122_run0 : Option (Grid 12) := box27679_3_gram122_run0Rows.map Grid.ofRows
private theorem box27679_3_gram122_run0_eq : (box27679_3_gram121_left.bind (run row27679Orientation.signs 19 0xa187a165a673a371a821a365a165a6732130a397617376329741827032709143804370414031)) = box27679_3_gram122_run0 := by decide +kernel

private theorem box27679_3_gram122_run : box27679_3_gram121_left.bind (run row27679Orientation.signs 19 0xa187a165a673a371a821a365a165a6732130a397617376329741827032709143804370414031) = box27679_3_gram122_run0 :=
  box27679_3_gram122_run0_eq

def box27679_3_gram122 : Tree 12 := .close 19 0xa187a165a673a371a821a365a165a6732130a397617376329741827032709143804370414031
private theorem box27679_3_gram122_checked : box27679_3_gram122.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram121_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram122_run (by decide +kernel)

private def box27679_3_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram121_right.bind (run row27679Orientation.signs 21 0xa781a871a187a165a67361737632a132a82132702130a387a165a6738273817361732173734170414031))).map Grid.toRows)
private def box27679_3_gram123_run0 : Option (Grid 12) := box27679_3_gram123_run0Rows.map Grid.ofRows
private theorem box27679_3_gram123_run0_eq : (box27679_3_gram121_right.bind (run row27679Orientation.signs 21 0xa781a871a187a165a67361737632a132a82132702130a387a165a6738273817361732173734170414031)) = box27679_3_gram123_run0 := by decide +kernel

private theorem box27679_3_gram123_run : box27679_3_gram121_right.bind (run row27679Orientation.signs 21 0xa781a871a187a165a67361737632a132a82132702130a387a165a6738273817361732173734170414031) = box27679_3_gram123_run0 :=
  box27679_3_gram123_run0_eq

def box27679_3_gram123 : Tree 12 := .close 21 0xa781a871a187a165a67361737632a132a82132702130a387a165a6738273817361732173734170414031
private theorem box27679_3_gram123_checked : box27679_3_gram123.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram121_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram123_run (by decide +kernel)

def box27679_3_gram121 : Tree 12 := .split 7 0x763232707031a397a38797417341 3 4 (173068690853852) box27679_3_gram122 box27679_3_gram123
private theorem box27679_3_gram121_checked : box27679_3_gram121.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram120_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram121_run box27679_3_gram121_left_eq box27679_3_gram121_right_eq box27679_3_gram122_checked box27679_3_gram123_checked

private def box27679_3_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram120_right.bind (run row27679Orientation.signs 31 0x71656173763275a13210a187a165a673617321737632a821827021303210a165a67382736173217380737632703132702130a397a3879741734170417031))).map Grid.toRows)
private def box27679_3_gram124_run0 : Option (Grid 12) := box27679_3_gram124_run0Rows.map Grid.ofRows
private theorem box27679_3_gram124_run0_eq : (box27679_3_gram120_right.bind (run row27679Orientation.signs 31 0x71656173763275a13210a187a165a673617321737632a821827021303210a165a67382736173217380737632703132702130a397a3879741734170417031)) = box27679_3_gram124_run0 := by decide +kernel

private theorem box27679_3_gram124_run : box27679_3_gram120_right.bind (run row27679Orientation.signs 31 0x71656173763275a13210a187a165a673617321737632a821827021303210a165a67382736173217380737632703132702130a397a3879741734170417031) = box27679_3_gram124_run0 :=
  box27679_3_gram124_run0_eq

def box27679_3_gram124 : Tree 12 := .close 31 0x71656173763275a13210a187a165a673617321737632a821827021303210a165a67382736173217380737632703132702130a397a3879741734170417031
private theorem box27679_3_gram124_checked : box27679_3_gram124.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram120_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram124_run (by decide +kernel)

def box27679_3_gram120 : Tree 12 := .split 5 0x32709140914390434031 1 7 (-69622615667616) box27679_3_gram121 box27679_3_gram124
private theorem box27679_3_gram120_checked : box27679_3_gram120.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram119_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram120_run box27679_3_gram120_left_eq box27679_3_gram120_right_eq box27679_3_gram121_checked box27679_3_gram124_checked

private def box27679_3_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram119_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_3_gram125_run0 : Option (Grid 12) := box27679_3_gram125_run0Rows.map Grid.ofRows
private theorem box27679_3_gram125_run0_eq : (box27679_3_gram119_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_3_gram125_run0 := by decide +kernel

private theorem box27679_3_gram125_run : box27679_3_gram119_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_3_gram125_run0 :=
  box27679_3_gram125_run0_eq

def box27679_3_gram125 : Tree 12 := .close 1 0x7043
private theorem box27679_3_gram125_checked : box27679_3_gram125.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram119_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram125_run (by decide +kernel)

def box27679_3_gram119 : Tree 12 := .split 2 0x70317341 3 4 (181438134420496) box27679_3_gram120 box27679_3_gram125
private theorem box27679_3_gram119_checked : box27679_3_gram119.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram109_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram119_run box27679_3_gram119_left_eq box27679_3_gram119_right_eq box27679_3_gram120_checked box27679_3_gram125_checked

def box27679_3_gram109 : Tree 12 := .split 0 0x0 1 7 (-80181485769810) box27679_3_gram110 box27679_3_gram119
theorem box27679_3_gram109_checked : box27679_3_gram109.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram71_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram109_run box27679_3_gram109_left_eq box27679_3_gram109_right_eq box27679_3_gram110_checked box27679_3_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
