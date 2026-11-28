module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram563_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_13_gram564_run0 : Option (Grid 11) := box17503_13_gram564_run0Rows.map Grid.ofRows
private theorem box17503_13_gram564_run0_eq : (box17503_13_gram563_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_13_gram564_run0 := by decide +kernel

private theorem box17503_13_gram564_run : box17503_13_gram563_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_13_gram564_run0 :=
  box17503_13_gram564_run0_eq

private def box17503_13_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram564_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram564_left : Option (Grid 11) := box17503_13_gram564_leftRows.map Grid.ofRows
private theorem box17503_13_gram564_left_eq : splitChild? row17503Orientation.signs box17503_13_gram564_run0 0 0 1 10 (88835589508000) false = box17503_13_gram564_left := by decide +kernel

private def box17503_13_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram564_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram564_right : Option (Grid 11) := box17503_13_gram564_rightRows.map Grid.ofRows
private theorem box17503_13_gram564_right_eq : splitChild? row17503Orientation.signs box17503_13_gram564_run0 0 0 1 10 (88835589508000) true = box17503_13_gram564_right := by decide +kernel

private def box17503_13_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram564_left.bind (run row17503Orientation.signs 8 0xa2515187a08787a174a1745187a575a154a151a851839043438153a884a1a381a081))).map Grid.toRows)
private def box17503_13_gram565_run0 : Option (Grid 11) := box17503_13_gram565_run0Rows.map Grid.ofRows
private theorem box17503_13_gram565_run0_eq : (box17503_13_gram564_left.bind (run row17503Orientation.signs 8 0xa2515187a08787a174a1745187a575a154a151a851839043438153a884a1a381a081)) = box17503_13_gram565_run0 := by decide +kernel

private def box17503_13_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram565_run0.bind (run row17503Orientation.signs 8 0xa2515187a08787a174a1745187a575a154a1))).map Grid.toRows)
private def box17503_13_gram565_run8 : Option (Grid 11) := box17503_13_gram565_run8Rows.map Grid.ofRows
private theorem box17503_13_gram565_run8_eq : (box17503_13_gram565_run0.bind (run row17503Orientation.signs 8 0xa2515187a08787a174a1745187a575a154a1)) = box17503_13_gram565_run8 := by decide +kernel

private def box17503_13_gram565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram565_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_13_gram565_run16 : Option (Grid 11) := box17503_13_gram565_run16Rows.map Grid.ofRows
private theorem box17503_13_gram565_run16_eq : (box17503_13_gram565_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_13_gram565_run16 := by decide +kernel

private theorem box17503_13_gram565_run : box17503_13_gram564_left.bind (run row17503Orientation.signs 17 0xa2515187a08787a174a1745187a575a154a151a851839043438153a884a1a381a081) = box17503_13_gram565_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa2515187a08787a174a1745187a575a154a151a851839043438153a884a1a381a081 box17503_13_gram565_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa2515187a08787a174a1745187a575a154a1 box17503_13_gram565_run8_eq (box17503_13_gram565_run16_eq))

private def box17503_13_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram565_run16 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram565_left : Option (Grid 11) := box17503_13_gram565_leftRows.map Grid.ofRows
private theorem box17503_13_gram565_left_eq : splitChild? row17503Orientation.signs box17503_13_gram565_run16 0 0 8 10 (-88835589508002) false = box17503_13_gram565_left := by decide +kernel

private def box17503_13_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram565_run16 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram565_right : Option (Grid 11) := box17503_13_gram565_rightRows.map Grid.ofRows
private theorem box17503_13_gram565_right_eq : splitChild? row17503Orientation.signs box17503_13_gram565_run16 0 0 8 10 (-88835589508002) true = box17503_13_gram565_right := by decide +kernel

private def box17503_13_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram565_left.bind (run row17503Orientation.signs 8 0x927672a1a28582a021a0a28582a0a28582a0a28582a0a28582a0918375a1a25151a882a59384918484a1))).map Grid.toRows)
private def box17503_13_gram566_run0 : Option (Grid 11) := box17503_13_gram566_run0Rows.map Grid.ofRows
private theorem box17503_13_gram566_run0_eq : (box17503_13_gram565_left.bind (run row17503Orientation.signs 8 0x927672a1a28582a021a0a28582a0a28582a0a28582a0a28582a0918375a1a25151a882a59384918484a1)) = box17503_13_gram566_run0 := by decide +kernel

private def box17503_13_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram566_run0.bind (run row17503Orientation.signs 8 0x927672a1a28582a021a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram566_run8 : Option (Grid 11) := box17503_13_gram566_run8Rows.map Grid.ofRows
private theorem box17503_13_gram566_run8_eq : (box17503_13_gram566_run0.bind (run row17503Orientation.signs 8 0x927672a1a28582a021a0a28582a0a28582a0a28582a0a28582a0)) = box17503_13_gram566_run8 := by decide +kernel

private def box17503_13_gram566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram566_run8.bind (run row17503Orientation.signs 5 0x927672a1a28582a021a0))).map Grid.toRows)
private def box17503_13_gram566_run16 : Option (Grid 11) := box17503_13_gram566_run16Rows.map Grid.ofRows
private theorem box17503_13_gram566_run16_eq : (box17503_13_gram566_run8.bind (run row17503Orientation.signs 5 0x927672a1a28582a021a0)) = box17503_13_gram566_run16 := by decide +kernel

private theorem box17503_13_gram566_run : box17503_13_gram565_left.bind (run row17503Orientation.signs 21 0x927672a1a28582a021a0a28582a0a28582a0a28582a0a28582a0918375a1a25151a882a59384918484a1) = box17503_13_gram566_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x927672a1a28582a021a0a28582a0a28582a0a28582a0a28582a0918375a1a25151a882a59384918484a1 box17503_13_gram566_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x927672a1a28582a021a0a28582a0a28582a0a28582a0a28582a0 box17503_13_gram566_run8_eq (box17503_13_gram566_run16_eq))

private def box17503_13_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram566_run16 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram566_left : Option (Grid 11) := box17503_13_gram566_leftRows.map Grid.ofRows
private theorem box17503_13_gram566_left_eq : splitChild? row17503Orientation.signs box17503_13_gram566_run16 0 0 1 8 (164169362333132) false = box17503_13_gram566_left := by decide +kernel

private def box17503_13_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram566_run16 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram566_right : Option (Grid 11) := box17503_13_gram566_rightRows.map Grid.ofRows
private theorem box17503_13_gram566_right_eq : splitChild? row17503Orientation.signs box17503_13_gram566_run16 0 0 1 8 (164169362333132) true = box17503_13_gram566_right := by decide +kernel

private def box17503_13_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram566_left.bind (run row17503Orientation.signs 8 0xa981a92121a021a99276a984918484a19781a0818031))).map Grid.toRows)
private def box17503_13_gram567_run0 : Option (Grid 11) := box17503_13_gram567_run0Rows.map Grid.ofRows
private theorem box17503_13_gram567_run0_eq : (box17503_13_gram566_left.bind (run row17503Orientation.signs 8 0xa981a92121a021a99276a984918484a19781a0818031)) = box17503_13_gram567_run0 := by decide +kernel

private def box17503_13_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram567_run0.bind (run row17503Orientation.signs 3 0xa981a92121a0))).map Grid.toRows)
private def box17503_13_gram567_run8 : Option (Grid 11) := box17503_13_gram567_run8Rows.map Grid.ofRows
private theorem box17503_13_gram567_run8_eq : (box17503_13_gram567_run0.bind (run row17503Orientation.signs 3 0xa981a92121a0)) = box17503_13_gram567_run8 := by decide +kernel

private theorem box17503_13_gram567_run : box17503_13_gram566_left.bind (run row17503Orientation.signs 11 0xa981a92121a021a99276a984918484a19781a0818031) = box17503_13_gram567_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa981a92121a021a99276a984918484a19781a0818031 box17503_13_gram567_run0_eq (box17503_13_gram567_run8_eq)

def box17503_13_gram567 : Tree 11 := .close 11 0xa981a92121a021a99276a984918484a19781a0818031
private theorem box17503_13_gram567_checked : box17503_13_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram566_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram567_run (by decide +kernel)

private def box17503_13_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram566_right.bind (run row17503Orientation.signs 8 0x97a4976292a1a9817251a92121a051a89276a285918491a284a172a1a981a081803182a021a0))).map Grid.toRows)
private def box17503_13_gram568_run0 : Option (Grid 11) := box17503_13_gram568_run0Rows.map Grid.ofRows
private theorem box17503_13_gram568_run0_eq : (box17503_13_gram566_right.bind (run row17503Orientation.signs 8 0x97a4976292a1a9817251a92121a051a89276a285918491a284a172a1a981a081803182a021a0)) = box17503_13_gram568_run0 := by decide +kernel

private def box17503_13_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram568_run0.bind (run row17503Orientation.signs 8 0x97a4976292a1a9817251a92121a051a89276a2859184))).map Grid.toRows)
private def box17503_13_gram568_run8 : Option (Grid 11) := box17503_13_gram568_run8Rows.map Grid.ofRows
private theorem box17503_13_gram568_run8_eq : (box17503_13_gram568_run0.bind (run row17503Orientation.signs 8 0x97a4976292a1a9817251a92121a051a89276a2859184)) = box17503_13_gram568_run8 := by decide +kernel

private def box17503_13_gram568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram568_run8.bind (run row17503Orientation.signs 3 0x97a4976292a1))).map Grid.toRows)
private def box17503_13_gram568_run16 : Option (Grid 11) := box17503_13_gram568_run16Rows.map Grid.ofRows
private theorem box17503_13_gram568_run16_eq : (box17503_13_gram568_run8.bind (run row17503Orientation.signs 3 0x97a4976292a1)) = box17503_13_gram568_run16 := by decide +kernel

private theorem box17503_13_gram568_run : box17503_13_gram566_right.bind (run row17503Orientation.signs 19 0x97a4976292a1a9817251a92121a051a89276a285918491a284a172a1a981a081803182a021a0) = box17503_13_gram568_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x97a4976292a1a9817251a92121a051a89276a285918491a284a172a1a981a081803182a021a0 box17503_13_gram568_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x97a4976292a1a9817251a92121a051a89276a2859184 box17503_13_gram568_run8_eq (box17503_13_gram568_run16_eq))

def box17503_13_gram568 : Tree 11 := .close 19 0x97a4976292a1a9817251a92121a051a89276a285918491a284a172a1a981a081803182a021a0
private theorem box17503_13_gram568_checked : box17503_13_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram566_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram568_run (by decide +kernel)

def box17503_13_gram566 : Tree 11 := .split 21 0x927672a1a28582a021a0a28582a0a28582a0a28582a0a28582a0918375a1a25151a882a59384918484a1 1 8 (164169362333132) box17503_13_gram567 box17503_13_gram568
private theorem box17503_13_gram566_checked : box17503_13_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram565_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram566_run box17503_13_gram566_left_eq box17503_13_gram566_right_eq box17503_13_gram567_checked box17503_13_gram568_checked

private def box17503_13_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram565_right.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a28592a17251425182a021a0a980a285978182a0a285918375a140a1904182a051a8a08793849184708387a184a140a1a081))).map Grid.toRows)
private def box17503_13_gram569_run0 : Option (Grid 11) := box17503_13_gram569_run0Rows.map Grid.ofRows
private theorem box17503_13_gram569_run0_eq : (box17503_13_gram565_right.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a28592a17251425182a021a0a980a285978182a0a285918375a140a1904182a051a8a08793849184708387a184a140a1a081)) = box17503_13_gram569_run0 := by decide +kernel

private def box17503_13_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram569_run0.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a28592a17251425182a021a0a980a285978182a0a285918375a140a1904182a051a8))).map Grid.toRows)
private def box17503_13_gram569_run8 : Option (Grid 11) := box17503_13_gram569_run8Rows.map Grid.ofRows
private theorem box17503_13_gram569_run8_eq : (box17503_13_gram569_run0.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a28592a17251425182a021a0a980a285978182a0a285918375a140a1904182a051a8)) = box17503_13_gram569_run8 := by decide +kernel

private def box17503_13_gram569_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram569_run8.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a28592a17251425182a021a0a980a2859781))).map Grid.toRows)
private def box17503_13_gram569_run16 : Option (Grid 11) := box17503_13_gram569_run16Rows.map Grid.ofRows
private theorem box17503_13_gram569_run16_eq : (box17503_13_gram569_run8.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a28592a17251425182a021a0a980a2859781)) = box17503_13_gram569_run16 := by decide +kernel

private def box17503_13_gram569_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram569_run16.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a285))).map Grid.toRows)
private def box17503_13_gram569_run24 : Option (Grid 11) := box17503_13_gram569_run24Rows.map Grid.ofRows
private theorem box17503_13_gram569_run24_eq : (box17503_13_gram569_run16.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a285)) = box17503_13_gram569_run24 := by decide +kernel

private def box17503_13_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram569_run24.bind (run row17503Orientation.signs 1 0x8194))).map Grid.toRows)
private def box17503_13_gram569_run32 : Option (Grid 11) := box17503_13_gram569_run32Rows.map Grid.ofRows
private theorem box17503_13_gram569_run32_eq : (box17503_13_gram569_run24.bind (run row17503Orientation.signs 1 0x8194)) = box17503_13_gram569_run32 := by decide +kernel

private theorem box17503_13_gram569_run : box17503_13_gram565_right.bind (run row17503Orientation.signs 33 0x81949183934242a121a0324042989276a28592a17251425182a021a0a980a285978182a0a285918375a140a1904182a051a8a08793849184708387a184a140a1a081) = box17503_13_gram569_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x81949183934242a121a0324042989276a28592a17251425182a021a0a980a285978182a0a285918375a140a1904182a051a8a08793849184708387a184a140a1a081 box17503_13_gram569_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x81949183934242a121a0324042989276a28592a17251425182a021a0a980a285978182a0a285918375a140a1904182a051a8 box17503_13_gram569_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x81949183934242a121a0324042989276a28592a17251425182a021a0a980a2859781 box17503_13_gram569_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x81949183934242a121a0324042989276a285 box17503_13_gram569_run24_eq (box17503_13_gram569_run32_eq))))

def box17503_13_gram569 : Tree 11 := .close 33 0x81949183934242a121a0324042989276a28592a17251425182a021a0a980a285978182a0a285918375a140a1904182a051a8a08793849184708387a184a140a1a081
private theorem box17503_13_gram569_checked : box17503_13_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram565_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram569_run (by decide +kernel)

def box17503_13_gram565 : Tree 11 := .split 17 0xa2515187a08787a174a1745187a575a154a151a851839043438153a884a1a381a081 8 10 (-88835589508002) box17503_13_gram566 box17503_13_gram569
private theorem box17503_13_gram565_checked : box17503_13_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram564_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram565_run box17503_13_gram565_left_eq box17503_13_gram565_right_eq box17503_13_gram566_checked box17503_13_gram569_checked

private def box17503_13_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram564_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_13_gram570_run0 : Option (Grid 11) := box17503_13_gram570_run0Rows.map Grid.ofRows
private theorem box17503_13_gram570_run0_eq : (box17503_13_gram564_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_13_gram570_run0 := by decide +kernel

private theorem box17503_13_gram570_run : box17503_13_gram564_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_13_gram570_run0 :=
  box17503_13_gram570_run0_eq

private def box17503_13_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram570_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram570_left : Option (Grid 11) := box17503_13_gram570_leftRows.map Grid.ofRows
private theorem box17503_13_gram570_left_eq : splitChild? row17503Orientation.signs box17503_13_gram570_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram570_left := by decide +kernel

private def box17503_13_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram570_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram570_right : Option (Grid 11) := box17503_13_gram570_rightRows.map Grid.ofRows
private theorem box17503_13_gram570_right_eq : splitChild? row17503Orientation.signs box17503_13_gram570_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram570_right := by decide +kernel

private def box17503_13_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram570_left.bind (run row17503Orientation.signs 4 0x75a1a25151a882a5))).map Grid.toRows)
private def box17503_13_gram571_run0 : Option (Grid 11) := box17503_13_gram571_run0Rows.map Grid.ofRows
private theorem box17503_13_gram571_run0_eq : (box17503_13_gram570_left.bind (run row17503Orientation.signs 4 0x75a1a25151a882a5)) = box17503_13_gram571_run0 := by decide +kernel

private theorem box17503_13_gram571_run : box17503_13_gram570_left.bind (run row17503Orientation.signs 4 0x75a1a25151a882a5) = box17503_13_gram571_run0 :=
  box17503_13_gram571_run0_eq

private def box17503_13_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram571_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram571_left : Option (Grid 11) := box17503_13_gram571_leftRows.map Grid.ofRows
private theorem box17503_13_gram571_left_eq : splitChild? row17503Orientation.signs box17503_13_gram571_run0 0 0 1 8 (164169362333132) false = box17503_13_gram571_left := by decide +kernel

private def box17503_13_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram571_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram571_right : Option (Grid 11) := box17503_13_gram571_rightRows.map Grid.ofRows
private theorem box17503_13_gram571_right_eq : splitChild? row17503Orientation.signs box17503_13_gram571_run0 0 0 1 8 (164169362333132) true = box17503_13_gram571_right := by decide +kernel

private def box17503_13_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram571_left.bind (run row17503Orientation.signs 8 0x512021a99276a28597a1a981725182a0215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram572_run0 : Option (Grid 11) := box17503_13_gram572_run0Rows.map Grid.ofRows
private theorem box17503_13_gram572_run0_eq : (box17503_13_gram571_left.bind (run row17503Orientation.signs 8 0x512021a99276a28597a1a981725182a0215051a850a8918484a1a0818031)) = box17503_13_gram572_run0 := by decide +kernel

private def box17503_13_gram572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram572_run0.bind (run row17503Orientation.signs 7 0x512021a99276a28597a1a9817251))).map Grid.toRows)
private def box17503_13_gram572_run8 : Option (Grid 11) := box17503_13_gram572_run8Rows.map Grid.ofRows
private theorem box17503_13_gram572_run8_eq : (box17503_13_gram572_run0.bind (run row17503Orientation.signs 7 0x512021a99276a28597a1a9817251)) = box17503_13_gram572_run8 := by decide +kernel

private theorem box17503_13_gram572_run : box17503_13_gram571_left.bind (run row17503Orientation.signs 15 0x512021a99276a28597a1a981725182a0215051a850a8918484a1a0818031) = box17503_13_gram572_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x512021a99276a28597a1a981725182a0215051a850a8918484a1a0818031 box17503_13_gram572_run0_eq (box17503_13_gram572_run8_eq)

def box17503_13_gram572 : Tree 11 := .close 15 0x512021a99276a28597a1a981725182a0215051a850a8918484a1a0818031
private theorem box17503_13_gram572_checked : box17503_13_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram571_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram572_run (by decide +kernel)

private def box17503_13_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram571_right.bind (run row17503Orientation.signs 8 0x809490a2a9419180927691a2905292a172a121a0a9809276a285725182a021a0a28590849543904375a154a143814081903182a053a851a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_13_gram573_run0 : Option (Grid 11) := box17503_13_gram573_run0Rows.map Grid.ofRows
private theorem box17503_13_gram573_run0_eq : (box17503_13_gram571_right.bind (run row17503Orientation.signs 8 0x809490a2a9419180927691a2905292a172a121a0a9809276a285725182a021a0a28590849543904375a154a143814081903182a053a851a850a89384918484a14381a0818031)) = box17503_13_gram573_run0 := by decide +kernel

private def box17503_13_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram573_run0.bind (run row17503Orientation.signs 8 0x809490a2a9419180927691a2905292a172a121a0a9809276a285725182a021a0a28590849543904375a154a143814081903182a053a8))).map Grid.toRows)
private def box17503_13_gram573_run8 : Option (Grid 11) := box17503_13_gram573_run8Rows.map Grid.ofRows
private theorem box17503_13_gram573_run8_eq : (box17503_13_gram573_run0.bind (run row17503Orientation.signs 8 0x809490a2a9419180927691a2905292a172a121a0a9809276a285725182a021a0a28590849543904375a154a143814081903182a053a8)) = box17503_13_gram573_run8 := by decide +kernel

private def box17503_13_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram573_run8.bind (run row17503Orientation.signs 8 0x809490a2a9419180927691a2905292a172a121a0a9809276a285725182a021a0a28590849543))).map Grid.toRows)
private def box17503_13_gram573_run16 : Option (Grid 11) := box17503_13_gram573_run16Rows.map Grid.ofRows
private theorem box17503_13_gram573_run16_eq : (box17503_13_gram573_run8.bind (run row17503Orientation.signs 8 0x809490a2a9419180927691a2905292a172a121a0a9809276a285725182a021a0a28590849543)) = box17503_13_gram573_run16 := by decide +kernel

private def box17503_13_gram573_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram573_run16.bind (run row17503Orientation.signs 8 0x809490a2a9419180927691a2905292a172a121a0a980))).map Grid.toRows)
private def box17503_13_gram573_run24 : Option (Grid 11) := box17503_13_gram573_run24Rows.map Grid.ofRows
private theorem box17503_13_gram573_run24_eq : (box17503_13_gram573_run16.bind (run row17503Orientation.signs 8 0x809490a2a9419180927691a2905292a172a121a0a980)) = box17503_13_gram573_run24 := by decide +kernel

private def box17503_13_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram573_run24.bind (run row17503Orientation.signs 3 0x809490a2a941))).map Grid.toRows)
private def box17503_13_gram573_run32 : Option (Grid 11) := box17503_13_gram573_run32Rows.map Grid.ofRows
private theorem box17503_13_gram573_run32_eq : (box17503_13_gram573_run24.bind (run row17503Orientation.signs 3 0x809490a2a941)) = box17503_13_gram573_run32 := by decide +kernel

private theorem box17503_13_gram573_run : box17503_13_gram571_right.bind (run row17503Orientation.signs 35 0x809490a2a9419180927691a2905292a172a121a0a9809276a285725182a021a0a28590849543904375a154a143814081903182a053a851a850a89384918484a14381a0818031) = box17503_13_gram573_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x809490a2a9419180927691a2905292a172a121a0a9809276a285725182a021a0a28590849543904375a154a143814081903182a053a851a850a89384918484a14381a0818031 box17503_13_gram573_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x809490a2a9419180927691a2905292a172a121a0a9809276a285725182a021a0a28590849543904375a154a143814081903182a053a8 box17503_13_gram573_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2a9419180927691a2905292a172a121a0a9809276a285725182a021a0a28590849543 box17503_13_gram573_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2a9419180927691a2905292a172a121a0a980 box17503_13_gram573_run24_eq (box17503_13_gram573_run32_eq))))

def box17503_13_gram573 : Tree 11 := .close 35 0x809490a2a9419180927691a2905292a172a121a0a9809276a285725182a021a0a28590849543904375a154a143814081903182a053a851a850a89384918484a14381a0818031
private theorem box17503_13_gram573_checked : box17503_13_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram571_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram573_run (by decide +kernel)

def box17503_13_gram571 : Tree 11 := .split 4 0x75a1a25151a882a5 1 8 (164169362333132) box17503_13_gram572 box17503_13_gram573
private theorem box17503_13_gram571_checked : box17503_13_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram570_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram571_run box17503_13_gram571_left_eq box17503_13_gram571_right_eq box17503_13_gram572_checked box17503_13_gram573_checked

private def box17503_13_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram570_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a187a575a1a25151a8a081))).map Grid.toRows)
private def box17503_13_gram574_run0 : Option (Grid 11) := box17503_13_gram574_run0Rows.map Grid.ofRows
private theorem box17503_13_gram574_run0_eq : (box17503_13_gram570_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a187a575a1a25151a8a081)) = box17503_13_gram574_run0 := by decide +kernel

private def box17503_13_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram574_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram574_run8 : Option (Grid 11) := box17503_13_gram574_run8Rows.map Grid.ofRows
private theorem box17503_13_gram574_run8_eq : (box17503_13_gram574_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_13_gram574_run8 := by decide +kernel

private def box17503_13_gram574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram574_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_13_gram574_run16 : Option (Grid 11) := box17503_13_gram574_run16Rows.map Grid.ofRows
private theorem box17503_13_gram574_run16_eq : (box17503_13_gram574_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_13_gram574_run16 := by decide +kernel

private theorem box17503_13_gram574_run : box17503_13_gram570_right.bind (run row17503Orientation.signs 19 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a187a575a1a25151a8a081) = box17503_13_gram574_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a187a575a1a25151a8a081 box17503_13_gram574_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285 box17503_13_gram574_run8_eq (box17503_13_gram574_run16_eq))

private def box17503_13_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram574_run16 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram574_left : Option (Grid 11) := box17503_13_gram574_leftRows.map Grid.ofRows
private theorem box17503_13_gram574_left_eq : splitChild? row17503Orientation.signs box17503_13_gram574_run16 0 0 1 8 (164169362333132) false = box17503_13_gram574_left := by decide +kernel

private def box17503_13_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram574_run16 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram574_right : Option (Grid 11) := box17503_13_gram574_rightRows.map Grid.ofRows
private theorem box17503_13_gram574_right_eq : splitChild? row17503Orientation.signs box17503_13_gram574_run16 0 0 1 8 (164169362333132) true = box17503_13_gram574_right := by decide +kernel

private def box17503_13_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram574_left.bind (run row17503Orientation.signs 8 0x927692a1a9819781725121a051a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_13_gram575_run0 : Option (Grid 11) := box17503_13_gram575_run0Rows.map Grid.ofRows
private theorem box17503_13_gram575_run0_eq : (box17503_13_gram574_left.bind (run row17503Orientation.signs 8 0x927692a1a9819781725121a051a8918487a184a1a0818031)) = box17503_13_gram575_run0 := by decide +kernel

private def box17503_13_gram575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram575_run0.bind (run row17503Orientation.signs 4 0x927692a1a9819781))).map Grid.toRows)
private def box17503_13_gram575_run8 : Option (Grid 11) := box17503_13_gram575_run8Rows.map Grid.ofRows
private theorem box17503_13_gram575_run8_eq : (box17503_13_gram575_run0.bind (run row17503Orientation.signs 4 0x927692a1a9819781)) = box17503_13_gram575_run8 := by decide +kernel

private theorem box17503_13_gram575_run : box17503_13_gram574_left.bind (run row17503Orientation.signs 12 0x927692a1a9819781725121a051a8918487a184a1a0818031) = box17503_13_gram575_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927692a1a9819781725121a051a8918487a184a1a0818031 box17503_13_gram575_run0_eq (box17503_13_gram575_run8_eq)

def box17503_13_gram575 : Tree 11 := .close 12 0x927692a1a9819781725121a051a8918487a184a1a0818031
private theorem box17503_13_gram575_checked : box17503_13_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram574_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram575_run (by decide +kernel)

private def box17503_13_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram574_right.bind (run row17503Orientation.signs 8 0x8094905292a1a92121a09276a285954354a1a98197819381438140817251903182a021a053a891a851a850a8a285918484a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_13_gram576_run0 : Option (Grid 11) := box17503_13_gram576_run0Rows.map Grid.ofRows
private theorem box17503_13_gram576_run0_eq : (box17503_13_gram574_right.bind (run row17503Orientation.signs 8 0x8094905292a1a92121a09276a285954354a1a98197819381438140817251903182a021a053a891a851a850a8a285918484a1a3819381a081803182a0)) = box17503_13_gram576_run0 := by decide +kernel

private def box17503_13_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram576_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a92121a09276a285954354a1a98197819381438140817251903182a021a053a891a851a850a8))).map Grid.toRows)
private def box17503_13_gram576_run8 : Option (Grid 11) := box17503_13_gram576_run8Rows.map Grid.ofRows
private theorem box17503_13_gram576_run8_eq : (box17503_13_gram576_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a92121a09276a285954354a1a98197819381438140817251903182a021a053a891a851a850a8)) = box17503_13_gram576_run8 := by decide +kernel

private def box17503_13_gram576_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram576_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a92121a09276a285954354a1a9819781938143814081))).map Grid.toRows)
private def box17503_13_gram576_run16 : Option (Grid 11) := box17503_13_gram576_run16Rows.map Grid.ofRows
private theorem box17503_13_gram576_run16_eq : (box17503_13_gram576_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a92121a09276a285954354a1a9819781938143814081)) = box17503_13_gram576_run16 := by decide +kernel

private def box17503_13_gram576_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram576_run16.bind (run row17503Orientation.signs 6 0x8094905292a1a92121a09276))).map Grid.toRows)
private def box17503_13_gram576_run24 : Option (Grid 11) := box17503_13_gram576_run24Rows.map Grid.ofRows
private theorem box17503_13_gram576_run24_eq : (box17503_13_gram576_run16.bind (run row17503Orientation.signs 6 0x8094905292a1a92121a09276)) = box17503_13_gram576_run24 := by decide +kernel

private theorem box17503_13_gram576_run : box17503_13_gram574_right.bind (run row17503Orientation.signs 30 0x8094905292a1a92121a09276a285954354a1a98197819381438140817251903182a021a053a891a851a850a8a285918484a1a3819381a081803182a0) = box17503_13_gram576_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8094905292a1a92121a09276a285954354a1a98197819381438140817251903182a021a053a891a851a850a8a285918484a1a3819381a081803182a0 box17503_13_gram576_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8094905292a1a92121a09276a285954354a1a98197819381438140817251903182a021a053a891a851a850a8 box17503_13_gram576_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905292a1a92121a09276a285954354a1a9819781938143814081 box17503_13_gram576_run16_eq (box17503_13_gram576_run24_eq)))

def box17503_13_gram576 : Tree 11 := .close 30 0x8094905292a1a92121a09276a285954354a1a98197819381438140817251903182a021a053a891a851a850a8a285918484a1a3819381a081803182a0
private theorem box17503_13_gram576_checked : box17503_13_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram574_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram576_run (by decide +kernel)

def box17503_13_gram574 : Tree 11 := .split 19 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a187a575a1a25151a8a081 1 8 (164169362333132) box17503_13_gram575 box17503_13_gram576
private theorem box17503_13_gram574_checked : box17503_13_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram570_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram574_run box17503_13_gram574_left_eq box17503_13_gram574_right_eq box17503_13_gram575_checked box17503_13_gram576_checked

def box17503_13_gram570 : Tree 11 := .split 1 0x51a4 8 10 (-88835589508002) box17503_13_gram571 box17503_13_gram574
private theorem box17503_13_gram570_checked : box17503_13_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram564_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram570_run box17503_13_gram570_left_eq box17503_13_gram570_right_eq box17503_13_gram571_checked box17503_13_gram574_checked

def box17503_13_gram564 : Tree 11 := .split 3 0xa083a3818031 1 10 (88835589508000) box17503_13_gram565 box17503_13_gram570
theorem box17503_13_gram564_checked : box17503_13_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram563_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram564_run box17503_13_gram564_left_eq box17503_13_gram564_right_eq box17503_13_gram565_checked box17503_13_gram570_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
