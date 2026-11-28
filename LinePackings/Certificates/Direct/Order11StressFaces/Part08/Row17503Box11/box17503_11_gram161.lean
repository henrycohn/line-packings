module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram161_run : box17503_11_gram160_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram160_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram160_left

private def box17503_11_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram160_left 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram161_left : Option (Grid 11) := box17503_11_gram161_leftRows.map Grid.ofRows
private theorem box17503_11_gram161_left_eq : splitChild? row17503Orientation.signs box17503_11_gram160_left 0 0 8 10 (-174423483979418) false = box17503_11_gram161_left := by decide +kernel

private def box17503_11_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram160_left 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram161_right : Option (Grid 11) := box17503_11_gram161_rightRows.map Grid.ofRows
private theorem box17503_11_gram161_right_eq : splitChild? row17503Orientation.signs box17503_11_gram160_left 0 0 8 10 (-174423483979418) true = box17503_11_gram161_right := by decide +kernel

private def box17503_11_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram161_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_11_gram162_run0 : Option (Grid 11) := box17503_11_gram162_run0Rows.map Grid.ofRows
private theorem box17503_11_gram162_run0_eq : (box17503_11_gram161_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_11_gram162_run0 := by decide +kernel

private theorem box17503_11_gram162_run : box17503_11_gram161_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_11_gram162_run0 :=
  box17503_11_gram162_run0_eq

private def box17503_11_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram162_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram162_left : Option (Grid 11) := box17503_11_gram162_leftRows.map Grid.ofRows
private theorem box17503_11_gram162_left_eq : splitChild? row17503Orientation.signs box17503_11_gram162_run0 0 0 1 8 (126722505192529) false = box17503_11_gram162_left := by decide +kernel

private def box17503_11_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram162_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram162_right : Option (Grid 11) := box17503_11_gram162_rightRows.map Grid.ofRows
private theorem box17503_11_gram162_right_eq : splitChild? row17503Orientation.signs box17503_11_gram162_run0 0 0 1 8 (126722505192529) true = box17503_11_gram162_right := by decide +kernel

private def box17503_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram162_left.bind (run row17503Orientation.signs 8 0xa98090a1a0419041a9849184908484a1a08140818031))).map Grid.toRows)
private def box17503_11_gram163_run0 : Option (Grid 11) := box17503_11_gram163_run0Rows.map Grid.ofRows
private theorem box17503_11_gram163_run0_eq : (box17503_11_gram162_left.bind (run row17503Orientation.signs 8 0xa98090a1a0419041a9849184908484a1a08140818031)) = box17503_11_gram163_run0 := by decide +kernel

private def box17503_11_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram163_run0.bind (run row17503Orientation.signs 3 0xa98090a1a041))).map Grid.toRows)
private def box17503_11_gram163_run8 : Option (Grid 11) := box17503_11_gram163_run8Rows.map Grid.ofRows
private theorem box17503_11_gram163_run8_eq : (box17503_11_gram163_run0.bind (run row17503Orientation.signs 3 0xa98090a1a041)) = box17503_11_gram163_run8 := by decide +kernel

private theorem box17503_11_gram163_run : box17503_11_gram162_left.bind (run row17503Orientation.signs 11 0xa98090a1a0419041a9849184908484a1a08140818031) = box17503_11_gram163_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa98090a1a0419041a9849184908484a1a08140818031 box17503_11_gram163_run0_eq (box17503_11_gram163_run8_eq)

private def box17503_11_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram163_run8 0 0 1 10 (62136645636465) false).map Grid.toRows)
private def box17503_11_gram163_left : Option (Grid 11) := box17503_11_gram163_leftRows.map Grid.ofRows
private theorem box17503_11_gram163_left_eq : splitChild? row17503Orientation.signs box17503_11_gram163_run8 0 0 1 10 (62136645636465) false = box17503_11_gram163_left := by decide +kernel

private def box17503_11_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram163_run8 0 0 1 10 (62136645636465) true).map Grid.toRows)
private def box17503_11_gram163_right : Option (Grid 11) := box17503_11_gram163_rightRows.map Grid.ofRows
private theorem box17503_11_gram163_right_eq : splitChild? row17503Orientation.signs box17503_11_gram163_run8 0 0 1 10 (62136645636465) true = box17503_11_gram163_right := by decide +kernel

private def box17503_11_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram163_left.bind (run row17503Orientation.signs 4 0x518353a8a041a310))).map Grid.toRows)
private def box17503_11_gram164_run0 : Option (Grid 11) := box17503_11_gram164_run0Rows.map Grid.ofRows
private theorem box17503_11_gram164_run0_eq : (box17503_11_gram163_left.bind (run row17503Orientation.signs 4 0x518353a8a041a310)) = box17503_11_gram164_run0 := by decide +kernel

private theorem box17503_11_gram164_run : box17503_11_gram163_left.bind (run row17503Orientation.signs 4 0x518353a8a041a310) = box17503_11_gram164_run0 :=
  box17503_11_gram164_run0_eq

private def box17503_11_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram164_run0 0 0 8 10 (-186899799350857) false).map Grid.toRows)
private def box17503_11_gram164_left : Option (Grid 11) := box17503_11_gram164_leftRows.map Grid.ofRows
private theorem box17503_11_gram164_left_eq : splitChild? row17503Orientation.signs box17503_11_gram164_run0 0 0 8 10 (-186899799350857) false = box17503_11_gram164_left := by decide +kernel

private def box17503_11_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram164_run0 0 0 8 10 (-186899799350857) true).map Grid.toRows)
private def box17503_11_gram164_right : Option (Grid 11) := box17503_11_gram164_rightRows.map Grid.ofRows
private theorem box17503_11_gram164_right_eq : splitChild? row17503Orientation.signs box17503_11_gram164_run0 0 0 8 10 (-186899799350857) true = box17503_11_gram164_right := by decide +kernel

private def box17503_11_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram164_left.bind (run row17503Orientation.signs 8 0xa096a0855062605260a1a671657161a9a69797a691a4619475a1a98064a975a851a850a8908497a187a190a1a08184a0a980))).map Grid.toRows)
private def box17503_11_gram165_run0 : Option (Grid 11) := box17503_11_gram165_run0Rows.map Grid.ofRows
private theorem box17503_11_gram165_run0_eq : (box17503_11_gram164_left.bind (run row17503Orientation.signs 8 0xa096a0855062605260a1a671657161a9a69797a691a4619475a1a98064a975a851a850a8908497a187a190a1a08184a0a980)) = box17503_11_gram165_run0 := by decide +kernel

private def box17503_11_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram165_run0.bind (run row17503Orientation.signs 8 0xa096a0855062605260a1a671657161a9a69797a691a4619475a1a98064a975a851a8))).map Grid.toRows)
private def box17503_11_gram165_run8 : Option (Grid 11) := box17503_11_gram165_run8Rows.map Grid.ofRows
private theorem box17503_11_gram165_run8_eq : (box17503_11_gram165_run0.bind (run row17503Orientation.signs 8 0xa096a0855062605260a1a671657161a9a69797a691a4619475a1a98064a975a851a8)) = box17503_11_gram165_run8 := by decide +kernel

private def box17503_11_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram165_run8.bind (run row17503Orientation.signs 8 0xa096a0855062605260a1a671657161a9a697))).map Grid.toRows)
private def box17503_11_gram165_run16 : Option (Grid 11) := box17503_11_gram165_run16Rows.map Grid.ofRows
private theorem box17503_11_gram165_run16_eq : (box17503_11_gram165_run8.bind (run row17503Orientation.signs 8 0xa096a0855062605260a1a671657161a9a697)) = box17503_11_gram165_run16 := by decide +kernel

private def box17503_11_gram165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram165_run16.bind (run row17503Orientation.signs 1 0xa096))).map Grid.toRows)
private def box17503_11_gram165_run24 : Option (Grid 11) := box17503_11_gram165_run24Rows.map Grid.ofRows
private theorem box17503_11_gram165_run24_eq : (box17503_11_gram165_run16.bind (run row17503Orientation.signs 1 0xa096)) = box17503_11_gram165_run24 := by decide +kernel

private theorem box17503_11_gram165_run : box17503_11_gram164_left.bind (run row17503Orientation.signs 25 0xa096a0855062605260a1a671657161a9a69797a691a4619475a1a98064a975a851a850a8908497a187a190a1a08184a0a980) = box17503_11_gram165_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa096a0855062605260a1a671657161a9a69797a691a4619475a1a98064a975a851a850a8908497a187a190a1a08184a0a980 box17503_11_gram165_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa096a0855062605260a1a671657161a9a69797a691a4619475a1a98064a975a851a8 box17503_11_gram165_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa096a0855062605260a1a671657161a9a697 box17503_11_gram165_run16_eq (box17503_11_gram165_run24_eq)))

def box17503_11_gram165 : Tree 11 := .close 25 0xa096a0855062605260a1a671657161a9a69797a691a4619475a1a98064a975a851a850a8908497a187a190a1a08184a0a980
private theorem box17503_11_gram165_checked : box17503_11_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram164_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram165_run (by decide +kernel)

private def box17503_11_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram164_right.bind (run row17503Orientation.signs 8 0x9276728597a192a182a1a251a9802180215050a850a2a05275a1a25175a851a850a887a1a081))).map Grid.toRows)
private def box17503_11_gram166_run0 : Option (Grid 11) := box17503_11_gram166_run0Rows.map Grid.ofRows
private theorem box17503_11_gram166_run0_eq : (box17503_11_gram164_right.bind (run row17503Orientation.signs 8 0x9276728597a192a182a1a251a9802180215050a850a2a05275a1a25175a851a850a887a1a081)) = box17503_11_gram166_run0 := by decide +kernel

private def box17503_11_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram166_run0.bind (run row17503Orientation.signs 8 0x9276728597a192a182a1a251a9802180215050a850a2))).map Grid.toRows)
private def box17503_11_gram166_run8 : Option (Grid 11) := box17503_11_gram166_run8Rows.map Grid.ofRows
private theorem box17503_11_gram166_run8_eq : (box17503_11_gram166_run0.bind (run row17503Orientation.signs 8 0x9276728597a192a182a1a251a9802180215050a850a2)) = box17503_11_gram166_run8 := by decide +kernel

private def box17503_11_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram166_run8.bind (run row17503Orientation.signs 3 0x9276728597a1))).map Grid.toRows)
private def box17503_11_gram166_run16 : Option (Grid 11) := box17503_11_gram166_run16Rows.map Grid.ofRows
private theorem box17503_11_gram166_run16_eq : (box17503_11_gram166_run8.bind (run row17503Orientation.signs 3 0x9276728597a1)) = box17503_11_gram166_run16 := by decide +kernel

private theorem box17503_11_gram166_run : box17503_11_gram164_right.bind (run row17503Orientation.signs 19 0x9276728597a192a182a1a251a9802180215050a850a2a05275a1a25175a851a850a887a1a081) = box17503_11_gram166_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9276728597a192a182a1a251a9802180215050a850a2a05275a1a25175a851a850a887a1a081 box17503_11_gram166_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9276728597a192a182a1a251a9802180215050a850a2 box17503_11_gram166_run8_eq (box17503_11_gram166_run16_eq))

def box17503_11_gram166 : Tree 11 := .close 19 0x9276728597a192a182a1a251a9802180215050a850a2a05275a1a25175a851a850a887a1a081
private theorem box17503_11_gram166_checked : box17503_11_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram164_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram166_run (by decide +kernel)

def box17503_11_gram164 : Tree 11 := .split 4 0x518353a8a041a310 8 10 (-186899799350857) box17503_11_gram165 box17503_11_gram166
private theorem box17503_11_gram164_checked : box17503_11_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram163_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram164_run box17503_11_gram164_left_eq box17503_11_gram164_right_eq box17503_11_gram165_checked box17503_11_gram166_checked

private def box17503_11_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram163_right.bind (run row17503Orientation.signs 4 0x518353a8a31097a1))).map Grid.toRows)
private def box17503_11_gram167_run0 : Option (Grid 11) := box17503_11_gram167_run0Rows.map Grid.ofRows
private theorem box17503_11_gram167_run0_eq : (box17503_11_gram163_right.bind (run row17503Orientation.signs 4 0x518353a8a31097a1)) = box17503_11_gram167_run0 := by decide +kernel

private theorem box17503_11_gram167_run : box17503_11_gram163_right.bind (run row17503Orientation.signs 4 0x518353a8a31097a1) = box17503_11_gram167_run0 :=
  box17503_11_gram167_run0_eq

private def box17503_11_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram167_run0 0 0 8 10 (-186899799350857) false).map Grid.toRows)
private def box17503_11_gram167_left : Option (Grid 11) := box17503_11_gram167_leftRows.map Grid.ofRows
private theorem box17503_11_gram167_left_eq : splitChild? row17503Orientation.signs box17503_11_gram167_run0 0 0 8 10 (-186899799350857) false = box17503_11_gram167_left := by decide +kernel

private def box17503_11_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram167_run0 0 0 8 10 (-186899799350857) true).map Grid.toRows)
private def box17503_11_gram167_right : Option (Grid 11) := box17503_11_gram167_rightRows.map Grid.ofRows
private theorem box17503_11_gram167_right_eq : splitChild? row17503Orientation.signs box17503_11_gram167_run0 0 0 8 10 (-186899799350857) true = box17503_11_gram167_right := by decide +kernel

private def box17503_11_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram167_left.bind (run row17503Orientation.signs 8 0xa0855062657161a960a975a1a67161a951a8a6976194518390a1a98064a975a853a891a850a8a38487a190a1a3814381a08184a0a980))).map Grid.toRows)
private def box17503_11_gram168_run0 : Option (Grid 11) := box17503_11_gram168_run0Rows.map Grid.ofRows
private theorem box17503_11_gram168_run0_eq : (box17503_11_gram167_left.bind (run row17503Orientation.signs 8 0xa0855062657161a960a975a1a67161a951a8a6976194518390a1a98064a975a853a891a850a8a38487a190a1a3814381a08184a0a980)) = box17503_11_gram168_run0 := by decide +kernel

private def box17503_11_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram168_run0.bind (run row17503Orientation.signs 8 0xa0855062657161a960a975a1a67161a951a8a6976194518390a1a98064a975a853a891a850a8))).map Grid.toRows)
private def box17503_11_gram168_run8 : Option (Grid 11) := box17503_11_gram168_run8Rows.map Grid.ofRows
private theorem box17503_11_gram168_run8_eq : (box17503_11_gram168_run0.bind (run row17503Orientation.signs 8 0xa0855062657161a960a975a1a67161a951a8a6976194518390a1a98064a975a853a891a850a8)) = box17503_11_gram168_run8 := by decide +kernel

private def box17503_11_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram168_run8.bind (run row17503Orientation.signs 8 0xa0855062657161a960a975a1a67161a951a8a6976194))).map Grid.toRows)
private def box17503_11_gram168_run16 : Option (Grid 11) := box17503_11_gram168_run16Rows.map Grid.ofRows
private theorem box17503_11_gram168_run16_eq : (box17503_11_gram168_run8.bind (run row17503Orientation.signs 8 0xa0855062657161a960a975a1a67161a951a8a6976194)) = box17503_11_gram168_run16 := by decide +kernel

private def box17503_11_gram168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram168_run16.bind (run row17503Orientation.signs 3 0xa08550626571))).map Grid.toRows)
private def box17503_11_gram168_run24 : Option (Grid 11) := box17503_11_gram168_run24Rows.map Grid.ofRows
private theorem box17503_11_gram168_run24_eq : (box17503_11_gram168_run16.bind (run row17503Orientation.signs 3 0xa08550626571)) = box17503_11_gram168_run24 := by decide +kernel

private theorem box17503_11_gram168_run : box17503_11_gram167_left.bind (run row17503Orientation.signs 27 0xa0855062657161a960a975a1a67161a951a8a6976194518390a1a98064a975a853a891a850a8a38487a190a1a3814381a08184a0a980) = box17503_11_gram168_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa0855062657161a960a975a1a67161a951a8a6976194518390a1a98064a975a853a891a850a8a38487a190a1a3814381a08184a0a980 box17503_11_gram168_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa0855062657161a960a975a1a67161a951a8a6976194518390a1a98064a975a853a891a850a8 box17503_11_gram168_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa0855062657161a960a975a1a67161a951a8a6976194 box17503_11_gram168_run16_eq (box17503_11_gram168_run24_eq)))

def box17503_11_gram168 : Tree 11 := .close 27 0xa0855062657161a960a975a1a67161a951a8a6976194518390a1a98064a975a853a891a850a8a38487a190a1a3814381a08184a0a980
private theorem box17503_11_gram168_checked : box17503_11_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram167_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram168_run (by decide +kernel)

private def box17503_11_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram167_right.bind (run row17503Orientation.signs 8 0xa98087a582a5918475a1a25184a075a851a8a081))).map Grid.toRows)
private def box17503_11_gram169_run0 : Option (Grid 11) := box17503_11_gram169_run0Rows.map Grid.ofRows
private theorem box17503_11_gram169_run0_eq : (box17503_11_gram167_right.bind (run row17503Orientation.signs 8 0xa98087a582a5918475a1a25184a075a851a8a081)) = box17503_11_gram169_run0 := by decide +kernel

private def box17503_11_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram169_run0.bind (run row17503Orientation.signs 2 0xa98087a5))).map Grid.toRows)
private def box17503_11_gram169_run8 : Option (Grid 11) := box17503_11_gram169_run8Rows.map Grid.ofRows
private theorem box17503_11_gram169_run8_eq : (box17503_11_gram169_run0.bind (run row17503Orientation.signs 2 0xa98087a5)) = box17503_11_gram169_run8 := by decide +kernel

private theorem box17503_11_gram169_run : box17503_11_gram167_right.bind (run row17503Orientation.signs 10 0xa98087a582a5918475a1a25184a075a851a8a081) = box17503_11_gram169_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa98087a582a5918475a1a25184a075a851a8a081 box17503_11_gram169_run0_eq (box17503_11_gram169_run8_eq)

private def box17503_11_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram169_run8 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram169_left : Option (Grid 11) := box17503_11_gram169_leftRows.map Grid.ofRows
private theorem box17503_11_gram169_left_eq : splitChild? row17503Orientation.signs box17503_11_gram169_run8 0 0 1 8 (114613570270901) false = box17503_11_gram169_left := by decide +kernel

private def box17503_11_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram169_run8 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram169_right : Option (Grid 11) := box17503_11_gram169_rightRows.map Grid.ofRows
private theorem box17503_11_gram169_right_eq : splitChild? row17503Orientation.signs box17503_11_gram169_run8 0 0 1 8 (114613570270901) true = box17503_11_gram169_right := by decide +kernel

private def box17503_11_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram169_left.bind (run row17503Orientation.signs 7 0x9276728587a192a182a1a2512180))).map Grid.toRows)
private def box17503_11_gram170_run0 : Option (Grid 11) := box17503_11_gram170_run0Rows.map Grid.ofRows
private theorem box17503_11_gram170_run0_eq : (box17503_11_gram169_left.bind (run row17503Orientation.signs 7 0x9276728587a192a182a1a2512180)) = box17503_11_gram170_run0 := by decide +kernel

private theorem box17503_11_gram170_run : box17503_11_gram169_left.bind (run row17503Orientation.signs 7 0x9276728587a192a182a1a2512180) = box17503_11_gram170_run0 :=
  box17503_11_gram170_run0_eq

def box17503_11_gram170 : Tree 11 := .close 7 0x9276728587a192a182a1a2512180
private theorem box17503_11_gram170_checked : box17503_11_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram169_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram170_run (by decide +kernel)

private def box17503_11_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram169_right.bind (run row17503Orientation.signs 7 0x927692a172a1a251218051a88031))).map Grid.toRows)
private def box17503_11_gram171_run0 : Option (Grid 11) := box17503_11_gram171_run0Rows.map Grid.ofRows
private theorem box17503_11_gram171_run0_eq : (box17503_11_gram169_right.bind (run row17503Orientation.signs 7 0x927692a172a1a251218051a88031)) = box17503_11_gram171_run0 := by decide +kernel

private theorem box17503_11_gram171_run : box17503_11_gram169_right.bind (run row17503Orientation.signs 7 0x927692a172a1a251218051a88031) = box17503_11_gram171_run0 :=
  box17503_11_gram171_run0_eq

def box17503_11_gram171 : Tree 11 := .close 7 0x927692a172a1a251218051a88031
private theorem box17503_11_gram171_checked : box17503_11_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram169_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram171_run (by decide +kernel)

def box17503_11_gram169 : Tree 11 := .split 10 0xa98087a582a5918475a1a25184a075a851a8a081 1 8 (114613570270901) box17503_11_gram170 box17503_11_gram171
private theorem box17503_11_gram169_checked : box17503_11_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram167_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram169_run box17503_11_gram169_left_eq box17503_11_gram169_right_eq box17503_11_gram170_checked box17503_11_gram171_checked

def box17503_11_gram167 : Tree 11 := .split 4 0x518353a8a31097a1 8 10 (-186899799350857) box17503_11_gram168 box17503_11_gram169
private theorem box17503_11_gram167_checked : box17503_11_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram163_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram167_run box17503_11_gram167_left_eq box17503_11_gram167_right_eq box17503_11_gram168_checked box17503_11_gram169_checked

def box17503_11_gram163 : Tree 11 := .split 11 0xa98090a1a0419041a9849184908484a1a08140818031 1 10 (62136645636465) box17503_11_gram164 box17503_11_gram167
private theorem box17503_11_gram163_checked : box17503_11_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram162_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram163_run box17503_11_gram163_left_eq box17503_11_gram163_right_eq box17503_11_gram164_checked box17503_11_gram167_checked

private def box17503_11_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram162_right.bind (run row17503Orientation.signs 8 0xa980908190a14031a98090a14381a041403191a8908384a1a98193814381a0818031))).map Grid.toRows)
private def box17503_11_gram172_run0 : Option (Grid 11) := box17503_11_gram172_run0Rows.map Grid.ofRows
private theorem box17503_11_gram172_run0_eq : (box17503_11_gram162_right.bind (run row17503Orientation.signs 8 0xa980908190a14031a98090a14381a041403191a8908384a1a98193814381a0818031)) = box17503_11_gram172_run0 := by decide +kernel

private def box17503_11_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram172_run0.bind (run row17503Orientation.signs 8 0xa980908190a14031a98090a14381a0414031))).map Grid.toRows)
private def box17503_11_gram172_run8 : Option (Grid 11) := box17503_11_gram172_run8Rows.map Grid.ofRows
private theorem box17503_11_gram172_run8_eq : (box17503_11_gram172_run0.bind (run row17503Orientation.signs 8 0xa980908190a14031a98090a14381a0414031)) = box17503_11_gram172_run8 := by decide +kernel

private def box17503_11_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram172_run8.bind (run row17503Orientation.signs 1 0xa980))).map Grid.toRows)
private def box17503_11_gram172_run16 : Option (Grid 11) := box17503_11_gram172_run16Rows.map Grid.ofRows
private theorem box17503_11_gram172_run16_eq : (box17503_11_gram172_run8.bind (run row17503Orientation.signs 1 0xa980)) = box17503_11_gram172_run16 := by decide +kernel

private theorem box17503_11_gram172_run : box17503_11_gram162_right.bind (run row17503Orientation.signs 17 0xa980908190a14031a98090a14381a041403191a8908384a1a98193814381a0818031) = box17503_11_gram172_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa980908190a14031a98090a14381a041403191a8908384a1a98193814381a0818031 box17503_11_gram172_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa980908190a14031a98090a14381a0414031 box17503_11_gram172_run8_eq (box17503_11_gram172_run16_eq))

private def box17503_11_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram172_run16 0 0 1 10 (62136645636465) false).map Grid.toRows)
private def box17503_11_gram172_left : Option (Grid 11) := box17503_11_gram172_leftRows.map Grid.ofRows
private theorem box17503_11_gram172_left_eq : splitChild? row17503Orientation.signs box17503_11_gram172_run16 0 0 1 10 (62136645636465) false = box17503_11_gram172_left := by decide +kernel

private def box17503_11_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram172_run16 0 0 1 10 (62136645636465) true).map Grid.toRows)
private def box17503_11_gram172_right : Option (Grid 11) := box17503_11_gram172_rightRows.map Grid.ofRows
private theorem box17503_11_gram172_right_eq : splitChild? row17503Orientation.signs box17503_11_gram172_run16 0 0 1 10 (62136645636465) true = box17503_11_gram172_right := by decide +kernel

private def box17503_11_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram172_left.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a69797a66194a98064a990a1a0414031a980a69790a14381a980918497a184a190a1a041))).map Grid.toRows)
private def box17503_11_gram173_run0 : Option (Grid 11) := box17503_11_gram173_run0Rows.map Grid.ofRows
private theorem box17503_11_gram173_run0_eq : (box17503_11_gram172_left.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a69797a66194a98064a990a1a0414031a980a69790a14381a980918497a184a190a1a041)) = box17503_11_gram173_run0 := by decide +kernel

private def box17503_11_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram173_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a69797a66194a98064a990a1a0414031a980a697))).map Grid.toRows)
private def box17503_11_gram173_run8 : Option (Grid 11) := box17503_11_gram173_run8Rows.map Grid.ofRows
private theorem box17503_11_gram173_run8_eq : (box17503_11_gram173_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a69797a66194a98064a990a1a0414031a980a697)) = box17503_11_gram173_run8 := by decide +kernel

private def box17503_11_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram173_run8.bind (run row17503Orientation.signs 7 0x61a9a67161a9a67161a9a69797a6))).map Grid.toRows)
private def box17503_11_gram173_run16 : Option (Grid 11) := box17503_11_gram173_run16Rows.map Grid.ofRows
private theorem box17503_11_gram173_run16_eq : (box17503_11_gram173_run8.bind (run row17503Orientation.signs 7 0x61a9a67161a9a67161a9a69797a6)) = box17503_11_gram173_run16 := by decide +kernel

private theorem box17503_11_gram173_run : box17503_11_gram172_left.bind (run row17503Orientation.signs 23 0x61a9a67161a9a67161a9a69797a66194a98064a990a1a0414031a980a69790a14381a980918497a184a190a1a041) = box17503_11_gram173_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x61a9a67161a9a67161a9a69797a66194a98064a990a1a0414031a980a69790a14381a980918497a184a190a1a041 box17503_11_gram173_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x61a9a67161a9a67161a9a69797a66194a98064a990a1a0414031a980a697 box17503_11_gram173_run8_eq (box17503_11_gram173_run16_eq))

private def box17503_11_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram173_run16 0 0 8 10 (-186899799350857) false).map Grid.toRows)
private def box17503_11_gram173_left : Option (Grid 11) := box17503_11_gram173_leftRows.map Grid.ofRows
private theorem box17503_11_gram173_left_eq : splitChild? row17503Orientation.signs box17503_11_gram173_run16 0 0 8 10 (-186899799350857) false = box17503_11_gram173_left := by decide +kernel

private def box17503_11_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram173_run16 0 0 8 10 (-186899799350857) true).map Grid.toRows)
private def box17503_11_gram173_right : Option (Grid 11) := box17503_11_gram173_rightRows.map Grid.ofRows
private theorem box17503_11_gram173_right_eq : splitChild? row17503Orientation.signs box17503_11_gram173_run16 0 0 8 10 (-186899799350857) true = box17503_11_gram173_right := by decide +kernel

private def box17503_11_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram173_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a991a851a850a8))).map Grid.toRows)
private def box17503_11_gram174_run0 : Option (Grid 11) := box17503_11_gram174_run0Rows.map Grid.ofRows
private theorem box17503_11_gram174_run0_eq : (box17503_11_gram173_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a991a851a850a8)) = box17503_11_gram174_run0 := by decide +kernel

private def box17503_11_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram174_run0.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_11_gram174_run8 : Option (Grid 11) := box17503_11_gram174_run8Rows.map Grid.ofRows
private theorem box17503_11_gram174_run8_eq : (box17503_11_gram174_run0.bind (run row17503Orientation.signs 1 0x6052)) = box17503_11_gram174_run8 := by decide +kernel

private theorem box17503_11_gram174_run : box17503_11_gram173_left.bind (run row17503Orientation.signs 9 0x605265a160a1a671512061a991a851a850a8) = box17503_11_gram174_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x605265a160a1a671512061a991a851a850a8 box17503_11_gram174_run0_eq (box17503_11_gram174_run8_eq)

def box17503_11_gram174 : Tree 11 := .close 9 0x605265a160a1a671512061a991a851a850a8
private theorem box17503_11_gram174_checked : box17503_11_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram173_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram174_run (by decide +kernel)

private def box17503_11_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram173_right.bind (run row17503Orientation.signs 8 0x80a5a085506265a160a1a671512061a951a850a8a081a671))).map Grid.toRows)
private def box17503_11_gram175_run0 : Option (Grid 11) := box17503_11_gram175_run0Rows.map Grid.ofRows
private theorem box17503_11_gram175_run0_eq : (box17503_11_gram173_right.bind (run row17503Orientation.signs 8 0x80a5a085506265a160a1a671512061a951a850a8a081a671)) = box17503_11_gram175_run0 := by decide +kernel

private def box17503_11_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram175_run0.bind (run row17503Orientation.signs 4 0x80a5a085506265a1))).map Grid.toRows)
private def box17503_11_gram175_run8 : Option (Grid 11) := box17503_11_gram175_run8Rows.map Grid.ofRows
private theorem box17503_11_gram175_run8_eq : (box17503_11_gram175_run0.bind (run row17503Orientation.signs 4 0x80a5a085506265a1)) = box17503_11_gram175_run8 := by decide +kernel

private theorem box17503_11_gram175_run : box17503_11_gram173_right.bind (run row17503Orientation.signs 12 0x80a5a085506265a160a1a671512061a951a850a8a081a671) = box17503_11_gram175_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x80a5a085506265a160a1a671512061a951a850a8a081a671 box17503_11_gram175_run0_eq (box17503_11_gram175_run8_eq)

def box17503_11_gram175 : Tree 11 := .close 12 0x80a5a085506265a160a1a671512061a951a850a8a081a671
private theorem box17503_11_gram175_checked : box17503_11_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram173_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram175_run (by decide +kernel)

def box17503_11_gram173 : Tree 11 := .split 23 0x61a9a67161a9a67161a9a69797a66194a98064a990a1a0414031a980a69790a14381a980918497a184a190a1a041 8 10 (-186899799350857) box17503_11_gram174 box17503_11_gram175
private theorem box17503_11_gram173_checked : box17503_11_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram172_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram173_run box17503_11_gram173_left_eq box17503_11_gram173_right_eq box17503_11_gram174_checked box17503_11_gram175_checked

private def box17503_11_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram172_right.bind (run row17503Orientation.signs 8 0x619464a921a090a1a341a0414031438191a8718387a184a1a081))).map Grid.toRows)
private def box17503_11_gram176_run0 : Option (Grid 11) := box17503_11_gram176_run0Rows.map Grid.ofRows
private theorem box17503_11_gram176_run0_eq : (box17503_11_gram172_right.bind (run row17503Orientation.signs 8 0x619464a921a090a1a341a0414031438191a8718387a184a1a081)) = box17503_11_gram176_run0 := by decide +kernel

private def box17503_11_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram176_run0.bind (run row17503Orientation.signs 5 0x619464a921a090a1a341))).map Grid.toRows)
private def box17503_11_gram176_run8 : Option (Grid 11) := box17503_11_gram176_run8Rows.map Grid.ofRows
private theorem box17503_11_gram176_run8_eq : (box17503_11_gram176_run0.bind (run row17503Orientation.signs 5 0x619464a921a090a1a341)) = box17503_11_gram176_run8 := by decide +kernel

private theorem box17503_11_gram176_run : box17503_11_gram172_right.bind (run row17503Orientation.signs 13 0x619464a921a090a1a341a0414031438191a8718387a184a1a081) = box17503_11_gram176_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x619464a921a090a1a341a0414031438191a8718387a184a1a081 box17503_11_gram176_run0_eq (box17503_11_gram176_run8_eq)

private def box17503_11_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram176_run8 0 0 8 10 (-186899799350857) false).map Grid.toRows)
private def box17503_11_gram176_left : Option (Grid 11) := box17503_11_gram176_leftRows.map Grid.ofRows
private theorem box17503_11_gram176_left_eq : splitChild? row17503Orientation.signs box17503_11_gram176_run8 0 0 8 10 (-186899799350857) false = box17503_11_gram176_left := by decide +kernel

private def box17503_11_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram176_run8 0 0 8 10 (-186899799350857) true).map Grid.toRows)
private def box17503_11_gram176_right : Option (Grid 11) := box17503_11_gram176_rightRows.map Grid.ofRows
private theorem box17503_11_gram176_right_eq : splitChild? row17503Orientation.signs box17503_11_gram176_run8 0 0 8 10 (-186899799350857) true = box17503_11_gram176_right := by decide +kernel

private def box17503_11_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram176_left.bind (run row17503Orientation.signs 8 0x312021a93298a296927682a5938497a192a172a19381a671a27121a061a991a8a6977296718397a187a184a192a1a081a980))).map Grid.toRows)
private def box17503_11_gram177_run0 : Option (Grid 11) := box17503_11_gram177_run0Rows.map Grid.ofRows
private theorem box17503_11_gram177_run0_eq : (box17503_11_gram176_left.bind (run row17503Orientation.signs 8 0x312021a93298a296927682a5938497a192a172a19381a671a27121a061a991a8a6977296718397a187a184a192a1a081a980)) = box17503_11_gram177_run0 := by decide +kernel

private def box17503_11_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram177_run0.bind (run row17503Orientation.signs 8 0x312021a93298a296927682a5938497a192a172a19381a671a27121a061a991a8a697))).map Grid.toRows)
private def box17503_11_gram177_run8 : Option (Grid 11) := box17503_11_gram177_run8Rows.map Grid.ofRows
private theorem box17503_11_gram177_run8_eq : (box17503_11_gram177_run0.bind (run row17503Orientation.signs 8 0x312021a93298a296927682a5938497a192a172a19381a671a27121a061a991a8a697)) = box17503_11_gram177_run8 := by decide +kernel

private def box17503_11_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram177_run8.bind (run row17503Orientation.signs 8 0x312021a93298a296927682a5938497a192a1))).map Grid.toRows)
private def box17503_11_gram177_run16 : Option (Grid 11) := box17503_11_gram177_run16Rows.map Grid.ofRows
private theorem box17503_11_gram177_run16_eq : (box17503_11_gram177_run8.bind (run row17503Orientation.signs 8 0x312021a93298a296927682a5938497a192a1)) = box17503_11_gram177_run16 := by decide +kernel

private def box17503_11_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram177_run16.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_11_gram177_run24 : Option (Grid 11) := box17503_11_gram177_run24Rows.map Grid.ofRows
private theorem box17503_11_gram177_run24_eq : (box17503_11_gram177_run16.bind (run row17503Orientation.signs 1 0x3120)) = box17503_11_gram177_run24 := by decide +kernel

private theorem box17503_11_gram177_run : box17503_11_gram176_left.bind (run row17503Orientation.signs 25 0x312021a93298a296927682a5938497a192a172a19381a671a27121a061a991a8a6977296718397a187a184a192a1a081a980) = box17503_11_gram177_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x312021a93298a296927682a5938497a192a172a19381a671a27121a061a991a8a6977296718397a187a184a192a1a081a980 box17503_11_gram177_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x312021a93298a296927682a5938497a192a172a19381a671a27121a061a991a8a697 box17503_11_gram177_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a93298a296927682a5938497a192a1 box17503_11_gram177_run16_eq (box17503_11_gram177_run24_eq)))

def box17503_11_gram177 : Tree 11 := .close 25 0x312021a93298a296927682a5938497a192a172a19381a671a27121a061a991a8a6977296718397a187a184a192a1a081a980
private theorem box17503_11_gram177_checked : box17503_11_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram176_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram177_run (by decide +kernel)

private def box17503_11_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram176_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_11_gram178_run0 : Option (Grid 11) := box17503_11_gram178_run0Rows.map Grid.ofRows
private theorem box17503_11_gram178_run0_eq : (box17503_11_gram176_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_11_gram178_run0 := by decide +kernel

private theorem box17503_11_gram178_run : box17503_11_gram176_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_11_gram178_run0 :=
  box17503_11_gram178_run0_eq

private def box17503_11_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram178_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram178_left : Option (Grid 11) := box17503_11_gram178_leftRows.map Grid.ofRows
private theorem box17503_11_gram178_left_eq : splitChild? row17503Orientation.signs box17503_11_gram178_run0 0 0 1 8 (138831440114157) false = box17503_11_gram178_left := by decide +kernel

private def box17503_11_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram178_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram178_right : Option (Grid 11) := box17503_11_gram178_rightRows.map Grid.ofRows
private theorem box17503_11_gram178_right_eq : splitChild? row17503Orientation.signs box17503_11_gram178_run0 0 0 1 8 (138831440114157) true = box17503_11_gram178_right := by decide +kernel

private def box17503_11_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram178_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a051a85183a0818031))).map Grid.toRows)
private def box17503_11_gram179_run0 : Option (Grid 11) := box17503_11_gram179_run0Rows.map Grid.ofRows
private theorem box17503_11_gram179_run0_eq : (box17503_11_gram178_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a051a85183a0818031)) = box17503_11_gram179_run0 := by decide +kernel

private def box17503_11_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram179_run0.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_11_gram179_run8 : Option (Grid 11) := box17503_11_gram179_run8Rows.map Grid.ofRows
private theorem box17503_11_gram179_run8_eq : (box17503_11_gram179_run0.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_11_gram179_run8 := by decide +kernel

private theorem box17503_11_gram179_run : box17503_11_gram178_left.bind (run row17503Orientation.signs 10 0x21a7729697a192a1a25121a051a85183a0818031) = box17503_11_gram179_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x21a7729697a192a1a25121a051a85183a0818031 box17503_11_gram179_run0_eq (box17503_11_gram179_run8_eq)

def box17503_11_gram179 : Tree 11 := .close 10 0x21a7729697a192a1a25121a051a85183a0818031
private theorem box17503_11_gram179_checked : box17503_11_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram178_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram179_run (by decide +kernel)

private def box17503_11_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram178_right.bind (run row17503Orientation.signs 8 0x75212180824072964296927697a175a192a172a142a021a0a980512091a851a850a8718387a184a1a0818031))).map Grid.toRows)
private def box17503_11_gram180_run0 : Option (Grid 11) := box17503_11_gram180_run0Rows.map Grid.ofRows
private theorem box17503_11_gram180_run0_eq : (box17503_11_gram178_right.bind (run row17503Orientation.signs 8 0x75212180824072964296927697a175a192a172a142a021a0a980512091a851a850a8718387a184a1a0818031)) = box17503_11_gram180_run0 := by decide +kernel

private def box17503_11_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram180_run0.bind (run row17503Orientation.signs 8 0x75212180824072964296927697a175a192a172a142a021a0a9805120))).map Grid.toRows)
private def box17503_11_gram180_run8 : Option (Grid 11) := box17503_11_gram180_run8Rows.map Grid.ofRows
private theorem box17503_11_gram180_run8_eq : (box17503_11_gram180_run0.bind (run row17503Orientation.signs 8 0x75212180824072964296927697a175a192a172a142a021a0a9805120)) = box17503_11_gram180_run8 := by decide +kernel

private def box17503_11_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram180_run8.bind (run row17503Orientation.signs 6 0x752121808240729642969276))).map Grid.toRows)
private def box17503_11_gram180_run16 : Option (Grid 11) := box17503_11_gram180_run16Rows.map Grid.ofRows
private theorem box17503_11_gram180_run16_eq : (box17503_11_gram180_run8.bind (run row17503Orientation.signs 6 0x752121808240729642969276)) = box17503_11_gram180_run16 := by decide +kernel

private theorem box17503_11_gram180_run : box17503_11_gram178_right.bind (run row17503Orientation.signs 22 0x75212180824072964296927697a175a192a172a142a021a0a980512091a851a850a8718387a184a1a0818031) = box17503_11_gram180_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x75212180824072964296927697a175a192a172a142a021a0a980512091a851a850a8718387a184a1a0818031 box17503_11_gram180_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x75212180824072964296927697a175a192a172a142a021a0a9805120 box17503_11_gram180_run8_eq (box17503_11_gram180_run16_eq))

def box17503_11_gram180 : Tree 11 := .close 22 0x75212180824072964296927697a175a192a172a142a021a0a980512091a851a850a8718387a184a1a0818031
private theorem box17503_11_gram180_checked : box17503_11_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram178_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram180_run (by decide +kernel)

def box17503_11_gram178 : Tree 11 := .split 1 0x53a8 1 8 (138831440114157) box17503_11_gram179 box17503_11_gram180
private theorem box17503_11_gram178_checked : box17503_11_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram176_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram178_run box17503_11_gram178_left_eq box17503_11_gram178_right_eq box17503_11_gram179_checked box17503_11_gram180_checked

def box17503_11_gram176 : Tree 11 := .split 13 0x619464a921a090a1a341a0414031438191a8718387a184a1a081 8 10 (-186899799350857) box17503_11_gram177 box17503_11_gram178
private theorem box17503_11_gram176_checked : box17503_11_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram172_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram176_run box17503_11_gram176_left_eq box17503_11_gram176_right_eq box17503_11_gram177_checked box17503_11_gram178_checked

def box17503_11_gram172 : Tree 11 := .split 17 0xa980908190a14031a98090a14381a041403191a8908384a1a98193814381a0818031 1 10 (62136645636465) box17503_11_gram173 box17503_11_gram176
private theorem box17503_11_gram172_checked : box17503_11_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram162_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram172_run box17503_11_gram172_left_eq box17503_11_gram172_right_eq box17503_11_gram173_checked box17503_11_gram176_checked

def box17503_11_gram162 : Tree 11 := .split 1 0x84a1 1 8 (126722505192529) box17503_11_gram163 box17503_11_gram172
private theorem box17503_11_gram162_checked : box17503_11_gram162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram161_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram162_run box17503_11_gram162_left_eq box17503_11_gram162_right_eq box17503_11_gram163_checked box17503_11_gram172_checked

private def box17503_11_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram161_right.bind (run row17503Orientation.signs 2 0x53a8a385))).map Grid.toRows)
private def box17503_11_gram181_run0 : Option (Grid 11) := box17503_11_gram181_run0Rows.map Grid.ofRows
private theorem box17503_11_gram181_run0_eq : (box17503_11_gram161_right.bind (run row17503Orientation.signs 2 0x53a8a385)) = box17503_11_gram181_run0 := by decide +kernel

private theorem box17503_11_gram181_run : box17503_11_gram161_right.bind (run row17503Orientation.signs 2 0x53a8a385) = box17503_11_gram181_run0 :=
  box17503_11_gram181_run0_eq

private def box17503_11_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram181_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram181_left : Option (Grid 11) := box17503_11_gram181_leftRows.map Grid.ofRows
private theorem box17503_11_gram181_left_eq : splitChild? row17503Orientation.signs box17503_11_gram181_run0 0 0 1 8 (126722505192529) false = box17503_11_gram181_left := by decide +kernel

private def box17503_11_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram181_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram181_right : Option (Grid 11) := box17503_11_gram181_rightRows.map Grid.ofRows
private theorem box17503_11_gram181_right_eq : splitChild? row17503Orientation.signs box17503_11_gram181_run0 0 0 1 8 (126722505192529) true = box17503_11_gram181_right := by decide +kernel

private def box17503_11_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram181_left.bind (run row17503Orientation.signs 8 0xa041904175a851a85183408187318031))).map Grid.toRows)
private def box17503_11_gram182_run0 : Option (Grid 11) := box17503_11_gram182_run0Rows.map Grid.ofRows
private theorem box17503_11_gram182_run0_eq : (box17503_11_gram181_left.bind (run row17503Orientation.signs 8 0xa041904175a851a85183408187318031)) = box17503_11_gram182_run0 := by decide +kernel

private theorem box17503_11_gram182_run : box17503_11_gram181_left.bind (run row17503Orientation.signs 8 0xa041904175a851a85183408187318031) = box17503_11_gram182_run0 :=
  box17503_11_gram182_run0_eq

private def box17503_11_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram182_run0 0 0 1 10 (62136645636465) false).map Grid.toRows)
private def box17503_11_gram182_left : Option (Grid 11) := box17503_11_gram182_leftRows.map Grid.ofRows
private theorem box17503_11_gram182_left_eq : splitChild? row17503Orientation.signs box17503_11_gram182_run0 0 0 1 10 (62136645636465) false = box17503_11_gram182_left := by decide +kernel

private def box17503_11_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram182_run0 0 0 1 10 (62136645636465) true).map Grid.toRows)
private def box17503_11_gram182_right : Option (Grid 11) := box17503_11_gram182_rightRows.map Grid.ofRows
private theorem box17503_11_gram182_right_eq : splitChild? row17503Orientation.signs box17503_11_gram182_run0 0 0 1 10 (62136645636465) true = box17503_11_gram182_right := by decide +kernel

private def box17503_11_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram182_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285728597a175a192a182a021a0a980a2859084a07382a14081a371a251518791847183708387a175a184a1a381a081))).map Grid.toRows)
private def box17503_11_gram183_run0 : Option (Grid 11) := box17503_11_gram183_run0Rows.map Grid.ofRows
private theorem box17503_11_gram183_run0_eq : (box17503_11_gram182_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285728597a175a192a182a021a0a980a2859084a07382a14081a371a251518791847183708387a175a184a1a381a081)) = box17503_11_gram183_run0 := by decide +kernel

private def box17503_11_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram183_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285728597a175a192a182a021a0a980a2859084a07382a14081a371a2515187))).map Grid.toRows)
private def box17503_11_gram183_run8 : Option (Grid 11) := box17503_11_gram183_run8Rows.map Grid.ofRows
private theorem box17503_11_gram183_run8_eq : (box17503_11_gram183_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285728597a175a192a182a021a0a980a2859084a07382a14081a371a2515187)) = box17503_11_gram183_run8 := by decide +kernel

private def box17503_11_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram183_run8.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285728597a175a192a182a021a0a980))).map Grid.toRows)
private def box17503_11_gram183_run16 : Option (Grid 11) := box17503_11_gram183_run16Rows.map Grid.ofRows
private theorem box17503_11_gram183_run16_eq : (box17503_11_gram183_run8.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285728597a175a192a182a021a0a980)) = box17503_11_gram183_run16 := by decide +kernel

private def box17503_11_gram183_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram183_run16.bind (run row17503Orientation.signs 4 0x21a72187729682a5))).map Grid.toRows)
private def box17503_11_gram183_run24 : Option (Grid 11) := box17503_11_gram183_run24Rows.map Grid.ofRows
private theorem box17503_11_gram183_run24_eq : (box17503_11_gram183_run16.bind (run row17503Orientation.signs 4 0x21a72187729682a5)) = box17503_11_gram183_run24 := by decide +kernel

private theorem box17503_11_gram183_run : box17503_11_gram182_left.bind (run row17503Orientation.signs 28 0x21a72187729682a5a285728597a175a192a182a021a0a980a2859084a07382a14081a371a251518791847183708387a175a184a1a381a081) = box17503_11_gram183_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a72187729682a5a285728597a175a192a182a021a0a980a2859084a07382a14081a371a251518791847183708387a175a184a1a381a081 box17503_11_gram183_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a72187729682a5a285728597a175a192a182a021a0a980a2859084a07382a14081a371a2515187 box17503_11_gram183_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a72187729682a5a285728597a175a192a182a021a0a980 box17503_11_gram183_run16_eq (box17503_11_gram183_run24_eq)))

def box17503_11_gram183 : Tree 11 := .close 28 0x21a72187729682a5a285728597a175a192a182a021a0a980a2859084a07382a14081a371a251518791847183708387a175a184a1a381a081
private theorem box17503_11_gram183_checked : box17503_11_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram182_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram183_run (by decide +kernel)

private def box17503_11_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram182_right.bind (run row17503Orientation.signs 5 0x4081718387a184a1a081))).map Grid.toRows)
private def box17503_11_gram184_run0 : Option (Grid 11) := box17503_11_gram184_run0Rows.map Grid.ofRows
private theorem box17503_11_gram184_run0_eq : (box17503_11_gram182_right.bind (run row17503Orientation.signs 5 0x4081718387a184a1a081)) = box17503_11_gram184_run0 := by decide +kernel

private theorem box17503_11_gram184_run : box17503_11_gram182_right.bind (run row17503Orientation.signs 5 0x4081718387a184a1a081) = box17503_11_gram184_run0 :=
  box17503_11_gram184_run0_eq

private def box17503_11_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram184_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram184_left : Option (Grid 11) := box17503_11_gram184_leftRows.map Grid.ofRows
private theorem box17503_11_gram184_left_eq : splitChild? row17503Orientation.signs box17503_11_gram184_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram184_left := by decide +kernel

private def box17503_11_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram184_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram184_right : Option (Grid 11) := box17503_11_gram184_rightRows.map Grid.ofRows
private theorem box17503_11_gram184_right_eq : splitChild? row17503Orientation.signs box17503_11_gram184_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram184_right := by decide +kernel

private def box17503_11_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram184_left.bind (run row17503Orientation.signs 8 0x7296927672a5a28597a192a182a1a2818271a251a9802180215082a5908450a2a05275a190a1a25184a0a98051a850a89184a08184a0))).map Grid.toRows)
private def box17503_11_gram185_run0 : Option (Grid 11) := box17503_11_gram185_run0Rows.map Grid.ofRows
private theorem box17503_11_gram185_run0_eq : (box17503_11_gram184_left.bind (run row17503Orientation.signs 8 0x7296927672a5a28597a192a182a1a2818271a251a9802180215082a5908450a2a05275a190a1a25184a0a98051a850a89184a08184a0)) = box17503_11_gram185_run0 := by decide +kernel

private def box17503_11_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram185_run0.bind (run row17503Orientation.signs 8 0x7296927672a5a28597a192a182a1a2818271a251a9802180215082a5908450a2a05275a190a1))).map Grid.toRows)
private def box17503_11_gram185_run8 : Option (Grid 11) := box17503_11_gram185_run8Rows.map Grid.ofRows
private theorem box17503_11_gram185_run8_eq : (box17503_11_gram185_run0.bind (run row17503Orientation.signs 8 0x7296927672a5a28597a192a182a1a2818271a251a9802180215082a5908450a2a05275a190a1)) = box17503_11_gram185_run8 := by decide +kernel

private def box17503_11_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram185_run8.bind (run row17503Orientation.signs 8 0x7296927672a5a28597a192a182a1a2818271a251a980))).map Grid.toRows)
private def box17503_11_gram185_run16 : Option (Grid 11) := box17503_11_gram185_run16Rows.map Grid.ofRows
private theorem box17503_11_gram185_run16_eq : (box17503_11_gram185_run8.bind (run row17503Orientation.signs 8 0x7296927672a5a28597a192a182a1a2818271a251a980)) = box17503_11_gram185_run16 := by decide +kernel

private def box17503_11_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram185_run16.bind (run row17503Orientation.signs 3 0x7296927672a5))).map Grid.toRows)
private def box17503_11_gram185_run24 : Option (Grid 11) := box17503_11_gram185_run24Rows.map Grid.ofRows
private theorem box17503_11_gram185_run24_eq : (box17503_11_gram185_run16.bind (run row17503Orientation.signs 3 0x7296927672a5)) = box17503_11_gram185_run24 := by decide +kernel

private theorem box17503_11_gram185_run : box17503_11_gram184_left.bind (run row17503Orientation.signs 27 0x7296927672a5a28597a192a182a1a2818271a251a9802180215082a5908450a2a05275a190a1a25184a0a98051a850a89184a08184a0) = box17503_11_gram185_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x7296927672a5a28597a192a182a1a2818271a251a9802180215082a5908450a2a05275a190a1a25184a0a98051a850a89184a08184a0 box17503_11_gram185_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x7296927672a5a28597a192a182a1a2818271a251a9802180215082a5908450a2a05275a190a1 box17503_11_gram185_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x7296927672a5a28597a192a182a1a2818271a251a980 box17503_11_gram185_run16_eq (box17503_11_gram185_run24_eq)))

def box17503_11_gram185 : Tree 11 := .close 27 0x7296927672a5a28597a192a182a1a2818271a251a9802180215082a5908450a2a05275a190a1a25184a0a98051a850a89184a08184a0
private theorem box17503_11_gram185_checked : box17503_11_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram184_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram185_run (by decide +kernel)

private def box17503_11_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram184_right.bind (run row17503Orientation.signs 8 0x21a721877296a28597a192a182a1a251a9802180215051a850a89184908450a287a1a081))).map Grid.toRows)
private def box17503_11_gram186_run0 : Option (Grid 11) := box17503_11_gram186_run0Rows.map Grid.ofRows
private theorem box17503_11_gram186_run0_eq : (box17503_11_gram184_right.bind (run row17503Orientation.signs 8 0x21a721877296a28597a192a182a1a251a9802180215051a850a89184908450a287a1a081)) = box17503_11_gram186_run0 := by decide +kernel

private def box17503_11_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram186_run0.bind (run row17503Orientation.signs 8 0x21a721877296a28597a192a182a1a251a9802180))).map Grid.toRows)
private def box17503_11_gram186_run8 : Option (Grid 11) := box17503_11_gram186_run8Rows.map Grid.ofRows
private theorem box17503_11_gram186_run8_eq : (box17503_11_gram186_run0.bind (run row17503Orientation.signs 8 0x21a721877296a28597a192a182a1a251a9802180)) = box17503_11_gram186_run8 := by decide +kernel

private def box17503_11_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram186_run8.bind (run row17503Orientation.signs 2 0x21a72187))).map Grid.toRows)
private def box17503_11_gram186_run16 : Option (Grid 11) := box17503_11_gram186_run16Rows.map Grid.ofRows
private theorem box17503_11_gram186_run16_eq : (box17503_11_gram186_run8.bind (run row17503Orientation.signs 2 0x21a72187)) = box17503_11_gram186_run16 := by decide +kernel

private theorem box17503_11_gram186_run : box17503_11_gram184_right.bind (run row17503Orientation.signs 18 0x21a721877296a28597a192a182a1a251a9802180215051a850a89184908450a287a1a081) = box17503_11_gram186_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a721877296a28597a192a182a1a251a9802180215051a850a89184908450a287a1a081 box17503_11_gram186_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a721877296a28597a192a182a1a251a9802180 box17503_11_gram186_run8_eq (box17503_11_gram186_run16_eq))

def box17503_11_gram186 : Tree 11 := .close 18 0x21a721877296a28597a192a182a1a251a9802180215051a850a89184908450a287a1a081
private theorem box17503_11_gram186_checked : box17503_11_gram186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram184_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram186_run (by decide +kernel)

def box17503_11_gram184 : Tree 11 := .split 5 0x4081718387a184a1a081 8 10 (-161947168607979) box17503_11_gram185 box17503_11_gram186
private theorem box17503_11_gram184_checked : box17503_11_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram182_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram184_run box17503_11_gram184_left_eq box17503_11_gram184_right_eq box17503_11_gram185_checked box17503_11_gram186_checked

def box17503_11_gram182 : Tree 11 := .split 8 0xa041904175a851a85183408187318031 1 10 (62136645636465) box17503_11_gram183 box17503_11_gram184
private theorem box17503_11_gram182_checked : box17503_11_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram181_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram182_run box17503_11_gram182_left_eq box17503_11_gram182_right_eq box17503_11_gram183_checked box17503_11_gram184_checked

private def box17503_11_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram181_right.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_11_gram187_run0 : Option (Grid 11) := box17503_11_gram187_run0Rows.map Grid.ofRows
private theorem box17503_11_gram187_run0_eq : (box17503_11_gram181_right.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_11_gram187_run0 := by decide +kernel

private theorem box17503_11_gram187_run : box17503_11_gram181_right.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_11_gram187_run0 :=
  box17503_11_gram187_run0_eq

private def box17503_11_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram187_run0 0 0 1 10 (62136645636465) false).map Grid.toRows)
private def box17503_11_gram187_left : Option (Grid 11) := box17503_11_gram187_leftRows.map Grid.ofRows
private theorem box17503_11_gram187_left_eq : splitChild? row17503Orientation.signs box17503_11_gram187_run0 0 0 1 10 (62136645636465) false = box17503_11_gram187_left := by decide +kernel

private def box17503_11_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram187_run0 0 0 1 10 (62136645636465) true).map Grid.toRows)
private def box17503_11_gram187_right : Option (Grid 11) := box17503_11_gram187_rightRows.map Grid.ofRows
private theorem box17503_11_gram187_right_eq : splitChild? row17503Orientation.signs box17503_11_gram187_run0 0 0 1 10 (62136645636465) true = box17503_11_gram187_right := by decide +kernel

private def box17503_11_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram187_left.bind (run row17503Orientation.signs 8 0x518390839043938153a8918484a1a381a081a371a341a041))).map Grid.toRows)
private def box17503_11_gram188_run0 : Option (Grid 11) := box17503_11_gram188_run0Rows.map Grid.ofRows
private theorem box17503_11_gram188_run0_eq : (box17503_11_gram187_left.bind (run row17503Orientation.signs 8 0x518390839043938153a8918484a1a381a081a371a341a041)) = box17503_11_gram188_run0 := by decide +kernel

private def box17503_11_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram188_run0.bind (run row17503Orientation.signs 4 0x5183908390439381))).map Grid.toRows)
private def box17503_11_gram188_run8 : Option (Grid 11) := box17503_11_gram188_run8Rows.map Grid.ofRows
private theorem box17503_11_gram188_run8_eq : (box17503_11_gram188_run0.bind (run row17503Orientation.signs 4 0x5183908390439381)) = box17503_11_gram188_run8 := by decide +kernel

private theorem box17503_11_gram188_run : box17503_11_gram187_left.bind (run row17503Orientation.signs 12 0x518390839043938153a8918484a1a381a081a371a341a041) = box17503_11_gram188_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x518390839043938153a8918484a1a381a081a371a341a041 box17503_11_gram188_run0_eq (box17503_11_gram188_run8_eq)

private def box17503_11_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram188_run8 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram188_left : Option (Grid 11) := box17503_11_gram188_leftRows.map Grid.ofRows
private theorem box17503_11_gram188_left_eq : splitChild? row17503Orientation.signs box17503_11_gram188_run8 0 0 8 10 (-161947168607979) false = box17503_11_gram188_left := by decide +kernel

private def box17503_11_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram188_run8 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram188_right : Option (Grid 11) := box17503_11_gram188_rightRows.map Grid.ofRows
private theorem box17503_11_gram188_right_eq : splitChild? row17503Orientation.signs box17503_11_gram188_run8 0 0 8 10 (-161947168607979) true = box17503_11_gram188_right := by decide +kernel

private def box17503_11_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram188_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a172a142a1a251425121a0a980321021a9927682a597a154a172a190a14381a251a98051a89184908484a190a140a1a081a980))).map Grid.toRows)
private def box17503_11_gram189_run0 : Option (Grid 11) := box17503_11_gram189_run0Rows.map Grid.ofRows
private theorem box17503_11_gram189_run0_eq : (box17503_11_gram188_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a172a142a1a251425121a0a980321021a9927682a597a154a172a190a14381a251a98051a89184908484a190a140a1a081a980)) = box17503_11_gram189_run0 := by decide +kernel

private def box17503_11_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram189_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a172a142a1a251425121a0a980321021a9927682a597a154a172a190a14381a251a980))).map Grid.toRows)
private def box17503_11_gram189_run8 : Option (Grid 11) := box17503_11_gram189_run8Rows.map Grid.ofRows
private theorem box17503_11_gram189_run8_eq : (box17503_11_gram189_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a172a142a1a251425121a0a980321021a9927682a597a154a172a190a14381a251a980)) = box17503_11_gram189_run8 := by decide +kernel

private def box17503_11_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram189_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a172a142a1a251425121a0a980321021a99276))).map Grid.toRows)
private def box17503_11_gram189_run16 : Option (Grid 11) := box17503_11_gram189_run16Rows.map Grid.ofRows
private theorem box17503_11_gram189_run16_eq : (box17503_11_gram189_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a172a142a1a251425121a0a980321021a99276)) = box17503_11_gram189_run16 := by decide +kernel

private def box17503_11_gram189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram189_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a172a1))).map Grid.toRows)
private def box17503_11_gram189_run24 : Option (Grid 11) := box17503_11_gram189_run24Rows.map Grid.ofRows
private theorem box17503_11_gram189_run24_eq : (box17503_11_gram189_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a172a1)) = box17503_11_gram189_run24 := by decide +kernel

private def box17503_11_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram189_run24.bind (run row17503Orientation.signs 2 0x219821a7))).map Grid.toRows)
private def box17503_11_gram189_run32 : Option (Grid 11) := box17503_11_gram189_run32Rows.map Grid.ofRows
private theorem box17503_11_gram189_run32_eq : (box17503_11_gram189_run24.bind (run row17503Orientation.signs 2 0x219821a7)) = box17503_11_gram189_run32 := by decide +kernel

private theorem box17503_11_gram189_run : box17503_11_gram188_left.bind (run row17503Orientation.signs 34 0x219821a77296927682a5a285824397a192a172a142a1a251425121a0a980321021a9927682a597a154a172a190a14381a251a98051a89184908484a190a140a1a081a980) = box17503_11_gram189_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x219821a77296927682a5a285824397a192a172a142a1a251425121a0a980321021a9927682a597a154a172a190a14381a251a98051a89184908484a190a140a1a081a980 box17503_11_gram189_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x219821a77296927682a5a285824397a192a172a142a1a251425121a0a980321021a9927682a597a154a172a190a14381a251a980 box17503_11_gram189_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x219821a77296927682a5a285824397a192a172a142a1a251425121a0a980321021a99276 box17503_11_gram189_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x219821a77296927682a5a285824397a192a172a1 box17503_11_gram189_run24_eq (box17503_11_gram189_run32_eq))))

def box17503_11_gram189 : Tree 11 := .close 34 0x219821a77296927682a5a285824397a192a172a142a1a251425121a0a980321021a9927682a597a154a172a190a14381a251a98051a89184908484a190a140a1a081a980
private theorem box17503_11_gram189_checked : box17503_11_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram188_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram189_run (by decide +kernel)

private def box17503_11_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram188_right.bind (run row17503Orientation.signs 8 0xa21021a9927672a5a28597a175a182a0a98082a590434381a25151a884a1a081))).map Grid.toRows)
private def box17503_11_gram190_run0 : Option (Grid 11) := box17503_11_gram190_run0Rows.map Grid.ofRows
private theorem box17503_11_gram190_run0_eq : (box17503_11_gram188_right.bind (run row17503Orientation.signs 8 0xa21021a9927672a5a28597a175a182a0a98082a590434381a25151a884a1a081)) = box17503_11_gram190_run0 := by decide +kernel

private def box17503_11_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram190_run0.bind (run row17503Orientation.signs 8 0xa21021a9927672a5a28597a175a182a0))).map Grid.toRows)
private def box17503_11_gram190_run8 : Option (Grid 11) := box17503_11_gram190_run8Rows.map Grid.ofRows
private theorem box17503_11_gram190_run8_eq : (box17503_11_gram190_run0.bind (run row17503Orientation.signs 8 0xa21021a9927672a5a28597a175a182a0)) = box17503_11_gram190_run8 := by decide +kernel

private theorem box17503_11_gram190_run : box17503_11_gram188_right.bind (run row17503Orientation.signs 16 0xa21021a9927672a5a28597a175a182a0a98082a590434381a25151a884a1a081) = box17503_11_gram190_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a9927672a5a28597a175a182a0a98082a590434381a25151a884a1a081 box17503_11_gram190_run0_eq (box17503_11_gram190_run8_eq)

def box17503_11_gram190 : Tree 11 := .close 16 0xa21021a9927672a5a28597a175a182a0a98082a590434381a25151a884a1a081
private theorem box17503_11_gram190_checked : box17503_11_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram188_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram190_run (by decide +kernel)

def box17503_11_gram188 : Tree 11 := .split 12 0x518390839043938153a8918484a1a381a081a371a341a041 8 10 (-161947168607979) box17503_11_gram189 box17503_11_gram190
private theorem box17503_11_gram188_checked : box17503_11_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram187_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram188_run box17503_11_gram188_left_eq box17503_11_gram188_right_eq box17503_11_gram189_checked box17503_11_gram190_checked

private def box17503_11_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram187_right.bind (run row17503Orientation.signs 3 0xa04190839381))).map Grid.toRows)
private def box17503_11_gram191_run0 : Option (Grid 11) := box17503_11_gram191_run0Rows.map Grid.ofRows
private theorem box17503_11_gram191_run0_eq : (box17503_11_gram187_right.bind (run row17503Orientation.signs 3 0xa04190839381)) = box17503_11_gram191_run0 := by decide +kernel

private theorem box17503_11_gram191_run : box17503_11_gram187_right.bind (run row17503Orientation.signs 3 0xa04190839381) = box17503_11_gram191_run0 :=
  box17503_11_gram191_run0_eq

private def box17503_11_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram191_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram191_left : Option (Grid 11) := box17503_11_gram191_leftRows.map Grid.ofRows
private theorem box17503_11_gram191_left_eq : splitChild? row17503Orientation.signs box17503_11_gram191_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram191_left := by decide +kernel

private def box17503_11_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram191_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram191_right : Option (Grid 11) := box17503_11_gram191_rightRows.map Grid.ofRows
private theorem box17503_11_gram191_right_eq : splitChild? row17503Orientation.signs box17503_11_gram191_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram191_right := by decide +kernel

private def box17503_11_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram191_left.bind (run row17503Orientation.signs 8 0x512050a897a1a081a04140314381918484a1a981))).map Grid.toRows)
private def box17503_11_gram192_run0 : Option (Grid 11) := box17503_11_gram192_run0Rows.map Grid.ofRows
private theorem box17503_11_gram192_run0_eq : (box17503_11_gram191_left.bind (run row17503Orientation.signs 8 0x512050a897a1a081a04140314381918484a1a981)) = box17503_11_gram192_run0 := by decide +kernel

private def box17503_11_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram192_run0.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_11_gram192_run8 : Option (Grid 11) := box17503_11_gram192_run8Rows.map Grid.ofRows
private theorem box17503_11_gram192_run8_eq : (box17503_11_gram192_run0.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_11_gram192_run8 := by decide +kernel

private theorem box17503_11_gram192_run : box17503_11_gram191_left.bind (run row17503Orientation.signs 10 0x512050a897a1a081a04140314381918484a1a981) = box17503_11_gram192_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x512050a897a1a081a04140314381918484a1a981 box17503_11_gram192_run0_eq (box17503_11_gram192_run8_eq)

private def box17503_11_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram192_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram192_left : Option (Grid 11) := box17503_11_gram192_leftRows.map Grid.ofRows
private theorem box17503_11_gram192_left_eq : splitChild? row17503Orientation.signs box17503_11_gram192_run8 0 0 1 8 (138831440114157) false = box17503_11_gram192_left := by decide +kernel

private def box17503_11_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram192_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram192_right : Option (Grid 11) := box17503_11_gram192_rightRows.map Grid.ofRows
private theorem box17503_11_gram192_right_eq : splitChild? row17503Orientation.signs box17503_11_gram192_run8 0 0 1 8 (138831440114157) true = box17503_11_gram192_right := by decide +kernel

private def box17503_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram192_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251a9802180215051a850a890a1a0818031))).map Grid.toRows)
private def box17503_11_gram193_run0 : Option (Grid 11) := box17503_11_gram193_run0Rows.map Grid.ofRows
private theorem box17503_11_gram193_run0_eq : (box17503_11_gram192_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251a9802180215051a850a890a1a0818031)) = box17503_11_gram193_run0 := by decide +kernel

private def box17503_11_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram193_run0.bind (run row17503Orientation.signs 4 0x927692a172a1a251))).map Grid.toRows)
private def box17503_11_gram193_run8 : Option (Grid 11) := box17503_11_gram193_run8Rows.map Grid.ofRows
private theorem box17503_11_gram193_run8_eq : (box17503_11_gram193_run0.bind (run row17503Orientation.signs 4 0x927692a172a1a251)) = box17503_11_gram193_run8 := by decide +kernel

private theorem box17503_11_gram193_run : box17503_11_gram192_left.bind (run row17503Orientation.signs 12 0x927692a172a1a251a9802180215051a850a890a1a0818031) = box17503_11_gram193_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927692a172a1a251a9802180215051a850a890a1a0818031 box17503_11_gram193_run0_eq (box17503_11_gram193_run8_eq)

def box17503_11_gram193 : Tree 11 := .close 12 0x927692a172a1a251a9802180215051a850a890a1a0818031
private theorem box17503_11_gram193_checked : box17503_11_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram192_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram193_run (by decide +kernel)

private def box17503_11_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram192_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a89184718387a190a1a0818031))).map Grid.toRows)
private def box17503_11_gram194_run0 : Option (Grid 11) := box17503_11_gram194_run0Rows.map Grid.ofRows
private theorem box17503_11_gram194_run0_eq : (box17503_11_gram192_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a89184718387a190a1a0818031)) = box17503_11_gram194_run0 := by decide +kernel

private def box17503_11_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram194_run0.bind (run row17503Orientation.signs 6 0x21a7729697a192a1a25121a0))).map Grid.toRows)
private def box17503_11_gram194_run8 : Option (Grid 11) := box17503_11_gram194_run8Rows.map Grid.ofRows
private theorem box17503_11_gram194_run8_eq : (box17503_11_gram194_run0.bind (run row17503Orientation.signs 6 0x21a7729697a192a1a25121a0)) = box17503_11_gram194_run8 := by decide +kernel

private theorem box17503_11_gram194_run : box17503_11_gram192_right.bind (run row17503Orientation.signs 14 0x21a7729697a192a1a25121a0a98051a89184718387a190a1a0818031) = box17503_11_gram194_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a7729697a192a1a25121a0a98051a89184718387a190a1a0818031 box17503_11_gram194_run0_eq (box17503_11_gram194_run8_eq)

def box17503_11_gram194 : Tree 11 := .close 14 0x21a7729697a192a1a25121a0a98051a89184718387a190a1a0818031
private theorem box17503_11_gram194_checked : box17503_11_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram192_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram194_run (by decide +kernel)

def box17503_11_gram192 : Tree 11 := .split 10 0x512050a897a1a081a04140314381918484a1a981 1 8 (138831440114157) box17503_11_gram193 box17503_11_gram194
private theorem box17503_11_gram192_checked : box17503_11_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram191_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram192_run box17503_11_gram192_left_eq box17503_11_gram192_right_eq box17503_11_gram193_checked box17503_11_gram194_checked

private def box17503_11_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram191_right.bind (run row17503Orientation.signs 8 0x81322130321021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a890839381512050a8918484a1a381a081))).map Grid.toRows)
private def box17503_11_gram195_run0 : Option (Grid 11) := box17503_11_gram195_run0Rows.map Grid.ofRows
private theorem box17503_11_gram195_run0_eq : (box17503_11_gram191_right.bind (run row17503Orientation.signs 8 0x81322130321021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a890839381512050a8918484a1a381a081)) = box17503_11_gram195_run0 := by decide +kernel

private def box17503_11_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram195_run0.bind (run row17503Orientation.signs 8 0x81322130321021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a8))).map Grid.toRows)
private def box17503_11_gram195_run8 : Option (Grid 11) := box17503_11_gram195_run8Rows.map Grid.ofRows
private theorem box17503_11_gram195_run8_eq : (box17503_11_gram195_run0.bind (run row17503Orientation.signs 8 0x81322130321021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a8)) = box17503_11_gram195_run8 := by decide +kernel

private def box17503_11_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram195_run8.bind (run row17503Orientation.signs 8 0x81322130321021a932a8927682a5a285725182a0))).map Grid.toRows)
private def box17503_11_gram195_run16 : Option (Grid 11) := box17503_11_gram195_run16Rows.map Grid.ofRows
private theorem box17503_11_gram195_run16_eq : (box17503_11_gram195_run8.bind (run row17503Orientation.signs 8 0x81322130321021a932a8927682a5a285725182a0)) = box17503_11_gram195_run16 := by decide +kernel

private def box17503_11_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram195_run16.bind (run row17503Orientation.signs 2 0x81322130))).map Grid.toRows)
private def box17503_11_gram195_run24 : Option (Grid 11) := box17503_11_gram195_run24Rows.map Grid.ofRows
private theorem box17503_11_gram195_run24_eq : (box17503_11_gram195_run16.bind (run row17503Orientation.signs 2 0x81322130)) = box17503_11_gram195_run24 := by decide +kernel

private theorem box17503_11_gram195_run : box17503_11_gram191_right.bind (run row17503Orientation.signs 26 0x81322130321021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a890839381512050a8918484a1a381a081) = box17503_11_gram195_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x81322130321021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a890839381512050a8918484a1a381a081 box17503_11_gram195_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x81322130321021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a8 box17503_11_gram195_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x81322130321021a932a8927682a5a285725182a0 box17503_11_gram195_run16_eq (box17503_11_gram195_run24_eq)))

def box17503_11_gram195 : Tree 11 := .close 26 0x81322130321021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a890839381512050a8918484a1a381a081
private theorem box17503_11_gram195_checked : box17503_11_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram191_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram195_run (by decide +kernel)

def box17503_11_gram191 : Tree 11 := .split 3 0xa04190839381 8 10 (-161947168607979) box17503_11_gram192 box17503_11_gram195
private theorem box17503_11_gram191_checked : box17503_11_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram187_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram191_run box17503_11_gram191_left_eq box17503_11_gram191_right_eq box17503_11_gram192_checked box17503_11_gram195_checked

def box17503_11_gram187 : Tree 11 := .split 4 0x4031438184a18031 1 10 (62136645636465) box17503_11_gram188 box17503_11_gram191
private theorem box17503_11_gram187_checked : box17503_11_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram181_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram187_run box17503_11_gram187_left_eq box17503_11_gram187_right_eq box17503_11_gram188_checked box17503_11_gram191_checked

def box17503_11_gram181 : Tree 11 := .split 2 0x53a8a385 1 8 (126722505192529) box17503_11_gram182 box17503_11_gram187
private theorem box17503_11_gram181_checked : box17503_11_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram161_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram181_run box17503_11_gram181_left_eq box17503_11_gram181_right_eq box17503_11_gram182_checked box17503_11_gram187_checked

def box17503_11_gram161 : Tree 11 := .split 0 0x0 8 10 (-174423483979418) box17503_11_gram162 box17503_11_gram181
theorem box17503_11_gram161_checked : box17503_11_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram160_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram161_run box17503_11_gram161_left_eq box17503_11_gram161_right_eq box17503_11_gram162_checked box17503_11_gram181_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
