module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_17_gram741_run : box27686_17_gram740_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram740_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram740_left

private def box27686_17_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram740_left 0 0 1 10 (68858685215994) false).map Grid.toRows)
private def box27686_17_gram741_left : Option (Grid 12) := box27686_17_gram741_leftRows.map Grid.ofRows
private theorem box27686_17_gram741_left_eq : splitChild? row27686Orientation.signs box27686_17_gram740_left 0 0 1 10 (68858685215994) false = box27686_17_gram741_left := by decide +kernel

private def box27686_17_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram740_left 0 0 1 10 (68858685215994) true).map Grid.toRows)
private def box27686_17_gram741_right : Option (Grid 12) := box27686_17_gram741_rightRows.map Grid.ofRows
private theorem box27686_17_gram741_right_eq : splitChild? row27686Orientation.signs box27686_17_gram740_left 0 0 1 10 (68858685215994) true = box27686_17_gram741_right := by decide +kernel

private theorem box27686_17_gram742_run : box27686_17_gram741_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram741_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram741_left

private def box27686_17_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram741_left 0 0 3 7 (87880863369495) false).map Grid.toRows)
private def box27686_17_gram742_left : Option (Grid 12) := box27686_17_gram742_leftRows.map Grid.ofRows
private theorem box27686_17_gram742_left_eq : splitChild? row27686Orientation.signs box27686_17_gram741_left 0 0 3 7 (87880863369495) false = box27686_17_gram742_left := by decide +kernel

private def box27686_17_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram741_left 0 0 3 7 (87880863369495) true).map Grid.toRows)
private def box27686_17_gram742_right : Option (Grid 12) := box27686_17_gram742_rightRows.map Grid.ofRows
private theorem box27686_17_gram742_right_eq : splitChild? row27686Orientation.signs box27686_17_gram741_left 0 0 3 7 (87880863369495) true = box27686_17_gram742_right := by decide +kernel

private theorem box27686_17_gram743_run : box27686_17_gram742_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram742_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram742_left

private def box27686_17_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram742_left 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram743_left : Option (Grid 12) := box27686_17_gram743_leftRows.map Grid.ofRows
private theorem box27686_17_gram743_left_eq : splitChild? row27686Orientation.signs box27686_17_gram742_left 0 0 1 7 (-91901038730147) false = box27686_17_gram743_left := by decide +kernel

private def box27686_17_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram742_left 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram743_right : Option (Grid 12) := box27686_17_gram743_rightRows.map Grid.ofRows
private theorem box27686_17_gram743_right_eq : splitChild? row27686Orientation.signs box27686_17_gram742_left 0 0 1 7 (-91901038730147) true = box27686_17_gram743_right := by decide +kernel

private def box27686_17_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram743_left.bind (run row27686Orientation.signs 11 0x21303210827321303210a25121303210217332718731))).map Grid.toRows)
private def box27686_17_gram744_run0 : Option (Grid 12) := box27686_17_gram744_run0Rows.map Grid.ofRows
private theorem box27686_17_gram744_run0_eq : (box27686_17_gram743_left.bind (run row27686Orientation.signs 11 0x21303210827321303210a25121303210217332718731)) = box27686_17_gram744_run0 := by decide +kernel

private theorem box27686_17_gram744_run : box27686_17_gram743_left.bind (run row27686Orientation.signs 11 0x21303210827321303210a25121303210217332718731) = box27686_17_gram744_run0 :=
  box27686_17_gram744_run0_eq

private def box27686_17_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram744_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram744_left : Option (Grid 12) := box27686_17_gram744_leftRows.map Grid.ofRows
private theorem box27686_17_gram744_left_eq : splitChild? row27686Orientation.signs box27686_17_gram744_run0 0 0 1 10 (45816331701842) false = box27686_17_gram744_left := by decide +kernel

private def box27686_17_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram744_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram744_right : Option (Grid 12) := box27686_17_gram744_rightRows.map Grid.ofRows
private theorem box27686_17_gram744_right_eq : splitChild? row27686Orientation.signs box27686_17_gram744_run0 0 0 1 10 (45816331701842) true = box27686_17_gram744_right := by decide +kernel

private def box27686_17_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram744_left.bind (run row27686Orientation.signs 5 0x81a787a1872182a1a271))).map Grid.toRows)
private def box27686_17_gram745_run0 : Option (Grid 12) := box27686_17_gram745_run0Rows.map Grid.ofRows
private theorem box27686_17_gram745_run0_eq : (box27686_17_gram744_left.bind (run row27686Orientation.signs 5 0x81a787a1872182a1a271)) = box27686_17_gram745_run0 := by decide +kernel

private theorem box27686_17_gram745_run : box27686_17_gram744_left.bind (run row27686Orientation.signs 5 0x81a787a1872182a1a271) = box27686_17_gram745_run0 :=
  box27686_17_gram745_run0_eq

def box27686_17_gram745 : Tree 12 := .close 5 0x81a787a1872182a1a271
private theorem box27686_17_gram745_checked : box27686_17_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram744_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram745_run (by decide +kernel)

private def box27686_17_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram744_right.bind (run row27686Orientation.signs 4 0xa083a321a471a271))).map Grid.toRows)
private def box27686_17_gram746_run0 : Option (Grid 12) := box27686_17_gram746_run0Rows.map Grid.ofRows
private theorem box27686_17_gram746_run0_eq : (box27686_17_gram744_right.bind (run row27686Orientation.signs 4 0xa083a321a471a271)) = box27686_17_gram746_run0 := by decide +kernel

private theorem box27686_17_gram746_run : box27686_17_gram744_right.bind (run row27686Orientation.signs 4 0xa083a321a471a271) = box27686_17_gram746_run0 :=
  box27686_17_gram746_run0_eq

private def box27686_17_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram746_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
private def box27686_17_gram746_left : Option (Grid 12) := box27686_17_gram746_leftRows.map Grid.ofRows
private theorem box27686_17_gram746_left_eq : splitChild? row27686Orientation.signs box27686_17_gram746_run0 0 0 3 7 (75957669076354) false = box27686_17_gram746_left := by decide +kernel

private def box27686_17_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram746_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
private def box27686_17_gram746_right : Option (Grid 12) := box27686_17_gram746_rightRows.map Grid.ofRows
private theorem box27686_17_gram746_right_eq : splitChild? row27686Orientation.signs box27686_17_gram746_run0 0 0 3 7 (75957669076354) true = box27686_17_gram746_right := by decide +kernel

private def box27686_17_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram746_left.bind (run row27686Orientation.signs 1 0x8273))).map Grid.toRows)
private def box27686_17_gram747_run0 : Option (Grid 12) := box27686_17_gram747_run0Rows.map Grid.ofRows
private theorem box27686_17_gram747_run0_eq : (box27686_17_gram746_left.bind (run row27686Orientation.signs 1 0x8273)) = box27686_17_gram747_run0 := by decide +kernel

private theorem box27686_17_gram747_run : box27686_17_gram746_left.bind (run row27686Orientation.signs 1 0x8273) = box27686_17_gram747_run0 :=
  box27686_17_gram747_run0_eq

private def box27686_17_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram747_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram747_left : Option (Grid 12) := box27686_17_gram747_leftRows.map Grid.ofRows
private theorem box27686_17_gram747_left_eq : splitChild? row27686Orientation.signs box27686_17_gram747_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram747_left := by decide +kernel

private def box27686_17_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram747_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram747_right : Option (Grid 12) := box27686_17_gram747_rightRows.map Grid.ofRows
private theorem box27686_17_gram747_right_eq : splitChild? row27686Orientation.signs box27686_17_gram747_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram747_right := by decide +kernel

private def box27686_17_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram747_left.bind (run row27686Orientation.signs 21 0x8741872184a084909830213071a884a781a787a38493a0738073873282a1a3714371a271327187317031))).map Grid.toRows)
private def box27686_17_gram748_run0 : Option (Grid 12) := box27686_17_gram748_run0Rows.map Grid.ofRows
private theorem box27686_17_gram748_run0_eq : (box27686_17_gram747_left.bind (run row27686Orientation.signs 21 0x8741872184a084909830213071a884a781a787a38493a0738073873282a1a3714371a271327187317031)) = box27686_17_gram748_run0 := by decide +kernel

private theorem box27686_17_gram748_run : box27686_17_gram747_left.bind (run row27686Orientation.signs 21 0x8741872184a084909830213071a884a781a787a38493a0738073873282a1a3714371a271327187317031) = box27686_17_gram748_run0 :=
  box27686_17_gram748_run0_eq

def box27686_17_gram748 : Tree 12 := .close 21 0x8741872184a084909830213071a884a781a787a38493a0738073873282a1a3714371a271327187317031
private theorem box27686_17_gram748_checked : box27686_17_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram747_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram748_run (by decide +kernel)

private def box27686_17_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram747_right.bind (run row27686Orientation.signs 16 0xa84184a0849098308493a083a07380738732843282a1a471a3714371a2717031))).map Grid.toRows)
private def box27686_17_gram749_run0 : Option (Grid 12) := box27686_17_gram749_run0Rows.map Grid.ofRows
private theorem box27686_17_gram749_run0_eq : (box27686_17_gram747_right.bind (run row27686Orientation.signs 16 0xa84184a0849098308493a083a07380738732843282a1a471a3714371a2717031)) = box27686_17_gram749_run0 := by decide +kernel

private theorem box27686_17_gram749_run : box27686_17_gram747_right.bind (run row27686Orientation.signs 16 0xa84184a0849098308493a083a07380738732843282a1a471a3714371a2717031) = box27686_17_gram749_run0 :=
  box27686_17_gram749_run0_eq

def box27686_17_gram749 : Tree 12 := .close 16 0xa84184a0849098308493a083a07380738732843282a1a471a3714371a2717031
private theorem box27686_17_gram749_checked : box27686_17_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram747_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram749_run (by decide +kernel)

def box27686_17_gram747 : Tree 12 := .split 1 0x8273 1 7 (-103422215487223) box27686_17_gram748 box27686_17_gram749
private theorem box27686_17_gram747_checked : box27686_17_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram746_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram747_run box27686_17_gram747_left_eq box27686_17_gram747_right_eq box27686_17_gram748_checked box27686_17_gram749_checked

private def box27686_17_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram746_right.bind (run row27686Orientation.signs 22 0x70a8a098a983807387a282a1a281a081a271a9418031a32198308230213081a7827391738073327187317031))).map Grid.toRows)
private def box27686_17_gram750_run0 : Option (Grid 12) := box27686_17_gram750_run0Rows.map Grid.ofRows
private theorem box27686_17_gram750_run0_eq : (box27686_17_gram746_right.bind (run row27686Orientation.signs 22 0x70a8a098a983807387a282a1a281a081a271a9418031a32198308230213081a7827391738073327187317031)) = box27686_17_gram750_run0 := by decide +kernel

private theorem box27686_17_gram750_run : box27686_17_gram746_right.bind (run row27686Orientation.signs 22 0x70a8a098a983807387a282a1a281a081a271a9418031a32198308230213081a7827391738073327187317031) = box27686_17_gram750_run0 :=
  box27686_17_gram750_run0_eq

def box27686_17_gram750 : Tree 12 := .close 22 0x70a8a098a983807387a282a1a281a081a271a9418031a32198308230213081a7827391738073327187317031
private theorem box27686_17_gram750_checked : box27686_17_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram746_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram750_run (by decide +kernel)

def box27686_17_gram746 : Tree 12 := .split 4 0xa083a321a471a271 3 7 (75957669076354) box27686_17_gram747 box27686_17_gram750
private theorem box27686_17_gram746_checked : box27686_17_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram744_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram746_run box27686_17_gram746_left_eq box27686_17_gram746_right_eq box27686_17_gram747_checked box27686_17_gram750_checked

def box27686_17_gram744 : Tree 12 := .split 11 0x21303210827321303210a25121303210217332718731 1 10 (45816331701842) box27686_17_gram745 box27686_17_gram746
private theorem box27686_17_gram744_checked : box27686_17_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram743_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram744_run box27686_17_gram744_left_eq box27686_17_gram744_right_eq box27686_17_gram745_checked box27686_17_gram746_checked

private def box27686_17_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram743_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_17_gram751_run0 : Option (Grid 12) := box27686_17_gram751_run0Rows.map Grid.ofRows
private theorem box27686_17_gram751_run0_eq : (box27686_17_gram743_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_17_gram751_run0 := by decide +kernel

private theorem box27686_17_gram751_run : box27686_17_gram743_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_17_gram751_run0 :=
  box27686_17_gram751_run0_eq

private def box27686_17_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram751_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram751_left : Option (Grid 12) := box27686_17_gram751_leftRows.map Grid.ofRows
private theorem box27686_17_gram751_left_eq : splitChild? row27686Orientation.signs box27686_17_gram751_run0 0 0 1 10 (45816331701842) false = box27686_17_gram751_left := by decide +kernel

private def box27686_17_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram751_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram751_right : Option (Grid 12) := box27686_17_gram751_rightRows.map Grid.ofRows
private theorem box27686_17_gram751_right_eq : splitChild? row27686Orientation.signs box27686_17_gram751_run0 0 0 1 10 (45816331701842) true = box27686_17_gram751_right := by decide +kernel

private def box27686_17_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram751_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_17_gram752_run0 : Option (Grid 12) := box27686_17_gram752_run0Rows.map Grid.ofRows
private theorem box27686_17_gram752_run0_eq : (box27686_17_gram751_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_17_gram752_run0 := by decide +kernel

private theorem box27686_17_gram752_run : box27686_17_gram751_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_17_gram752_run0 :=
  box27686_17_gram752_run0_eq

def box27686_17_gram752 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_17_gram752_checked : box27686_17_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram751_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram752_run (by decide +kernel)

private def box27686_17_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram751_right.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_17_gram753_run0 : Option (Grid 12) := box27686_17_gram753_run0Rows.map Grid.ofRows
private theorem box27686_17_gram753_run0_eq : (box27686_17_gram751_right.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471)) = box27686_17_gram753_run0 := by decide +kernel

private theorem box27686_17_gram753_run : box27686_17_gram751_right.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471) = box27686_17_gram753_run0 :=
  box27686_17_gram753_run0_eq

def box27686_17_gram753 : Tree 12 := .close 8 0x87418490984084a78173807387a1a471
private theorem box27686_17_gram753_checked : box27686_17_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram751_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram753_run (by decide +kernel)

def box27686_17_gram751 : Tree 12 := .split 2 0x84717031 1 10 (45816331701842) box27686_17_gram752 box27686_17_gram753
private theorem box27686_17_gram751_checked : box27686_17_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram743_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram751_run box27686_17_gram751_left_eq box27686_17_gram751_right_eq box27686_17_gram752_checked box27686_17_gram753_checked

def box27686_17_gram743 : Tree 12 := .split 0 0x0 1 7 (-91901038730147) box27686_17_gram744 box27686_17_gram751
private theorem box27686_17_gram743_checked : box27686_17_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram742_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram743_run box27686_17_gram743_left_eq box27686_17_gram743_right_eq box27686_17_gram744_checked box27686_17_gram751_checked

private def box27686_17_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram742_right.bind (run row27686Orientation.signs 10 0x82732130321021303210a2732130321021303271))).map Grid.toRows)
private def box27686_17_gram754_run0 : Option (Grid 12) := box27686_17_gram754_run0Rows.map Grid.ofRows
private theorem box27686_17_gram754_run0_eq : (box27686_17_gram742_right.bind (run row27686Orientation.signs 10 0x82732130321021303210a2732130321021303271)) = box27686_17_gram754_run0 := by decide +kernel

private theorem box27686_17_gram754_run : box27686_17_gram742_right.bind (run row27686Orientation.signs 10 0x82732130321021303210a2732130321021303271) = box27686_17_gram754_run0 :=
  box27686_17_gram754_run0_eq

private def box27686_17_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram754_run0 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram754_left : Option (Grid 12) := box27686_17_gram754_leftRows.map Grid.ofRows
private theorem box27686_17_gram754_left_eq : splitChild? row27686Orientation.signs box27686_17_gram754_run0 0 0 1 7 (-91901038730147) false = box27686_17_gram754_left := by decide +kernel

private def box27686_17_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram754_run0 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram754_right : Option (Grid 12) := box27686_17_gram754_rightRows.map Grid.ofRows
private theorem box27686_17_gram754_right_eq : splitChild? row27686Orientation.signs box27686_17_gram754_run0 0 0 1 7 (-91901038730147) true = box27686_17_gram754_right := by decide +kernel

private def box27686_17_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram754_left.bind (run row27686Orientation.signs 7 0x817287a182a1a281a27182718731))).map Grid.toRows)
private def box27686_17_gram755_run0 : Option (Grid 12) := box27686_17_gram755_run0Rows.map Grid.ofRows
private theorem box27686_17_gram755_run0_eq : (box27686_17_gram754_left.bind (run row27686Orientation.signs 7 0x817287a182a1a281a27182718731)) = box27686_17_gram755_run0 := by decide +kernel

private theorem box27686_17_gram755_run : box27686_17_gram754_left.bind (run row27686Orientation.signs 7 0x817287a182a1a281a27182718731) = box27686_17_gram755_run0 :=
  box27686_17_gram755_run0_eq

def box27686_17_gram755 : Tree 12 := .close 7 0x817287a182a1a281a27182718731
private theorem box27686_17_gram755_checked : box27686_17_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram754_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram755_run (by decide +kernel)

private def box27686_17_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram754_right.bind (run row27686Orientation.signs 7 0x71a881a787a1872182a1a2718731))).map Grid.toRows)
private def box27686_17_gram756_run0 : Option (Grid 12) := box27686_17_gram756_run0Rows.map Grid.ofRows
private theorem box27686_17_gram756_run0_eq : (box27686_17_gram754_right.bind (run row27686Orientation.signs 7 0x71a881a787a1872182a1a2718731)) = box27686_17_gram756_run0 := by decide +kernel

private theorem box27686_17_gram756_run : box27686_17_gram754_right.bind (run row27686Orientation.signs 7 0x71a881a787a1872182a1a2718731) = box27686_17_gram756_run0 :=
  box27686_17_gram756_run0_eq

def box27686_17_gram756 : Tree 12 := .close 7 0x71a881a787a1872182a1a2718731
private theorem box27686_17_gram756_checked : box27686_17_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram754_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram756_run (by decide +kernel)

def box27686_17_gram754 : Tree 12 := .split 10 0x82732130321021303210a2732130321021303271 1 7 (-91901038730147) box27686_17_gram755 box27686_17_gram756
private theorem box27686_17_gram754_checked : box27686_17_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram742_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram754_run box27686_17_gram754_left_eq box27686_17_gram754_right_eq box27686_17_gram755_checked box27686_17_gram756_checked

def box27686_17_gram742 : Tree 12 := .split 0 0x0 3 7 (87880863369495) box27686_17_gram743 box27686_17_gram754
private theorem box27686_17_gram742_checked : box27686_17_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram741_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram742_run box27686_17_gram742_left_eq box27686_17_gram742_right_eq box27686_17_gram743_checked box27686_17_gram754_checked

private theorem box27686_17_gram757_run : box27686_17_gram741_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram741_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram741_right

private def box27686_17_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram741_right 0 0 3 7 (87880863369495) false).map Grid.toRows)
private def box27686_17_gram757_left : Option (Grid 12) := box27686_17_gram757_leftRows.map Grid.ofRows
private theorem box27686_17_gram757_left_eq : splitChild? row27686Orientation.signs box27686_17_gram741_right 0 0 3 7 (87880863369495) false = box27686_17_gram757_left := by decide +kernel

private def box27686_17_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram741_right 0 0 3 7 (87880863369495) true).map Grid.toRows)
private def box27686_17_gram757_right : Option (Grid 12) := box27686_17_gram757_rightRows.map Grid.ofRows
private theorem box27686_17_gram757_right_eq : splitChild? row27686Orientation.signs box27686_17_gram741_right 0 0 3 7 (87880863369495) true = box27686_17_gram757_right := by decide +kernel

private theorem box27686_17_gram758_run : box27686_17_gram757_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram757_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram757_left

private def box27686_17_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram757_left 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram758_left : Option (Grid 12) := box27686_17_gram758_leftRows.map Grid.ofRows
private theorem box27686_17_gram758_left_eq : splitChild? row27686Orientation.signs box27686_17_gram757_left 0 0 1 10 (91901038730146) false = box27686_17_gram758_left := by decide +kernel

private def box27686_17_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram757_left 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram758_right : Option (Grid 12) := box27686_17_gram758_rightRows.map Grid.ofRows
private theorem box27686_17_gram758_right_eq : splitChild? row27686Orientation.signs box27686_17_gram757_left 0 0 1 10 (91901038730146) true = box27686_17_gram758_right := by decide +kernel

private theorem box27686_17_gram759_run : box27686_17_gram758_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram758_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram758_left

private def box27686_17_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram758_left 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram759_left : Option (Grid 12) := box27686_17_gram759_leftRows.map Grid.ofRows
private theorem box27686_17_gram759_left_eq : splitChild? row27686Orientation.signs box27686_17_gram758_left 0 0 1 7 (-91901038730147) false = box27686_17_gram759_left := by decide +kernel

private def box27686_17_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram758_left 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram759_right : Option (Grid 12) := box27686_17_gram759_rightRows.map Grid.ofRows
private theorem box27686_17_gram759_right_eq : splitChild? row27686Orientation.signs box27686_17_gram758_left 0 0 1 7 (-91901038730147) true = box27686_17_gram759_right := by decide +kernel

private def box27686_17_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram759_left.bind (run row27686Orientation.signs 21 0xa271a341403121303210a2734351a051a941213032102173507375a154a1a471a3714371327197317031))).map Grid.toRows)
private def box27686_17_gram760_run0 : Option (Grid 12) := box27686_17_gram760_run0Rows.map Grid.ofRows
private theorem box27686_17_gram760_run0_eq : (box27686_17_gram759_left.bind (run row27686Orientation.signs 21 0xa271a341403121303210a2734351a051a941213032102173507375a154a1a471a3714371327197317031)) = box27686_17_gram760_run0 := by decide +kernel

private theorem box27686_17_gram760_run : box27686_17_gram759_left.bind (run row27686Orientation.signs 21 0xa271a341403121303210a2734351a051a941213032102173507375a154a1a471a3714371327197317031) = box27686_17_gram760_run0 :=
  box27686_17_gram760_run0_eq

private def box27686_17_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram760_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
private def box27686_17_gram760_left : Option (Grid 12) := box27686_17_gram760_leftRows.map Grid.ofRows
private theorem box27686_17_gram760_left_eq : splitChild? row27686Orientation.signs box27686_17_gram760_run0 0 0 3 7 (75957669076354) false = box27686_17_gram760_left := by decide +kernel

private def box27686_17_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram760_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
private def box27686_17_gram760_right : Option (Grid 12) := box27686_17_gram760_rightRows.map Grid.ofRows
private theorem box27686_17_gram760_right_eq : splitChild? row27686Orientation.signs box27686_17_gram760_run0 0 0 3 7 (75957669076354) true = box27686_17_gram760_right := by decide +kernel

private def box27686_17_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram760_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_17_gram761_run0 : Option (Grid 12) := box27686_17_gram761_run0Rows.map Grid.ofRows
private theorem box27686_17_gram761_run0_eq : (box27686_17_gram760_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_17_gram761_run0 := by decide +kernel

private theorem box27686_17_gram761_run : box27686_17_gram760_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_17_gram761_run0 :=
  box27686_17_gram761_run0_eq

private def box27686_17_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram761_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram761_left : Option (Grid 12) := box27686_17_gram761_leftRows.map Grid.ofRows
private theorem box27686_17_gram761_left_eq : splitChild? row27686Orientation.signs box27686_17_gram761_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram761_left := by decide +kernel

private def box27686_17_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram761_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram761_right : Option (Grid 12) := box27686_17_gram761_rightRows.map Grid.ofRows
private theorem box27686_17_gram761_right_eq : splitChild? row27686Orientation.signs box27686_17_gram761_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram761_right := by decide +kernel

private def box27686_17_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram761_left.bind (run row27686Orientation.signs 11 0x987387a19840974084a787a384938073a37187317031))).map Grid.toRows)
private def box27686_17_gram762_run0 : Option (Grid 12) := box27686_17_gram762_run0Rows.map Grid.ofRows
private theorem box27686_17_gram762_run0_eq : (box27686_17_gram761_left.bind (run row27686Orientation.signs 11 0x987387a19840974084a787a384938073a37187317031)) = box27686_17_gram762_run0 := by decide +kernel

private theorem box27686_17_gram762_run : box27686_17_gram761_left.bind (run row27686Orientation.signs 11 0x987387a19840974084a787a384938073a37187317031) = box27686_17_gram762_run0 :=
  box27686_17_gram762_run0_eq

def box27686_17_gram762 : Tree 12 := .close 11 0x987387a19840974084a787a384938073a37187317031
private theorem box27686_17_gram762_checked : box27686_17_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram761_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram762_run (by decide +kernel)

private def box27686_17_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram761_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a39143a37143717031))).map Grid.toRows)
private def box27686_17_gram763_run0 : Option (Grid 12) := box27686_17_gram763_run0Rows.map Grid.ofRows
private theorem box27686_17_gram763_run0_eq : (box27686_17_gram761_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a39143a37143717031)) = box27686_17_gram763_run0 := by decide +kernel

private theorem box27686_17_gram763_run : box27686_17_gram761_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a39143a37143717031) = box27686_17_gram763_run0 :=
  box27686_17_gram763_run0_eq

def box27686_17_gram763 : Tree 12 := .close 9 0x987387a19871974087a39143a37143717031
private theorem box27686_17_gram763_checked : box27686_17_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram761_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram763_run (by decide +kernel)

def box27686_17_gram761 : Tree 12 := .split 2 0x40314371 1 7 (-103422215487223) box27686_17_gram762 box27686_17_gram763
private theorem box27686_17_gram761_checked : box27686_17_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram760_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram761_run box27686_17_gram761_left_eq box27686_17_gram761_right_eq box27686_17_gram762_checked box27686_17_gram763_checked

private def box27686_17_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram760_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a32187a0a94098302130a073807332717031))).map Grid.toRows)
private def box27686_17_gram764_run0 : Option (Grid 12) := box27686_17_gram764_run0Rows.map Grid.ofRows
private theorem box27686_17_gram764_run0_eq : (box27686_17_gram760_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a32187a0a94098302130a073807332717031)) = box27686_17_gram764_run0 := by decide +kernel

private theorem box27686_17_gram764_run : box27686_17_gram760_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a32187a0a94098302130a073807332717031) = box27686_17_gram764_run0 :=
  box27686_17_gram764_run0_eq

def box27686_17_gram764 : Tree 12 := .close 13 0x90a8a983807387a1a32187a0a94098302130a073807332717031
private theorem box27686_17_gram764_checked : box27686_17_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram760_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram764_run (by decide +kernel)

def box27686_17_gram760 : Tree 12 := .split 21 0xa271a341403121303210a2734351a051a941213032102173507375a154a1a471a3714371327197317031 3 7 (75957669076354) box27686_17_gram761 box27686_17_gram764
private theorem box27686_17_gram760_checked : box27686_17_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram759_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram760_run box27686_17_gram760_left_eq box27686_17_gram760_right_eq box27686_17_gram761_checked box27686_17_gram764_checked

private def box27686_17_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram759_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_17_gram765_run0 : Option (Grid 12) := box27686_17_gram765_run0Rows.map Grid.ofRows
private theorem box27686_17_gram765_run0_eq : (box27686_17_gram759_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_17_gram765_run0 := by decide +kernel

private theorem box27686_17_gram765_run : box27686_17_gram759_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_17_gram765_run0 :=
  box27686_17_gram765_run0_eq

private def box27686_17_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram765_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
private def box27686_17_gram765_left : Option (Grid 12) := box27686_17_gram765_leftRows.map Grid.ofRows
private theorem box27686_17_gram765_left_eq : splitChild? row27686Orientation.signs box27686_17_gram765_run0 0 0 3 7 (75957669076354) false = box27686_17_gram765_left := by decide +kernel

private def box27686_17_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram765_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
private def box27686_17_gram765_right : Option (Grid 12) := box27686_17_gram765_rightRows.map Grid.ofRows
private theorem box27686_17_gram765_right_eq : splitChild? row27686Orientation.signs box27686_17_gram765_run0 0 0 3 7 (75957669076354) true = box27686_17_gram765_right := by decide +kernel

private def box27686_17_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram765_left.bind (run row27686Orientation.signs 11 0x81748490983084a7807387a187a38493a37143717031))).map Grid.toRows)
private def box27686_17_gram766_run0 : Option (Grid 12) := box27686_17_gram766_run0Rows.map Grid.ofRows
private theorem box27686_17_gram766_run0_eq : (box27686_17_gram765_left.bind (run row27686Orientation.signs 11 0x81748490983084a7807387a187a38493a37143717031)) = box27686_17_gram766_run0 := by decide +kernel

private theorem box27686_17_gram766_run : box27686_17_gram765_left.bind (run row27686Orientation.signs 11 0x81748490983084a7807387a187a38493a37143717031) = box27686_17_gram766_run0 :=
  box27686_17_gram766_run0_eq

def box27686_17_gram766 : Tree 12 := .close 11 0x81748490983084a7807387a187a38493a37143717031
private theorem box27686_17_gram766_checked : box27686_17_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram765_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram766_run (by decide +kernel)

private def box27686_17_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram765_right.bind (run row27686Orientation.signs 14 0x874184a0849098308173807387a1403187a38493a073a37143717031))).map Grid.toRows)
private def box27686_17_gram767_run0 : Option (Grid 12) := box27686_17_gram767_run0Rows.map Grid.ofRows
private theorem box27686_17_gram767_run0_eq : (box27686_17_gram765_right.bind (run row27686Orientation.signs 14 0x874184a0849098308173807387a1403187a38493a073a37143717031)) = box27686_17_gram767_run0 := by decide +kernel

private theorem box27686_17_gram767_run : box27686_17_gram765_right.bind (run row27686Orientation.signs 14 0x874184a0849098308173807387a1403187a38493a073a37143717031) = box27686_17_gram767_run0 :=
  box27686_17_gram767_run0_eq

def box27686_17_gram767 : Tree 12 := .close 14 0x874184a0849098308173807387a1403187a38493a073a37143717031
private theorem box27686_17_gram767_checked : box27686_17_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram765_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram767_run (by decide +kernel)

def box27686_17_gram765 : Tree 12 := .split 3 0x435154a1a471 3 7 (75957669076354) box27686_17_gram766 box27686_17_gram767
private theorem box27686_17_gram765_checked : box27686_17_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram759_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram765_run box27686_17_gram765_left_eq box27686_17_gram765_right_eq box27686_17_gram766_checked box27686_17_gram767_checked

def box27686_17_gram759 : Tree 12 := .split 0 0x0 1 7 (-91901038730147) box27686_17_gram760 box27686_17_gram765
private theorem box27686_17_gram759_checked : box27686_17_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram758_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram759_run box27686_17_gram759_left_eq box27686_17_gram759_right_eq box27686_17_gram760_checked box27686_17_gram765_checked

private theorem box27686_17_gram768_run : box27686_17_gram758_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram758_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram758_right

private def box27686_17_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram758_right 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram768_left : Option (Grid 12) := box27686_17_gram768_leftRows.map Grid.ofRows
private theorem box27686_17_gram768_left_eq : splitChild? row27686Orientation.signs box27686_17_gram758_right 0 0 1 7 (-91901038730147) false = box27686_17_gram768_left := by decide +kernel

private def box27686_17_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram758_right 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram768_right : Option (Grid 12) := box27686_17_gram768_rightRows.map Grid.ofRows
private theorem box27686_17_gram768_right_eq : splitChild? row27686Orientation.signs box27686_17_gram758_right 0 0 1 7 (-91901038730147) true = box27686_17_gram768_right := by decide +kernel

private def box27686_17_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram768_left.bind (run row27686Orientation.signs 11 0xa34140314351a051a941507375a154a1a47143717031))).map Grid.toRows)
private def box27686_17_gram769_run0 : Option (Grid 12) := box27686_17_gram769_run0Rows.map Grid.ofRows
private theorem box27686_17_gram769_run0_eq : (box27686_17_gram768_left.bind (run row27686Orientation.signs 11 0xa34140314351a051a941507375a154a1a47143717031)) = box27686_17_gram769_run0 := by decide +kernel

private theorem box27686_17_gram769_run : box27686_17_gram768_left.bind (run row27686Orientation.signs 11 0xa34140314351a051a941507375a154a1a47143717031) = box27686_17_gram769_run0 :=
  box27686_17_gram769_run0_eq

private def box27686_17_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram769_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
private def box27686_17_gram769_left : Option (Grid 12) := box27686_17_gram769_leftRows.map Grid.ofRows
private theorem box27686_17_gram769_left_eq : splitChild? row27686Orientation.signs box27686_17_gram769_run0 0 0 3 7 (75957669076354) false = box27686_17_gram769_left := by decide +kernel

private def box27686_17_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram769_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
private def box27686_17_gram769_right : Option (Grid 12) := box27686_17_gram769_rightRows.map Grid.ofRows
private theorem box27686_17_gram769_right_eq : splitChild? row27686Orientation.signs box27686_17_gram769_run0 0 0 3 7 (75957669076354) true = box27686_17_gram769_right := by decide +kernel

private def box27686_17_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram769_left.bind (run row27686Orientation.signs 18 0x9174978387a198a087a0807387a09830a983807387a0a940807387a09173a07380737031))).map Grid.toRows)
private def box27686_17_gram770_run0 : Option (Grid 12) := box27686_17_gram770_run0Rows.map Grid.ofRows
private theorem box27686_17_gram770_run0_eq : (box27686_17_gram769_left.bind (run row27686Orientation.signs 18 0x9174978387a198a087a0807387a09830a983807387a0a940807387a09173a07380737031)) = box27686_17_gram770_run0 := by decide +kernel

private theorem box27686_17_gram770_run : box27686_17_gram769_left.bind (run row27686Orientation.signs 18 0x9174978387a198a087a0807387a09830a983807387a0a940807387a09173a07380737031) = box27686_17_gram770_run0 :=
  box27686_17_gram770_run0_eq

def box27686_17_gram770 : Tree 12 := .close 18 0x9174978387a198a087a0807387a09830a983807387a0a940807387a09173a07380737031
private theorem box27686_17_gram770_checked : box27686_17_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram769_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram770_run (by decide +kernel)

private def box27686_17_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram769_right.bind (run row27686Orientation.signs 15 0x90a8a98380739841843187a084a0a940983084a79173a073807387317031))).map Grid.toRows)
private def box27686_17_gram771_run0 : Option (Grid 12) := box27686_17_gram771_run0Rows.map Grid.ofRows
private theorem box27686_17_gram771_run0_eq : (box27686_17_gram769_right.bind (run row27686Orientation.signs 15 0x90a8a98380739841843187a084a0a940983084a79173a073807387317031)) = box27686_17_gram771_run0 := by decide +kernel

private theorem box27686_17_gram771_run : box27686_17_gram769_right.bind (run row27686Orientation.signs 15 0x90a8a98380739841843187a084a0a940983084a79173a073807387317031) = box27686_17_gram771_run0 :=
  box27686_17_gram771_run0_eq

def box27686_17_gram771 : Tree 12 := .close 15 0x90a8a98380739841843187a084a0a940983084a79173a073807387317031
private theorem box27686_17_gram771_checked : box27686_17_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram769_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram771_run (by decide +kernel)

def box27686_17_gram769 : Tree 12 := .split 11 0xa34140314351a051a941507375a154a1a47143717031 3 7 (75957669076354) box27686_17_gram770 box27686_17_gram771
private theorem box27686_17_gram769_checked : box27686_17_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram768_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram769_run box27686_17_gram769_left_eq box27686_17_gram769_right_eq box27686_17_gram770_checked box27686_17_gram771_checked

private def box27686_17_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram768_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
private def box27686_17_gram772_run0 : Option (Grid 12) := box27686_17_gram772_run0Rows.map Grid.ofRows
private theorem box27686_17_gram772_run0_eq : (box27686_17_gram768_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_17_gram772_run0 := by decide +kernel

private theorem box27686_17_gram772_run : box27686_17_gram768_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_17_gram772_run0 :=
  box27686_17_gram772_run0_eq

private def box27686_17_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram772_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
private def box27686_17_gram772_left : Option (Grid 12) := box27686_17_gram772_leftRows.map Grid.ofRows
private theorem box27686_17_gram772_left_eq : splitChild? row27686Orientation.signs box27686_17_gram772_run0 0 0 3 7 (75957669076354) false = box27686_17_gram772_left := by decide +kernel

private def box27686_17_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram772_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
private def box27686_17_gram772_right : Option (Grid 12) := box27686_17_gram772_rightRows.map Grid.ofRows
private theorem box27686_17_gram772_right_eq : splitChild? row27686Orientation.signs box27686_17_gram772_run0 0 0 3 7 (75957669076354) true = box27686_17_gram772_right := by decide +kernel

private def box27686_17_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram772_left.bind (run row27686Orientation.signs 3 0x403143717031))).map Grid.toRows)
private def box27686_17_gram773_run0 : Option (Grid 12) := box27686_17_gram773_run0Rows.map Grid.ofRows
private theorem box27686_17_gram773_run0_eq : (box27686_17_gram772_left.bind (run row27686Orientation.signs 3 0x403143717031)) = box27686_17_gram773_run0 := by decide +kernel

private theorem box27686_17_gram773_run : box27686_17_gram772_left.bind (run row27686Orientation.signs 3 0x403143717031) = box27686_17_gram773_run0 :=
  box27686_17_gram773_run0_eq

private def box27686_17_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram773_run0 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram773_left : Option (Grid 12) := box27686_17_gram773_leftRows.map Grid.ofRows
private theorem box27686_17_gram773_left_eq : splitChild? row27686Orientation.signs box27686_17_gram773_run0 0 0 1 10 (103422215487222) false = box27686_17_gram773_left := by decide +kernel

private def box27686_17_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram773_run0 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram773_right : Option (Grid 12) := box27686_17_gram773_rightRows.map Grid.ofRows
private theorem box27686_17_gram773_right_eq : splitChild? row27686Orientation.signs box27686_17_gram773_run0 0 0 1 10 (103422215487222) true = box27686_17_gram773_right := by decide +kernel

private def box27686_17_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram773_left.bind (run row27686Orientation.signs 17 0xa084a073a081408184718741a3418490984084938473a073807387a187a3a471a371))).map Grid.toRows)
private def box27686_17_gram774_run0 : Option (Grid 12) := box27686_17_gram774_run0Rows.map Grid.ofRows
private theorem box27686_17_gram774_run0_eq : (box27686_17_gram773_left.bind (run row27686Orientation.signs 17 0xa084a073a081408184718741a3418490984084938473a073807387a187a3a471a371)) = box27686_17_gram774_run0 := by decide +kernel

private theorem box27686_17_gram774_run : box27686_17_gram773_left.bind (run row27686Orientation.signs 17 0xa084a073a081408184718741a3418490984084938473a073807387a187a3a471a371) = box27686_17_gram774_run0 :=
  box27686_17_gram774_run0_eq

def box27686_17_gram774 : Tree 12 := .close 17 0xa084a073a081408184718741a3418490984084938473a073807387a187a3a471a371
private theorem box27686_17_gram774_checked : box27686_17_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram773_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram774_run (by decide +kernel)

private def box27686_17_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram773_right.bind (run row27686Orientation.signs 11 0x7193978387a18190917497839830807387a187a3a341))).map Grid.toRows)
private def box27686_17_gram775_run0 : Option (Grid 12) := box27686_17_gram775_run0Rows.map Grid.ofRows
private theorem box27686_17_gram775_run0_eq : (box27686_17_gram773_right.bind (run row27686Orientation.signs 11 0x7193978387a18190917497839830807387a187a3a341)) = box27686_17_gram775_run0 := by decide +kernel

private theorem box27686_17_gram775_run : box27686_17_gram773_right.bind (run row27686Orientation.signs 11 0x7193978387a18190917497839830807387a187a3a341) = box27686_17_gram775_run0 :=
  box27686_17_gram775_run0_eq

def box27686_17_gram775 : Tree 12 := .close 11 0x7193978387a18190917497839830807387a187a3a341
private theorem box27686_17_gram775_checked : box27686_17_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram773_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram775_run (by decide +kernel)

def box27686_17_gram773 : Tree 12 := .split 3 0x403143717031 1 10 (103422215487222) box27686_17_gram774 box27686_17_gram775
private theorem box27686_17_gram773_checked : box27686_17_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram772_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram773_run box27686_17_gram773_left_eq box27686_17_gram773_right_eq box27686_17_gram774_checked box27686_17_gram775_checked

private def box27686_17_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram772_right.bind (run row27686Orientation.signs 4 0x5073403143717031))).map Grid.toRows)
private def box27686_17_gram776_run0 : Option (Grid 12) := box27686_17_gram776_run0Rows.map Grid.ofRows
private theorem box27686_17_gram776_run0_eq : (box27686_17_gram772_right.bind (run row27686Orientation.signs 4 0x5073403143717031)) = box27686_17_gram776_run0 := by decide +kernel

private theorem box27686_17_gram776_run : box27686_17_gram772_right.bind (run row27686Orientation.signs 4 0x5073403143717031) = box27686_17_gram776_run0 :=
  box27686_17_gram776_run0_eq

private def box27686_17_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram776_run0 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram776_left : Option (Grid 12) := box27686_17_gram776_leftRows.map Grid.ofRows
private theorem box27686_17_gram776_left_eq : splitChild? row27686Orientation.signs box27686_17_gram776_run0 0 0 1 10 (103422215487222) false = box27686_17_gram776_left := by decide +kernel

private def box27686_17_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram776_run0 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram776_right : Option (Grid 12) := box27686_17_gram776_rightRows.map Grid.ofRows
private theorem box27686_17_gram776_right_eq : splitChild? row27686Orientation.signs box27686_17_gram776_run0 0 0 1 10 (103422215487222) true = box27686_17_gram776_right := by decide +kernel

private def box27686_17_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram776_left.bind (run row27686Orientation.signs 10 0x817484a0849098308493a073807387a187a3a371))).map Grid.toRows)
private def box27686_17_gram777_run0 : Option (Grid 12) := box27686_17_gram777_run0Rows.map Grid.ofRows
private theorem box27686_17_gram777_run0_eq : (box27686_17_gram776_left.bind (run row27686Orientation.signs 10 0x817484a0849098308493a073807387a187a3a371)) = box27686_17_gram777_run0 := by decide +kernel

private theorem box27686_17_gram777_run : box27686_17_gram776_left.bind (run row27686Orientation.signs 10 0x817484a0849098308493a073807387a187a3a371) = box27686_17_gram777_run0 :=
  box27686_17_gram777_run0_eq

def box27686_17_gram777 : Tree 12 := .close 10 0x817484a0849098308493a073807387a187a3a371
private theorem box27686_17_gram777_checked : box27686_17_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram776_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram777_run (by decide +kernel)

private def box27686_17_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram776_right.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_17_gram778_run0 : Option (Grid 12) := box27686_17_gram778_run0Rows.map Grid.ofRows
private theorem box27686_17_gram778_run0_eq : (box27686_17_gram776_right.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_17_gram778_run0 := by decide +kernel

private theorem box27686_17_gram778_run : box27686_17_gram776_right.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_17_gram778_run0 :=
  box27686_17_gram778_run0_eq

private def box27686_17_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram778_run0 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram778_left : Option (Grid 12) := box27686_17_gram778_leftRows.map Grid.ofRows
private theorem box27686_17_gram778_left_eq : splitChild? row27686Orientation.signs box27686_17_gram778_run0 0 0 1 7 (-80379861973071) false = box27686_17_gram778_left := by decide +kernel

private def box27686_17_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram778_run0 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram778_right : Option (Grid 12) := box27686_17_gram778_rightRows.map Grid.ofRows
private theorem box27686_17_gram778_right_eq : splitChild? row27686Orientation.signs box27686_17_gram778_run0 0 0 1 7 (-80379861973071) true = box27686_17_gram778_right := by decide +kernel

private def box27686_17_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram778_left.bind (run row27686Orientation.signs 20 0x9174978391838173984387a184a198a084a0a940984084a787a380a384939173a073a471a3714371))).map Grid.toRows)
private def box27686_17_gram779_run0 : Option (Grid 12) := box27686_17_gram779_run0Rows.map Grid.ofRows
private theorem box27686_17_gram779_run0_eq : (box27686_17_gram778_left.bind (run row27686Orientation.signs 20 0x9174978391838173984387a184a198a084a0a940984084a787a380a384939173a073a471a3714371)) = box27686_17_gram779_run0 := by decide +kernel

private theorem box27686_17_gram779_run : box27686_17_gram778_left.bind (run row27686Orientation.signs 20 0x9174978391838173984387a184a198a084a0a940984084a787a380a384939173a073a471a3714371) = box27686_17_gram779_run0 :=
  box27686_17_gram779_run0_eq

def box27686_17_gram779 : Tree 12 := .close 20 0x9174978391838173984387a184a198a084a0a940984084a787a380a384939173a073a471a3714371
private theorem box27686_17_gram779_checked : box27686_17_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram778_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram779_run (by decide +kernel)

private def box27686_17_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram778_right.bind (run row27686Orientation.signs 21 0x10a881a480a4a08481748493807387a184a198a084a0a940983084a787a380a3a073a471a37143717031))).map Grid.toRows)
private def box27686_17_gram780_run0 : Option (Grid 12) := box27686_17_gram780_run0Rows.map Grid.ofRows
private theorem box27686_17_gram780_run0_eq : (box27686_17_gram778_right.bind (run row27686Orientation.signs 21 0x10a881a480a4a08481748493807387a184a198a084a0a940983084a787a380a3a073a471a37143717031)) = box27686_17_gram780_run0 := by decide +kernel

private theorem box27686_17_gram780_run : box27686_17_gram778_right.bind (run row27686Orientation.signs 21 0x10a881a480a4a08481748493807387a184a198a084a0a940983084a787a380a3a073a471a37143717031) = box27686_17_gram780_run0 :=
  box27686_17_gram780_run0_eq

def box27686_17_gram780 : Tree 12 := .close 21 0x10a881a480a4a08481748493807387a184a198a084a0a940983084a787a380a3a073a471a37143717031
private theorem box27686_17_gram780_checked : box27686_17_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram778_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram780_run (by decide +kernel)

def box27686_17_gram778 : Tree 12 := .split 2 0xa051a941 1 7 (-80379861973071) box27686_17_gram779 box27686_17_gram780
private theorem box27686_17_gram778_checked : box27686_17_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram776_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram778_run box27686_17_gram778_left_eq box27686_17_gram778_right_eq box27686_17_gram779_checked box27686_17_gram780_checked

def box27686_17_gram776 : Tree 12 := .split 4 0x5073403143717031 1 10 (103422215487222) box27686_17_gram777 box27686_17_gram778
private theorem box27686_17_gram776_checked : box27686_17_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram772_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram776_run box27686_17_gram776_left_eq box27686_17_gram776_right_eq box27686_17_gram777_checked box27686_17_gram778_checked

def box27686_17_gram772 : Tree 12 := .split 4 0x435175a154a1a471 3 7 (75957669076354) box27686_17_gram773 box27686_17_gram776
private theorem box27686_17_gram772_checked : box27686_17_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram768_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram772_run box27686_17_gram772_left_eq box27686_17_gram772_right_eq box27686_17_gram773_checked box27686_17_gram776_checked

def box27686_17_gram768 : Tree 12 := .split 0 0x0 1 7 (-91901038730147) box27686_17_gram769 box27686_17_gram772
private theorem box27686_17_gram768_checked : box27686_17_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram758_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram768_run box27686_17_gram768_left_eq box27686_17_gram768_right_eq box27686_17_gram769_checked box27686_17_gram772_checked

def box27686_17_gram758 : Tree 12 := .split 0 0x0 1 10 (91901038730146) box27686_17_gram759 box27686_17_gram768
private theorem box27686_17_gram758_checked : box27686_17_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram757_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram758_run box27686_17_gram758_left_eq box27686_17_gram758_right_eq box27686_17_gram759_checked box27686_17_gram768_checked

private def box27686_17_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram757_right.bind (run row27686Orientation.signs 7 0x21303210a2732130321021303271))).map Grid.toRows)
private def box27686_17_gram781_run0 : Option (Grid 12) := box27686_17_gram781_run0Rows.map Grid.ofRows
private theorem box27686_17_gram781_run0_eq : (box27686_17_gram757_right.bind (run row27686Orientation.signs 7 0x21303210a2732130321021303271)) = box27686_17_gram781_run0 := by decide +kernel

private theorem box27686_17_gram781_run : box27686_17_gram757_right.bind (run row27686Orientation.signs 7 0x21303210a2732130321021303271) = box27686_17_gram781_run0 :=
  box27686_17_gram781_run0_eq

private def box27686_17_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram781_run0 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram781_left : Option (Grid 12) := box27686_17_gram781_leftRows.map Grid.ofRows
private theorem box27686_17_gram781_left_eq : splitChild? row27686Orientation.signs box27686_17_gram781_run0 0 0 1 10 (91901038730146) false = box27686_17_gram781_left := by decide +kernel

private def box27686_17_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram781_run0 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram781_right : Option (Grid 12) := box27686_17_gram781_rightRows.map Grid.ofRows
private theorem box27686_17_gram781_right_eq : splitChild? row27686Orientation.signs box27686_17_gram781_run0 0 0 1 10 (91901038730146) true = box27686_17_gram781_right := by decide +kernel

private theorem box27686_17_gram782_run : box27686_17_gram781_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram781_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram781_left

private def box27686_17_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram781_left 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram782_left : Option (Grid 12) := box27686_17_gram782_leftRows.map Grid.ofRows
private theorem box27686_17_gram782_left_eq : splitChild? row27686Orientation.signs box27686_17_gram781_left 0 0 1 7 (-91901038730147) false = box27686_17_gram782_left := by decide +kernel

private def box27686_17_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram781_left 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram782_right : Option (Grid 12) := box27686_17_gram782_rightRows.map Grid.ofRows
private theorem box27686_17_gram782_right_eq : splitChild? row27686Orientation.signs box27686_17_gram781_left 0 0 1 7 (-91901038730147) true = box27686_17_gram782_right := by decide +kernel

private def box27686_17_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram782_left.bind (run row27686Orientation.signs 7 0xa18787a5857387a175a187317531))).map Grid.toRows)
private def box27686_17_gram783_run0 : Option (Grid 12) := box27686_17_gram783_run0Rows.map Grid.ofRows
private theorem box27686_17_gram783_run0_eq : (box27686_17_gram782_left.bind (run row27686Orientation.signs 7 0xa18787a5857387a175a187317531)) = box27686_17_gram783_run0 := by decide +kernel

private theorem box27686_17_gram783_run : box27686_17_gram782_left.bind (run row27686Orientation.signs 7 0xa18787a5857387a175a187317531) = box27686_17_gram783_run0 :=
  box27686_17_gram783_run0_eq

def box27686_17_gram783 : Tree 12 := .close 7 0xa18787a5857387a175a187317531
private theorem box27686_17_gram783_checked : box27686_17_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram782_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram783_run (by decide +kernel)

private def box27686_17_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram782_right.bind (run row27686Orientation.signs 13 0x98404351a05184a78073507375a154a1a4718471a27187317031))).map Grid.toRows)
private def box27686_17_gram784_run0 : Option (Grid 12) := box27686_17_gram784_run0Rows.map Grid.ofRows
private theorem box27686_17_gram784_run0_eq : (box27686_17_gram782_right.bind (run row27686Orientation.signs 13 0x98404351a05184a78073507375a154a1a4718471a27187317031)) = box27686_17_gram784_run0 := by decide +kernel

private theorem box27686_17_gram784_run : box27686_17_gram782_right.bind (run row27686Orientation.signs 13 0x98404351a05184a78073507375a154a1a4718471a27187317031) = box27686_17_gram784_run0 :=
  box27686_17_gram784_run0_eq

private def box27686_17_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram784_run0 0 0 3 7 (99804057662636) false).map Grid.toRows)
private def box27686_17_gram784_left : Option (Grid 12) := box27686_17_gram784_leftRows.map Grid.ofRows
private theorem box27686_17_gram784_left_eq : splitChild? row27686Orientation.signs box27686_17_gram784_run0 0 0 3 7 (99804057662636) false = box27686_17_gram784_left := by decide +kernel

private def box27686_17_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram784_run0 0 0 3 7 (99804057662636) true).map Grid.toRows)
private def box27686_17_gram784_right : Option (Grid 12) := box27686_17_gram784_rightRows.map Grid.ofRows
private theorem box27686_17_gram784_right_eq : splitChild? row27686Orientation.signs box27686_17_gram784_run0 0 0 3 7 (99804057662636) true = box27686_17_gram784_right := by decide +kernel

private def box27686_17_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram784_left.bind (run row27686Orientation.signs 17 0x8174817387a184a08490984084a7807387a282a1403184938273a073a37143717031))).map Grid.toRows)
private def box27686_17_gram785_run0 : Option (Grid 12) := box27686_17_gram785_run0Rows.map Grid.ofRows
private theorem box27686_17_gram785_run0_eq : (box27686_17_gram784_left.bind (run row27686Orientation.signs 17 0x8174817387a184a08490984084a7807387a282a1403184938273a073a37143717031)) = box27686_17_gram785_run0 := by decide +kernel

private theorem box27686_17_gram785_run : box27686_17_gram784_left.bind (run row27686Orientation.signs 17 0x8174817387a184a08490984084a7807387a282a1403184938273a073a37143717031) = box27686_17_gram785_run0 :=
  box27686_17_gram785_run0_eq

def box27686_17_gram785 : Tree 12 := .close 17 0x8174817387a184a08490984084a7807387a282a1403184938273a073a37143717031
private theorem box27686_17_gram785_checked : box27686_17_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram784_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram785_run (by decide +kernel)

private def box27686_17_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram784_right.bind (run row27686Orientation.signs 9 0x87a1873187a071a8a0738073a37187317031))).map Grid.toRows)
private def box27686_17_gram786_run0 : Option (Grid 12) := box27686_17_gram786_run0Rows.map Grid.ofRows
private theorem box27686_17_gram786_run0_eq : (box27686_17_gram784_right.bind (run row27686Orientation.signs 9 0x87a1873187a071a8a0738073a37187317031)) = box27686_17_gram786_run0 := by decide +kernel

private theorem box27686_17_gram786_run : box27686_17_gram784_right.bind (run row27686Orientation.signs 9 0x87a1873187a071a8a0738073a37187317031) = box27686_17_gram786_run0 :=
  box27686_17_gram786_run0_eq

def box27686_17_gram786 : Tree 12 := .close 9 0x87a1873187a071a8a0738073a37187317031
private theorem box27686_17_gram786_checked : box27686_17_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram784_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram786_run (by decide +kernel)

def box27686_17_gram784 : Tree 12 := .split 13 0x98404351a05184a78073507375a154a1a4718471a27187317031 3 7 (99804057662636) box27686_17_gram785 box27686_17_gram786
private theorem box27686_17_gram784_checked : box27686_17_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram782_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram784_run box27686_17_gram784_left_eq box27686_17_gram784_right_eq box27686_17_gram785_checked box27686_17_gram786_checked

def box27686_17_gram782 : Tree 12 := .split 0 0x0 1 7 (-91901038730147) box27686_17_gram783 box27686_17_gram784
private theorem box27686_17_gram782_checked : box27686_17_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram781_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram782_run box27686_17_gram782_left_eq box27686_17_gram782_right_eq box27686_17_gram783_checked box27686_17_gram784_checked

private theorem box27686_17_gram787_run : box27686_17_gram781_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram781_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram781_right

private def box27686_17_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram781_right 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram787_left : Option (Grid 12) := box27686_17_gram787_leftRows.map Grid.ofRows
private theorem box27686_17_gram787_left_eq : splitChild? row27686Orientation.signs box27686_17_gram781_right 0 0 1 7 (-91901038730147) false = box27686_17_gram787_left := by decide +kernel

private def box27686_17_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram781_right 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram787_right : Option (Grid 12) := box27686_17_gram787_rightRows.map Grid.ofRows
private theorem box27686_17_gram787_right_eq : splitChild? row27686Orientation.signs box27686_17_gram781_right 0 0 1 7 (-91901038730147) true = box27686_17_gram787_right := by decide +kernel

private def box27686_17_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram787_left.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531))).map Grid.toRows)
private def box27686_17_gram788_run0 : Option (Grid 12) := box27686_17_gram788_run0Rows.map Grid.ofRows
private theorem box27686_17_gram788_run0_eq : (box27686_17_gram787_left.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531)) = box27686_17_gram788_run0 := by decide +kernel

private theorem box27686_17_gram788_run : box27686_17_gram787_left.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531) = box27686_17_gram788_run0 :=
  box27686_17_gram788_run0_eq

def box27686_17_gram788 : Tree 12 := .close 7 0x73212130321071a5217332717531
private theorem box27686_17_gram788_checked : box27686_17_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram787_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram788_run (by decide +kernel)

private def box27686_17_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram787_right.bind (run row27686Orientation.signs 16 0x4031984084934351a051a941983084a78073507375a154a1a471437187317031))).map Grid.toRows)
private def box27686_17_gram789_run0 : Option (Grid 12) := box27686_17_gram789_run0Rows.map Grid.ofRows
private theorem box27686_17_gram789_run0_eq : (box27686_17_gram787_right.bind (run row27686Orientation.signs 16 0x4031984084934351a051a941983084a78073507375a154a1a471437187317031)) = box27686_17_gram789_run0 := by decide +kernel

private theorem box27686_17_gram789_run : box27686_17_gram787_right.bind (run row27686Orientation.signs 16 0x4031984084934351a051a941983084a78073507375a154a1a471437187317031) = box27686_17_gram789_run0 :=
  box27686_17_gram789_run0_eq

private def box27686_17_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram789_run0 0 0 3 7 (99804057662636) false).map Grid.toRows)
private def box27686_17_gram789_left : Option (Grid 12) := box27686_17_gram789_leftRows.map Grid.ofRows
private theorem box27686_17_gram789_left_eq : splitChild? row27686Orientation.signs box27686_17_gram789_run0 0 0 3 7 (99804057662636) false = box27686_17_gram789_left := by decide +kernel

private def box27686_17_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram789_run0 0 0 3 7 (99804057662636) true).map Grid.toRows)
private def box27686_17_gram789_right : Option (Grid 12) := box27686_17_gram789_rightRows.map Grid.ofRows
private theorem box27686_17_gram789_right_eq : splitChild? row27686Orientation.signs box27686_17_gram789_run0 0 0 3 7 (99804057662636) true = box27686_17_gram789_right := by decide +kernel

private def box27686_17_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram789_left.bind (run row27686Orientation.signs 32 0x807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a08493807398a087a0a9409840a9839173a0738073a3717031))).map Grid.toRows)
private def box27686_17_gram790_run0 : Option (Grid 12) := box27686_17_gram790_run0Rows.map Grid.ofRows
private theorem box27686_17_gram790_run0_eq : (box27686_17_gram789_left.bind (run row27686Orientation.signs 32 0x807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a08493807398a087a0a9409840a9839173a0738073a3717031)) = box27686_17_gram790_run0 := by decide +kernel

private def box27686_17_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram790_run0.bind (run row27686Orientation.signs 1 0x8073))).map Grid.toRows)
private def box27686_17_gram790_run32 : Option (Grid 12) := box27686_17_gram790_run32Rows.map Grid.ofRows
private theorem box27686_17_gram790_run32_eq : (box27686_17_gram790_run0.bind (run row27686Orientation.signs 1 0x8073)) = box27686_17_gram790_run32 := by decide +kernel

private theorem box27686_17_gram790_run : box27686_17_gram789_left.bind (run row27686Orientation.signs 33 0x807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a08493807398a087a0a9409840a9839173a0738073a3717031) = box27686_17_gram790_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a08493807398a087a0a9409840a9839173a0738073a3717031 box27686_17_gram790_run0_eq (box27686_17_gram790_run32_eq)

private def box27686_17_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram790_run32 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram790_left : Option (Grid 12) := box27686_17_gram790_leftRows.map Grid.ofRows
private theorem box27686_17_gram790_left_eq : splitChild? row27686Orientation.signs box27686_17_gram790_run32 0 0 1 10 (103422215487222) false = box27686_17_gram790_left := by decide +kernel

private def box27686_17_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram790_run32 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram790_right : Option (Grid 12) := box27686_17_gram790_rightRows.map Grid.ofRows
private theorem box27686_17_gram790_right_eq : splitChild? row27686Orientation.signs box27686_17_gram790_run32 0 0 1 10 (103422215487222) true = box27686_17_gram790_right := by decide +kernel

private def box27686_17_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram790_left.bind (run row27686Orientation.signs 7 0x917497839183817387a187a09840))).map Grid.toRows)
private def box27686_17_gram791_run0 : Option (Grid 12) := box27686_17_gram791_run0Rows.map Grid.ofRows
private theorem box27686_17_gram791_run0_eq : (box27686_17_gram790_left.bind (run row27686Orientation.signs 7 0x917497839183817387a187a09840)) = box27686_17_gram791_run0 := by decide +kernel

private theorem box27686_17_gram791_run : box27686_17_gram790_left.bind (run row27686Orientation.signs 7 0x917497839183817387a187a09840) = box27686_17_gram791_run0 :=
  box27686_17_gram791_run0_eq

def box27686_17_gram791 : Tree 12 := .close 7 0x917497839183817387a187a09840
private theorem box27686_17_gram791_checked : box27686_17_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram790_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram791_run (by decide +kernel)

private def box27686_17_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram790_right.bind (run row27686Orientation.signs 14 0xa9719731a9809810719491749783807387a198a087a0a073a371a051))).map Grid.toRows)
private def box27686_17_gram792_run0 : Option (Grid 12) := box27686_17_gram792_run0Rows.map Grid.ofRows
private theorem box27686_17_gram792_run0_eq : (box27686_17_gram790_right.bind (run row27686Orientation.signs 14 0xa9719731a9809810719491749783807387a198a087a0a073a371a051)) = box27686_17_gram792_run0 := by decide +kernel

private theorem box27686_17_gram792_run : box27686_17_gram790_right.bind (run row27686Orientation.signs 14 0xa9719731a9809810719491749783807387a198a087a0a073a371a051) = box27686_17_gram792_run0 :=
  box27686_17_gram792_run0_eq

def box27686_17_gram792 : Tree 12 := .close 14 0xa9719731a9809810719491749783807387a198a087a0a073a371a051
private theorem box27686_17_gram792_checked : box27686_17_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram790_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram792_run (by decide +kernel)

def box27686_17_gram790 : Tree 12 := .split 33 0x807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a08493807398a087a0a9409840a9839173a0738073a3717031 1 10 (103422215487222) box27686_17_gram791 box27686_17_gram792
private theorem box27686_17_gram790_checked : box27686_17_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram789_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram790_run box27686_17_gram790_left_eq box27686_17_gram790_right_eq box27686_17_gram791_checked box27686_17_gram792_checked

private def box27686_17_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram789_right.bind (run row27686Orientation.signs 17 0x97317194917497839183817387a1984187a084a0849098409173a0738073a3717031))).map Grid.toRows)
private def box27686_17_gram793_run0 : Option (Grid 12) := box27686_17_gram793_run0Rows.map Grid.ofRows
private theorem box27686_17_gram793_run0_eq : (box27686_17_gram789_right.bind (run row27686Orientation.signs 17 0x97317194917497839183817387a1984187a084a0849098409173a0738073a3717031)) = box27686_17_gram793_run0 := by decide +kernel

private theorem box27686_17_gram793_run : box27686_17_gram789_right.bind (run row27686Orientation.signs 17 0x97317194917497839183817387a1984187a084a0849098409173a0738073a3717031) = box27686_17_gram793_run0 :=
  box27686_17_gram793_run0_eq

def box27686_17_gram793 : Tree 12 := .close 17 0x97317194917497839183817387a1984187a084a0849098409173a0738073a3717031
private theorem box27686_17_gram793_checked : box27686_17_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram789_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram793_run (by decide +kernel)

def box27686_17_gram789 : Tree 12 := .split 16 0x4031984084934351a051a941983084a78073507375a154a1a471437187317031 3 7 (99804057662636) box27686_17_gram790 box27686_17_gram793
private theorem box27686_17_gram789_checked : box27686_17_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram787_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram789_run box27686_17_gram789_left_eq box27686_17_gram789_right_eq box27686_17_gram790_checked box27686_17_gram793_checked

def box27686_17_gram787 : Tree 12 := .split 0 0x0 1 7 (-91901038730147) box27686_17_gram788 box27686_17_gram789
private theorem box27686_17_gram787_checked : box27686_17_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram781_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram787_run box27686_17_gram787_left_eq box27686_17_gram787_right_eq box27686_17_gram788_checked box27686_17_gram789_checked

def box27686_17_gram781 : Tree 12 := .split 7 0x21303210a2732130321021303271 1 10 (91901038730146) box27686_17_gram782 box27686_17_gram787
private theorem box27686_17_gram781_checked : box27686_17_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram757_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram781_run box27686_17_gram781_left_eq box27686_17_gram781_right_eq box27686_17_gram782_checked box27686_17_gram787_checked

def box27686_17_gram757 : Tree 12 := .split 0 0x0 3 7 (87880863369495) box27686_17_gram758 box27686_17_gram781
private theorem box27686_17_gram757_checked : box27686_17_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram741_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram757_run box27686_17_gram757_left_eq box27686_17_gram757_right_eq box27686_17_gram758_checked box27686_17_gram781_checked

def box27686_17_gram741 : Tree 12 := .split 0 0x0 1 10 (68858685215994) box27686_17_gram742 box27686_17_gram757
theorem box27686_17_gram741_checked : box27686_17_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram740_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram741_run box27686_17_gram741_left_eq box27686_17_gram741_right_eq box27686_17_gram742_checked box27686_17_gram757_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
