module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram715_run : box27686_16_gram714_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram714_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram714_left

private def box27686_16_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram714_left 0 0 1 10 (68405297885429) false).map Grid.toRows)
private def box27686_16_gram715_left : Option (Grid 12) := box27686_16_gram715_leftRows.map Grid.ofRows
private theorem box27686_16_gram715_left_eq : splitChild? row27686Orientation.signs box27686_16_gram714_left 0 0 1 10 (68405297885429) false = box27686_16_gram715_left := by decide +kernel

private def box27686_16_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram714_left 0 0 1 10 (68405297885429) true).map Grid.toRows)
private def box27686_16_gram715_right : Option (Grid 12) := box27686_16_gram715_rightRows.map Grid.ofRows
private theorem box27686_16_gram715_right_eq : splitChild? row27686Orientation.signs box27686_16_gram714_left 0 0 1 10 (68405297885429) true = box27686_16_gram715_right := by decide +kernel

private theorem box27686_16_gram716_run : box27686_16_gram715_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram715_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram715_left

private def box27686_16_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram715_left 0 0 3 7 (87553456830974) false).map Grid.toRows)
private def box27686_16_gram716_left : Option (Grid 12) := box27686_16_gram716_leftRows.map Grid.ofRows
private theorem box27686_16_gram716_left_eq : splitChild? row27686Orientation.signs box27686_16_gram715_left 0 0 3 7 (87553456830974) false = box27686_16_gram716_left := by decide +kernel

private def box27686_16_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram715_left 0 0 3 7 (87553456830974) true).map Grid.toRows)
private def box27686_16_gram716_right : Option (Grid 12) := box27686_16_gram716_rightRows.map Grid.ofRows
private theorem box27686_16_gram716_right_eq : splitChild? row27686Orientation.signs box27686_16_gram715_left 0 0 3 7 (87553456830974) true = box27686_16_gram716_right := by decide +kernel

private theorem box27686_16_gram717_run : box27686_16_gram716_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram716_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram716_left

private def box27686_16_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram716_left 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram717_left : Option (Grid 12) := box27686_16_gram717_leftRows.map Grid.ofRows
private theorem box27686_16_gram717_left_eq : splitChild? row27686Orientation.signs box27686_16_gram716_left 0 0 1 7 (-91492429629099) false = box27686_16_gram717_left := by decide +kernel

private def box27686_16_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram716_left 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram717_right : Option (Grid 12) := box27686_16_gram717_rightRows.map Grid.ofRows
private theorem box27686_16_gram717_right_eq : splitChild? row27686Orientation.signs box27686_16_gram716_left 0 0 1 7 (-91492429629099) true = box27686_16_gram717_right := by decide +kernel

private def box27686_16_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram717_left.bind (run row27686Orientation.signs 10 0x827321303210a251213032102173327187319230))).map Grid.toRows)
private def box27686_16_gram718_run0 : Option (Grid 12) := box27686_16_gram718_run0Rows.map Grid.ofRows
private theorem box27686_16_gram718_run0_eq : (box27686_16_gram717_left.bind (run row27686Orientation.signs 10 0x827321303210a251213032102173327187319230)) = box27686_16_gram718_run0 := by decide +kernel

private theorem box27686_16_gram718_run : box27686_16_gram717_left.bind (run row27686Orientation.signs 10 0x827321303210a251213032102173327187319230) = box27686_16_gram718_run0 :=
  box27686_16_gram718_run0_eq

private def box27686_16_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram718_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram718_left : Option (Grid 12) := box27686_16_gram718_leftRows.map Grid.ofRows
private theorem box27686_16_gram718_left_eq : splitChild? row27686Orientation.signs box27686_16_gram718_run0 0 0 1 10 (45318166141760) false = box27686_16_gram718_left := by decide +kernel

private def box27686_16_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram718_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram718_right : Option (Grid 12) := box27686_16_gram718_rightRows.map Grid.ofRows
private theorem box27686_16_gram718_right_eq : splitChild? row27686Orientation.signs box27686_16_gram718_run0 0 0 1 10 (45318166141760) true = box27686_16_gram718_right := by decide +kernel

private def box27686_16_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram718_left.bind (run row27686Orientation.signs 6 0x81a7718387a1872182a1a271))).map Grid.toRows)
private def box27686_16_gram719_run0 : Option (Grid 12) := box27686_16_gram719_run0Rows.map Grid.ofRows
private theorem box27686_16_gram719_run0_eq : (box27686_16_gram718_left.bind (run row27686Orientation.signs 6 0x81a7718387a1872182a1a271)) = box27686_16_gram719_run0 := by decide +kernel

private theorem box27686_16_gram719_run : box27686_16_gram718_left.bind (run row27686Orientation.signs 6 0x81a7718387a1872182a1a271) = box27686_16_gram719_run0 :=
  box27686_16_gram719_run0_eq

def box27686_16_gram719 : Tree 12 := .close 6 0x81a7718387a1872182a1a271
private theorem box27686_16_gram719_checked : box27686_16_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram718_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram719_run (by decide +kernel)

private def box27686_16_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram718_right.bind (run row27686Orientation.signs 4 0x75a1a471a271a321))).map Grid.toRows)
private def box27686_16_gram720_run0 : Option (Grid 12) := box27686_16_gram720_run0Rows.map Grid.ofRows
private theorem box27686_16_gram720_run0_eq : (box27686_16_gram718_right.bind (run row27686Orientation.signs 4 0x75a1a471a271a321)) = box27686_16_gram720_run0 := by decide +kernel

private theorem box27686_16_gram720_run : box27686_16_gram718_right.bind (run row27686Orientation.signs 4 0x75a1a471a271a321) = box27686_16_gram720_run0 :=
  box27686_16_gram720_run0_eq

private def box27686_16_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram720_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram720_left : Option (Grid 12) := box27686_16_gram720_leftRows.map Grid.ofRows
private theorem box27686_16_gram720_left_eq : splitChild? row27686Orientation.signs box27686_16_gram720_run0 0 0 3 7 (75615993679327) false = box27686_16_gram720_left := by decide +kernel

private def box27686_16_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram720_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram720_right : Option (Grid 12) := box27686_16_gram720_rightRows.map Grid.ofRows
private theorem box27686_16_gram720_right_eq : splitChild? row27686Orientation.signs box27686_16_gram720_run0 0 0 3 7 (75615993679327) true = box27686_16_gram720_right := by decide +kernel

private def box27686_16_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram720_left.bind (run row27686Orientation.signs 4 0x9830827380737031))).map Grid.toRows)
private def box27686_16_gram721_run0 : Option (Grid 12) := box27686_16_gram721_run0Rows.map Grid.ofRows
private theorem box27686_16_gram721_run0_eq : (box27686_16_gram720_left.bind (run row27686Orientation.signs 4 0x9830827380737031)) = box27686_16_gram721_run0 := by decide +kernel

private theorem box27686_16_gram721_run : box27686_16_gram720_left.bind (run row27686Orientation.signs 4 0x9830827380737031) = box27686_16_gram721_run0 :=
  box27686_16_gram721_run0_eq

private def box27686_16_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram721_run0 0 0 1 10 (56861732013594) false).map Grid.toRows)
private def box27686_16_gram721_left : Option (Grid 12) := box27686_16_gram721_leftRows.map Grid.ofRows
private theorem box27686_16_gram721_left_eq : splitChild? row27686Orientation.signs box27686_16_gram721_run0 0 0 1 10 (56861732013594) false = box27686_16_gram721_left := by decide +kernel

private def box27686_16_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram721_run0 0 0 1 10 (56861732013594) true).map Grid.toRows)
private def box27686_16_gram721_right : Option (Grid 12) := box27686_16_gram721_rightRows.map Grid.ofRows
private theorem box27686_16_gram721_right_eq : splitChild? row27686Orientation.signs box27686_16_gram721_run0 0 0 1 10 (56861732013594) true = box27686_16_gram721_right := by decide +kernel

private def box27686_16_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram721_left.bind (run row27686Orientation.signs 14 0x817484938473817387a14371435198308073873254a182a1a471a271))).map Grid.toRows)
private def box27686_16_gram722_run0 : Option (Grid 12) := box27686_16_gram722_run0Rows.map Grid.ofRows
private theorem box27686_16_gram722_run0_eq : (box27686_16_gram721_left.bind (run row27686Orientation.signs 14 0x817484938473817387a14371435198308073873254a182a1a471a271)) = box27686_16_gram722_run0 := by decide +kernel

private theorem box27686_16_gram722_run : box27686_16_gram721_left.bind (run row27686Orientation.signs 14 0x817484938473817387a14371435198308073873254a182a1a471a271) = box27686_16_gram722_run0 :=
  box27686_16_gram722_run0_eq

def box27686_16_gram722 : Tree 12 := .close 14 0x817484938473817387a14371435198308073873254a182a1a471a271
private theorem box27686_16_gram722_checked : box27686_16_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram721_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram722_run (by decide +kernel)

private def box27686_16_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram721_right.bind (run row27686Orientation.signs 12 0x4310409884a78493807387a14371435187a354a1a471a371))).map Grid.toRows)
private def box27686_16_gram723_run0 : Option (Grid 12) := box27686_16_gram723_run0Rows.map Grid.ofRows
private theorem box27686_16_gram723_run0_eq : (box27686_16_gram721_right.bind (run row27686Orientation.signs 12 0x4310409884a78493807387a14371435187a354a1a471a371)) = box27686_16_gram723_run0 := by decide +kernel

private theorem box27686_16_gram723_run : box27686_16_gram721_right.bind (run row27686Orientation.signs 12 0x4310409884a78493807387a14371435187a354a1a471a371) = box27686_16_gram723_run0 :=
  box27686_16_gram723_run0_eq

def box27686_16_gram723 : Tree 12 := .close 12 0x4310409884a78493807387a14371435187a354a1a471a371
private theorem box27686_16_gram723_checked : box27686_16_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram721_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram723_run (by decide +kernel)

def box27686_16_gram721 : Tree 12 := .split 4 0x9830827380737031 1 10 (56861732013594) box27686_16_gram722 box27686_16_gram723
private theorem box27686_16_gram721_checked : box27686_16_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram720_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram721_run box27686_16_gram721_left_eq box27686_16_gram721_right_eq box27686_16_gram722_checked box27686_16_gram723_checked

private def box27686_16_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram720_right.bind (run row27686Orientation.signs 25 0x70a8a098a983a07380739832873282a1a081a271a051a94192318031a321213081a78273917380735073a371327187317031))).map Grid.toRows)
private def box27686_16_gram724_run0 : Option (Grid 12) := box27686_16_gram724_run0Rows.map Grid.ofRows
private theorem box27686_16_gram724_run0_eq : (box27686_16_gram720_right.bind (run row27686Orientation.signs 25 0x70a8a098a983a07380739832873282a1a081a271a051a94192318031a321213081a78273917380735073a371327187317031)) = box27686_16_gram724_run0 := by decide +kernel

private theorem box27686_16_gram724_run : box27686_16_gram720_right.bind (run row27686Orientation.signs 25 0x70a8a098a983a07380739832873282a1a081a271a051a94192318031a321213081a78273917380735073a371327187317031) = box27686_16_gram724_run0 :=
  box27686_16_gram724_run0_eq

def box27686_16_gram724 : Tree 12 := .close 25 0x70a8a098a983a07380739832873282a1a081a271a051a94192318031a321213081a78273917380735073a371327187317031
private theorem box27686_16_gram724_checked : box27686_16_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram720_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram724_run (by decide +kernel)

def box27686_16_gram720 : Tree 12 := .split 4 0x75a1a471a271a321 3 7 (75615993679327) box27686_16_gram721 box27686_16_gram724
private theorem box27686_16_gram720_checked : box27686_16_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram718_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram720_run box27686_16_gram720_left_eq box27686_16_gram720_right_eq box27686_16_gram721_checked box27686_16_gram724_checked

def box27686_16_gram718 : Tree 12 := .split 10 0x827321303210a251213032102173327187319230 1 10 (45318166141760) box27686_16_gram719 box27686_16_gram720
private theorem box27686_16_gram718_checked : box27686_16_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram717_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram718_run box27686_16_gram718_left_eq box27686_16_gram718_right_eq box27686_16_gram719_checked box27686_16_gram720_checked

private def box27686_16_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram717_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_16_gram725_run0 : Option (Grid 12) := box27686_16_gram725_run0Rows.map Grid.ofRows
private theorem box27686_16_gram725_run0_eq : (box27686_16_gram717_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_16_gram725_run0 := by decide +kernel

private theorem box27686_16_gram725_run : box27686_16_gram717_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_16_gram725_run0 :=
  box27686_16_gram725_run0_eq

private def box27686_16_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram725_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram725_left : Option (Grid 12) := box27686_16_gram725_leftRows.map Grid.ofRows
private theorem box27686_16_gram725_left_eq : splitChild? row27686Orientation.signs box27686_16_gram725_run0 0 0 1 10 (45318166141760) false = box27686_16_gram725_left := by decide +kernel

private def box27686_16_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram725_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram725_right : Option (Grid 12) := box27686_16_gram725_rightRows.map Grid.ofRows
private theorem box27686_16_gram725_right_eq : splitChild? row27686Orientation.signs box27686_16_gram725_run0 0 0 1 10 (45318166141760) true = box27686_16_gram725_right := by decide +kernel

private def box27686_16_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram725_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_16_gram726_run0 : Option (Grid 12) := box27686_16_gram726_run0Rows.map Grid.ofRows
private theorem box27686_16_gram726_run0_eq : (box27686_16_gram725_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_16_gram726_run0 := by decide +kernel

private theorem box27686_16_gram726_run : box27686_16_gram725_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_16_gram726_run0 :=
  box27686_16_gram726_run0_eq

def box27686_16_gram726 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_16_gram726_checked : box27686_16_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram725_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram726_run (by decide +kernel)

private def box27686_16_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram725_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_16_gram727_run0 : Option (Grid 12) := box27686_16_gram727_run0Rows.map Grid.ofRows
private theorem box27686_16_gram727_run0_eq : (box27686_16_gram725_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_16_gram727_run0 := by decide +kernel

private theorem box27686_16_gram727_run : box27686_16_gram725_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_16_gram727_run0 :=
  box27686_16_gram727_run0_eq

def box27686_16_gram727 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_16_gram727_checked : box27686_16_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram725_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram727_run (by decide +kernel)

def box27686_16_gram725 : Tree 12 := .split 2 0x84717031 1 10 (45318166141760) box27686_16_gram726 box27686_16_gram727
private theorem box27686_16_gram725_checked : box27686_16_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram717_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram725_run box27686_16_gram725_left_eq box27686_16_gram725_right_eq box27686_16_gram726_checked box27686_16_gram727_checked

def box27686_16_gram717 : Tree 12 := .split 0 0x0 1 7 (-91492429629099) box27686_16_gram718 box27686_16_gram725
private theorem box27686_16_gram717_checked : box27686_16_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram716_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram717_run box27686_16_gram717_left_eq box27686_16_gram717_right_eq box27686_16_gram718_checked box27686_16_gram725_checked

private def box27686_16_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram716_right.bind (run row27686Orientation.signs 8 0x827321303210a2732130321021733271))).map Grid.toRows)
private def box27686_16_gram728_run0 : Option (Grid 12) := box27686_16_gram728_run0Rows.map Grid.ofRows
private theorem box27686_16_gram728_run0_eq : (box27686_16_gram716_right.bind (run row27686Orientation.signs 8 0x827321303210a2732130321021733271)) = box27686_16_gram728_run0 := by decide +kernel

private theorem box27686_16_gram728_run : box27686_16_gram716_right.bind (run row27686Orientation.signs 8 0x827321303210a2732130321021733271) = box27686_16_gram728_run0 :=
  box27686_16_gram728_run0_eq

private def box27686_16_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram728_run0 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram728_left : Option (Grid 12) := box27686_16_gram728_leftRows.map Grid.ofRows
private theorem box27686_16_gram728_left_eq : splitChild? row27686Orientation.signs box27686_16_gram728_run0 0 0 1 7 (-91492429629099) false = box27686_16_gram728_left := by decide +kernel

private def box27686_16_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram728_run0 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram728_right : Option (Grid 12) := box27686_16_gram728_rightRows.map Grid.ofRows
private theorem box27686_16_gram728_right_eq : splitChild? row27686Orientation.signs box27686_16_gram728_run0 0 0 1 7 (-91492429629099) true = box27686_16_gram728_right := by decide +kernel

private def box27686_16_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram728_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731))).map Grid.toRows)
private def box27686_16_gram729_run0 : Option (Grid 12) := box27686_16_gram729_run0Rows.map Grid.ofRows
private theorem box27686_16_gram729_run0_eq : (box27686_16_gram728_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731)) = box27686_16_gram729_run0 := by decide +kernel

private theorem box27686_16_gram729_run : box27686_16_gram728_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731) = box27686_16_gram729_run0 :=
  box27686_16_gram729_run0_eq

def box27686_16_gram729 : Tree 12 := .close 4 0x81a7a18787a18731
private theorem box27686_16_gram729_checked : box27686_16_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram728_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram729_run (by decide +kernel)

private def box27686_16_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram728_right.bind (run row27686Orientation.signs 7 0x71a881a787a1872182a1a2718731))).map Grid.toRows)
private def box27686_16_gram730_run0 : Option (Grid 12) := box27686_16_gram730_run0Rows.map Grid.ofRows
private theorem box27686_16_gram730_run0_eq : (box27686_16_gram728_right.bind (run row27686Orientation.signs 7 0x71a881a787a1872182a1a2718731)) = box27686_16_gram730_run0 := by decide +kernel

private theorem box27686_16_gram730_run : box27686_16_gram728_right.bind (run row27686Orientation.signs 7 0x71a881a787a1872182a1a2718731) = box27686_16_gram730_run0 :=
  box27686_16_gram730_run0_eq

def box27686_16_gram730 : Tree 12 := .close 7 0x71a881a787a1872182a1a2718731
private theorem box27686_16_gram730_checked : box27686_16_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram728_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram730_run (by decide +kernel)

def box27686_16_gram728 : Tree 12 := .split 8 0x827321303210a2732130321021733271 1 7 (-91492429629099) box27686_16_gram729 box27686_16_gram730
private theorem box27686_16_gram728_checked : box27686_16_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram716_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram728_run box27686_16_gram728_left_eq box27686_16_gram728_right_eq box27686_16_gram729_checked box27686_16_gram730_checked

def box27686_16_gram716 : Tree 12 := .split 0 0x0 3 7 (87553456830974) box27686_16_gram717 box27686_16_gram728
private theorem box27686_16_gram716_checked : box27686_16_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram715_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram716_run box27686_16_gram716_left_eq box27686_16_gram716_right_eq box27686_16_gram717_checked box27686_16_gram728_checked

private theorem box27686_16_gram731_run : box27686_16_gram715_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram715_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram715_right

private def box27686_16_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram715_right 0 0 3 7 (87553456830974) false).map Grid.toRows)
private def box27686_16_gram731_left : Option (Grid 12) := box27686_16_gram731_leftRows.map Grid.ofRows
private theorem box27686_16_gram731_left_eq : splitChild? row27686Orientation.signs box27686_16_gram715_right 0 0 3 7 (87553456830974) false = box27686_16_gram731_left := by decide +kernel

private def box27686_16_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram715_right 0 0 3 7 (87553456830974) true).map Grid.toRows)
private def box27686_16_gram731_right : Option (Grid 12) := box27686_16_gram731_rightRows.map Grid.ofRows
private theorem box27686_16_gram731_right_eq : splitChild? row27686Orientation.signs box27686_16_gram715_right 0 0 3 7 (87553456830974) true = box27686_16_gram731_right := by decide +kernel

private theorem box27686_16_gram732_run : box27686_16_gram731_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram731_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram731_left

private def box27686_16_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram731_left 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram732_left : Option (Grid 12) := box27686_16_gram732_leftRows.map Grid.ofRows
private theorem box27686_16_gram732_left_eq : splitChild? row27686Orientation.signs box27686_16_gram731_left 0 0 1 10 (91492429629098) false = box27686_16_gram732_left := by decide +kernel

private def box27686_16_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram731_left 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram732_right : Option (Grid 12) := box27686_16_gram732_rightRows.map Grid.ofRows
private theorem box27686_16_gram732_right_eq : splitChild? row27686Orientation.signs box27686_16_gram731_left 0 0 1 10 (91492429629098) true = box27686_16_gram732_right := by decide +kernel

private theorem box27686_16_gram733_run : box27686_16_gram732_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram732_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram732_left

private def box27686_16_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram732_left 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram733_left : Option (Grid 12) := box27686_16_gram733_leftRows.map Grid.ofRows
private theorem box27686_16_gram733_left_eq : splitChild? row27686Orientation.signs box27686_16_gram732_left 0 0 1 7 (-91492429629099) false = box27686_16_gram733_left := by decide +kernel

private def box27686_16_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram732_left 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram733_right : Option (Grid 12) := box27686_16_gram733_rightRows.map Grid.ofRows
private theorem box27686_16_gram733_right_eq : splitChild? row27686Orientation.signs box27686_16_gram732_left 0 0 1 7 (-91492429629099) true = box27686_16_gram733_right := by decide +kernel

private def box27686_16_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram733_left.bind (run row27686Orientation.signs 24 0xa271a341403121303210a2734351a051a94197412130321084a791732173507375a154a1a471a3714371327187317031))).map Grid.toRows)
private def box27686_16_gram734_run0 : Option (Grid 12) := box27686_16_gram734_run0Rows.map Grid.ofRows
private theorem box27686_16_gram734_run0_eq : (box27686_16_gram733_left.bind (run row27686Orientation.signs 24 0xa271a341403121303210a2734351a051a94197412130321084a791732173507375a154a1a471a3714371327187317031)) = box27686_16_gram734_run0 := by decide +kernel

private theorem box27686_16_gram734_run : box27686_16_gram733_left.bind (run row27686Orientation.signs 24 0xa271a341403121303210a2734351a051a94197412130321084a791732173507375a154a1a471a3714371327187317031) = box27686_16_gram734_run0 :=
  box27686_16_gram734_run0_eq

private def box27686_16_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram734_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram734_left : Option (Grid 12) := box27686_16_gram734_leftRows.map Grid.ofRows
private theorem box27686_16_gram734_left_eq : splitChild? row27686Orientation.signs box27686_16_gram734_run0 0 0 3 7 (75615993679327) false = box27686_16_gram734_left := by decide +kernel

private def box27686_16_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram734_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram734_right : Option (Grid 12) := box27686_16_gram734_rightRows.map Grid.ofRows
private theorem box27686_16_gram734_right_eq : splitChild? row27686Orientation.signs box27686_16_gram734_run0 0 0 3 7 (75615993679327) true = box27686_16_gram734_right := by decide +kernel

private def box27686_16_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram734_left.bind (run row27686Orientation.signs 8 0x98409740849340319830807343717031))).map Grid.toRows)
private def box27686_16_gram735_run0 : Option (Grid 12) := box27686_16_gram735_run0Rows.map Grid.ofRows
private theorem box27686_16_gram735_run0_eq : (box27686_16_gram734_left.bind (run row27686Orientation.signs 8 0x98409740849340319830807343717031)) = box27686_16_gram735_run0 := by decide +kernel

private theorem box27686_16_gram735_run : box27686_16_gram734_left.bind (run row27686Orientation.signs 8 0x98409740849340319830807343717031) = box27686_16_gram735_run0 :=
  box27686_16_gram735_run0_eq

private def box27686_16_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram735_run0 0 0 1 10 (79948863757263) false).map Grid.toRows)
private def box27686_16_gram735_left : Option (Grid 12) := box27686_16_gram735_leftRows.map Grid.ofRows
private theorem box27686_16_gram735_left_eq : splitChild? row27686Orientation.signs box27686_16_gram735_run0 0 0 1 10 (79948863757263) false = box27686_16_gram735_left := by decide +kernel

private def box27686_16_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram735_run0 0 0 1 10 (79948863757263) true).map Grid.toRows)
private def box27686_16_gram735_right : Option (Grid 12) := box27686_16_gram735_rightRows.map Grid.ofRows
private theorem box27686_16_gram735_right_eq : splitChild? row27686Orientation.signs box27686_16_gram735_run0 0 0 1 10 (79948863757263) true = box27686_16_gram735_right := by decide +kernel

private def box27686_16_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram735_left.bind (run row27686Orientation.signs 12 0x987387a198a0a940984084a787a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_16_gram736_run0 : Option (Grid 12) := box27686_16_gram736_run0Rows.map Grid.ofRows
private theorem box27686_16_gram736_run0_eq : (box27686_16_gram735_left.bind (run row27686Orientation.signs 12 0x987387a198a0a940984084a787a3a983a073a471a051a341)) = box27686_16_gram736_run0 := by decide +kernel

private theorem box27686_16_gram736_run : box27686_16_gram735_left.bind (run row27686Orientation.signs 12 0x987387a198a0a940984084a787a3a983a073a471a051a341) = box27686_16_gram736_run0 :=
  box27686_16_gram736_run0_eq

def box27686_16_gram736 : Tree 12 := .close 12 0x987387a198a0a940984084a787a3a983a073a471a051a341
private theorem box27686_16_gram736_checked : box27686_16_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram735_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram736_run (by decide +kernel)

private def box27686_16_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram735_right.bind (run row27686Orientation.signs 11 0x9074978387a198a0984084a787a3a983a073a051a341))).map Grid.toRows)
private def box27686_16_gram737_run0 : Option (Grid 12) := box27686_16_gram737_run0Rows.map Grid.ofRows
private theorem box27686_16_gram737_run0_eq : (box27686_16_gram735_right.bind (run row27686Orientation.signs 11 0x9074978387a198a0984084a787a3a983a073a051a341)) = box27686_16_gram737_run0 := by decide +kernel

private theorem box27686_16_gram737_run : box27686_16_gram735_right.bind (run row27686Orientation.signs 11 0x9074978387a198a0984084a787a3a983a073a051a341) = box27686_16_gram737_run0 :=
  box27686_16_gram737_run0_eq

def box27686_16_gram737 : Tree 12 := .close 11 0x9074978387a198a0984084a787a3a983a073a051a341
private theorem box27686_16_gram737_checked : box27686_16_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram735_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram737_run (by decide +kernel)

def box27686_16_gram735 : Tree 12 := .split 8 0x98409740849340319830807343717031 1 10 (79948863757263) box27686_16_gram736 box27686_16_gram737
private theorem box27686_16_gram735_checked : box27686_16_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram734_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram735_run box27686_16_gram735_left_eq box27686_16_gram735_right_eq box27686_16_gram736_checked box27686_16_gram737_checked

private def box27686_16_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram734_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a32187a0a94098302130a073807332717031))).map Grid.toRows)
private def box27686_16_gram738_run0 : Option (Grid 12) := box27686_16_gram738_run0Rows.map Grid.ofRows
private theorem box27686_16_gram738_run0_eq : (box27686_16_gram734_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a32187a0a94098302130a073807332717031)) = box27686_16_gram738_run0 := by decide +kernel

private theorem box27686_16_gram738_run : box27686_16_gram734_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a32187a0a94098302130a073807332717031) = box27686_16_gram738_run0 :=
  box27686_16_gram738_run0_eq

def box27686_16_gram738 : Tree 12 := .close 13 0x90a8a983807387a1a32187a0a94098302130a073807332717031
private theorem box27686_16_gram738_checked : box27686_16_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram734_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram738_run (by decide +kernel)

def box27686_16_gram734 : Tree 12 := .split 24 0xa271a341403121303210a2734351a051a94197412130321084a791732173507375a154a1a471a3714371327187317031 3 7 (75615993679327) box27686_16_gram735 box27686_16_gram738
private theorem box27686_16_gram734_checked : box27686_16_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram733_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram734_run box27686_16_gram734_left_eq box27686_16_gram734_right_eq box27686_16_gram735_checked box27686_16_gram738_checked

private def box27686_16_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram733_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_16_gram739_run0 : Option (Grid 12) := box27686_16_gram739_run0Rows.map Grid.ofRows
private theorem box27686_16_gram739_run0_eq : (box27686_16_gram733_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_16_gram739_run0 := by decide +kernel

private theorem box27686_16_gram739_run : box27686_16_gram733_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_16_gram739_run0 :=
  box27686_16_gram739_run0_eq

private def box27686_16_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram739_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram739_left : Option (Grid 12) := box27686_16_gram739_leftRows.map Grid.ofRows
private theorem box27686_16_gram739_left_eq : splitChild? row27686Orientation.signs box27686_16_gram739_run0 0 0 3 7 (75615993679327) false = box27686_16_gram739_left := by decide +kernel

private def box27686_16_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram739_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram739_right : Option (Grid 12) := box27686_16_gram739_rightRows.map Grid.ofRows
private theorem box27686_16_gram739_right_eq : splitChild? row27686Orientation.signs box27686_16_gram739_run0 0 0 3 7 (75615993679327) true = box27686_16_gram739_right := by decide +kernel

private def box27686_16_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram739_left.bind (run row27686Orientation.signs 11 0x81748490983084a7807387a187a38493a37143717031))).map Grid.toRows)
private def box27686_16_gram740_run0 : Option (Grid 12) := box27686_16_gram740_run0Rows.map Grid.ofRows
private theorem box27686_16_gram740_run0_eq : (box27686_16_gram739_left.bind (run row27686Orientation.signs 11 0x81748490983084a7807387a187a38493a37143717031)) = box27686_16_gram740_run0 := by decide +kernel

private theorem box27686_16_gram740_run : box27686_16_gram739_left.bind (run row27686Orientation.signs 11 0x81748490983084a7807387a187a38493a37143717031) = box27686_16_gram740_run0 :=
  box27686_16_gram740_run0_eq

def box27686_16_gram740 : Tree 12 := .close 11 0x81748490983084a7807387a187a38493a37143717031
private theorem box27686_16_gram740_checked : box27686_16_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram739_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram740_run (by decide +kernel)

private def box27686_16_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram739_right.bind (run row27686Orientation.signs 13 0x874184908470983084a78173807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_16_gram741_run0 : Option (Grid 12) := box27686_16_gram741_run0Rows.map Grid.ofRows
private theorem box27686_16_gram741_run0_eq : (box27686_16_gram739_right.bind (run row27686Orientation.signs 13 0x874184908470983084a78173807387a1403187a3a37143717031)) = box27686_16_gram741_run0 := by decide +kernel

private theorem box27686_16_gram741_run : box27686_16_gram739_right.bind (run row27686Orientation.signs 13 0x874184908470983084a78173807387a1403187a3a37143717031) = box27686_16_gram741_run0 :=
  box27686_16_gram741_run0_eq

def box27686_16_gram741 : Tree 12 := .close 13 0x874184908470983084a78173807387a1403187a3a37143717031
private theorem box27686_16_gram741_checked : box27686_16_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram739_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram741_run (by decide +kernel)

def box27686_16_gram739 : Tree 12 := .split 3 0x435154a1a471 3 7 (75615993679327) box27686_16_gram740 box27686_16_gram741
private theorem box27686_16_gram739_checked : box27686_16_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram733_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram739_run box27686_16_gram739_left_eq box27686_16_gram739_right_eq box27686_16_gram740_checked box27686_16_gram741_checked

def box27686_16_gram733 : Tree 12 := .split 0 0x0 1 7 (-91492429629099) box27686_16_gram734 box27686_16_gram739
private theorem box27686_16_gram733_checked : box27686_16_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram732_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram733_run box27686_16_gram733_left_eq box27686_16_gram733_right_eq box27686_16_gram734_checked box27686_16_gram739_checked

private def box27686_16_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram732_right.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
private def box27686_16_gram742_run0 : Option (Grid 12) := box27686_16_gram742_run0Rows.map Grid.ofRows
private theorem box27686_16_gram742_run0_eq : (box27686_16_gram732_right.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_16_gram742_run0 := by decide +kernel

private theorem box27686_16_gram742_run : box27686_16_gram732_right.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_16_gram742_run0 :=
  box27686_16_gram742_run0_eq

private def box27686_16_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram742_run0 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram742_left : Option (Grid 12) := box27686_16_gram742_leftRows.map Grid.ofRows
private theorem box27686_16_gram742_left_eq : splitChild? row27686Orientation.signs box27686_16_gram742_run0 0 0 1 7 (-91492429629099) false = box27686_16_gram742_left := by decide +kernel

private def box27686_16_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram742_run0 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram742_right : Option (Grid 12) := box27686_16_gram742_rightRows.map Grid.ofRows
private theorem box27686_16_gram742_right_eq : splitChild? row27686Orientation.signs box27686_16_gram742_run0 0 0 1 7 (-91492429629099) true = box27686_16_gram742_right := by decide +kernel

private def box27686_16_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram742_left.bind (run row27686Orientation.signs 10 0xa34140314351a051507375a154a1a47143717031))).map Grid.toRows)
private def box27686_16_gram743_run0 : Option (Grid 12) := box27686_16_gram743_run0Rows.map Grid.ofRows
private theorem box27686_16_gram743_run0_eq : (box27686_16_gram742_left.bind (run row27686Orientation.signs 10 0xa34140314351a051507375a154a1a47143717031)) = box27686_16_gram743_run0 := by decide +kernel

private theorem box27686_16_gram743_run : box27686_16_gram742_left.bind (run row27686Orientation.signs 10 0xa34140314351a051507375a154a1a47143717031) = box27686_16_gram743_run0 :=
  box27686_16_gram743_run0_eq

private def box27686_16_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram743_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram743_left : Option (Grid 12) := box27686_16_gram743_leftRows.map Grid.ofRows
private theorem box27686_16_gram743_left_eq : splitChild? row27686Orientation.signs box27686_16_gram743_run0 0 0 3 7 (75615993679327) false = box27686_16_gram743_left := by decide +kernel

private def box27686_16_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram743_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram743_right : Option (Grid 12) := box27686_16_gram743_rightRows.map Grid.ofRows
private theorem box27686_16_gram743_right_eq : splitChild? row27686Orientation.signs box27686_16_gram743_run0 0 0 3 7 (75615993679327) true = box27686_16_gram743_right := by decide +kernel

private def box27686_16_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram743_left.bind (run row27686Orientation.signs 19 0x9174978387a198a087a0807387a09830a983807387a0a940807387a09173a0738073a3717031))).map Grid.toRows)
private def box27686_16_gram744_run0 : Option (Grid 12) := box27686_16_gram744_run0Rows.map Grid.ofRows
private theorem box27686_16_gram744_run0_eq : (box27686_16_gram743_left.bind (run row27686Orientation.signs 19 0x9174978387a198a087a0807387a09830a983807387a0a940807387a09173a0738073a3717031)) = box27686_16_gram744_run0 := by decide +kernel

private theorem box27686_16_gram744_run : box27686_16_gram743_left.bind (run row27686Orientation.signs 19 0x9174978387a198a087a0807387a09830a983807387a0a940807387a09173a0738073a3717031) = box27686_16_gram744_run0 :=
  box27686_16_gram744_run0_eq

def box27686_16_gram744 : Tree 12 := .close 19 0x9174978387a198a087a0807387a09830a983807387a0a940807387a09173a0738073a3717031
private theorem box27686_16_gram744_checked : box27686_16_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram743_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram744_run (by decide +kernel)

private def box27686_16_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram743_right.bind (run row27686Orientation.signs 15 0x90a8a9838073984187a084a0a940984084a784939173a073807387317031))).map Grid.toRows)
private def box27686_16_gram745_run0 : Option (Grid 12) := box27686_16_gram745_run0Rows.map Grid.ofRows
private theorem box27686_16_gram745_run0_eq : (box27686_16_gram743_right.bind (run row27686Orientation.signs 15 0x90a8a9838073984187a084a0a940984084a784939173a073807387317031)) = box27686_16_gram745_run0 := by decide +kernel

private theorem box27686_16_gram745_run : box27686_16_gram743_right.bind (run row27686Orientation.signs 15 0x90a8a9838073984187a084a0a940984084a784939173a073807387317031) = box27686_16_gram745_run0 :=
  box27686_16_gram745_run0_eq

def box27686_16_gram745 : Tree 12 := .close 15 0x90a8a9838073984187a084a0a940984084a784939173a073807387317031
private theorem box27686_16_gram745_checked : box27686_16_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram743_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram745_run (by decide +kernel)

def box27686_16_gram743 : Tree 12 := .split 10 0xa34140314351a051507375a154a1a47143717031 3 7 (75615993679327) box27686_16_gram744 box27686_16_gram745
private theorem box27686_16_gram743_checked : box27686_16_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram742_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram743_run box27686_16_gram743_left_eq box27686_16_gram743_right_eq box27686_16_gram744_checked box27686_16_gram745_checked

private def box27686_16_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram742_right.bind (run row27686Orientation.signs 5 0xa051507375a1a4717031))).map Grid.toRows)
private def box27686_16_gram746_run0 : Option (Grid 12) := box27686_16_gram746_run0Rows.map Grid.ofRows
private theorem box27686_16_gram746_run0_eq : (box27686_16_gram742_right.bind (run row27686Orientation.signs 5 0xa051507375a1a4717031)) = box27686_16_gram746_run0 := by decide +kernel

private theorem box27686_16_gram746_run : box27686_16_gram742_right.bind (run row27686Orientation.signs 5 0xa051507375a1a4717031) = box27686_16_gram746_run0 :=
  box27686_16_gram746_run0_eq

private def box27686_16_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram746_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram746_left : Option (Grid 12) := box27686_16_gram746_leftRows.map Grid.ofRows
private theorem box27686_16_gram746_left_eq : splitChild? row27686Orientation.signs box27686_16_gram746_run0 0 0 3 7 (75615993679327) false = box27686_16_gram746_left := by decide +kernel

private def box27686_16_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram746_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram746_right : Option (Grid 12) := box27686_16_gram746_rightRows.map Grid.ofRows
private theorem box27686_16_gram746_right_eq : splitChild? row27686Orientation.signs box27686_16_gram746_run0 0 0 3 7 (75615993679327) true = box27686_16_gram746_right := by decide +kernel

private def box27686_16_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram746_left.bind (run row27686Orientation.signs 5 0x87a3a3414031a3714371))).map Grid.toRows)
private def box27686_16_gram747_run0 : Option (Grid 12) := box27686_16_gram747_run0Rows.map Grid.ofRows
private theorem box27686_16_gram747_run0_eq : (box27686_16_gram746_left.bind (run row27686Orientation.signs 5 0x87a3a3414031a3714371)) = box27686_16_gram747_run0 := by decide +kernel

private theorem box27686_16_gram747_run : box27686_16_gram746_left.bind (run row27686Orientation.signs 5 0x87a3a3414031a3714371) = box27686_16_gram747_run0 :=
  box27686_16_gram747_run0_eq

private def box27686_16_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram747_run0 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram747_left : Option (Grid 12) := box27686_16_gram747_leftRows.map Grid.ofRows
private theorem box27686_16_gram747_left_eq : splitChild? row27686Orientation.signs box27686_16_gram747_run0 0 0 1 7 (-79948863757265) false = box27686_16_gram747_left := by decide +kernel

private def box27686_16_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram747_run0 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram747_right : Option (Grid 12) := box27686_16_gram747_rightRows.map Grid.ofRows
private theorem box27686_16_gram747_right_eq : splitChild? row27686Orientation.signs box27686_16_gram747_run0 0 0 1 7 (-79948863757265) true = box27686_16_gram747_right := by decide +kernel

private def box27686_16_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram747_left.bind (run row27686Orientation.signs 19 0xa0848493807387a198a084a09870a940974084a787a3a983a0738073a471a371437197317031))).map Grid.toRows)
private def box27686_16_gram748_run0 : Option (Grid 12) := box27686_16_gram748_run0Rows.map Grid.ofRows
private theorem box27686_16_gram748_run0_eq : (box27686_16_gram747_left.bind (run row27686Orientation.signs 19 0xa0848493807387a198a084a09870a940974084a787a3a983a0738073a471a371437197317031)) = box27686_16_gram748_run0 := by decide +kernel

private theorem box27686_16_gram748_run : box27686_16_gram747_left.bind (run row27686Orientation.signs 19 0xa0848493807387a198a084a09870a940974084a787a3a983a0738073a471a371437197317031) = box27686_16_gram748_run0 :=
  box27686_16_gram748_run0_eq

def box27686_16_gram748 : Tree 12 := .close 19 0xa0848493807387a198a084a09870a940974084a787a3a983a0738073a471a371437197317031
private theorem box27686_16_gram748_checked : box27686_16_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram747_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram748_run (by decide +kernel)

private def box27686_16_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram747_right.bind (run row27686Orientation.signs 20 0xa910a08491748493a98397838473807387a198714031974087a3a0739143a471a371437197317031))).map Grid.toRows)
private def box27686_16_gram749_run0 : Option (Grid 12) := box27686_16_gram749_run0Rows.map Grid.ofRows
private theorem box27686_16_gram749_run0_eq : (box27686_16_gram747_right.bind (run row27686Orientation.signs 20 0xa910a08491748493a98397838473807387a198714031974087a3a0739143a471a371437197317031)) = box27686_16_gram749_run0 := by decide +kernel

private theorem box27686_16_gram749_run : box27686_16_gram747_right.bind (run row27686Orientation.signs 20 0xa910a08491748493a98397838473807387a198714031974087a3a0739143a471a371437197317031) = box27686_16_gram749_run0 :=
  box27686_16_gram749_run0_eq

def box27686_16_gram749 : Tree 12 := .close 20 0xa910a08491748493a98397838473807387a198714031974087a3a0739143a471a371437197317031
private theorem box27686_16_gram749_checked : box27686_16_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram747_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram749_run (by decide +kernel)

def box27686_16_gram747 : Tree 12 := .split 5 0x87a3a3414031a3714371 1 7 (-79948863757265) box27686_16_gram748 box27686_16_gram749
private theorem box27686_16_gram747_checked : box27686_16_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram746_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram747_run box27686_16_gram747_left_eq box27686_16_gram747_right_eq box27686_16_gram748_checked box27686_16_gram749_checked

private def box27686_16_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram746_right.bind (run row27686Orientation.signs 3 0x403143719731))).map Grid.toRows)
private def box27686_16_gram750_run0 : Option (Grid 12) := box27686_16_gram750_run0Rows.map Grid.ofRows
private theorem box27686_16_gram750_run0_eq : (box27686_16_gram746_right.bind (run row27686Orientation.signs 3 0x403143719731)) = box27686_16_gram750_run0 := by decide +kernel

private theorem box27686_16_gram750_run : box27686_16_gram746_right.bind (run row27686Orientation.signs 3 0x403143719731) = box27686_16_gram750_run0 :=
  box27686_16_gram750_run0_eq

private def box27686_16_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram750_run0 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram750_left : Option (Grid 12) := box27686_16_gram750_leftRows.map Grid.ofRows
private theorem box27686_16_gram750_left_eq : splitChild? row27686Orientation.signs box27686_16_gram750_run0 0 0 1 7 (-79948863757265) false = box27686_16_gram750_left := by decide +kernel

private def box27686_16_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram750_run0 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram750_right : Option (Grid 12) := box27686_16_gram750_rightRows.map Grid.ofRows
private theorem box27686_16_gram750_right_eq : splitChild? row27686Orientation.signs box27686_16_gram750_run0 0 0 1 7 (-79948863757265) true = box27686_16_gram750_right := by decide +kernel

private def box27686_16_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram750_left.bind (run row27686Orientation.signs 15 0xa0848493807387a1984084a787a38493a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_16_gram751_run0 : Option (Grid 12) := box27686_16_gram751_run0Rows.map Grid.ofRows
private theorem box27686_16_gram751_run0_eq : (box27686_16_gram750_left.bind (run row27686Orientation.signs 15 0xa0848493807387a1984084a787a38493a0738073a471a371437187317031)) = box27686_16_gram751_run0 := by decide +kernel

private theorem box27686_16_gram751_run : box27686_16_gram750_left.bind (run row27686Orientation.signs 15 0xa0848493807387a1984084a787a38493a0738073a471a371437187317031) = box27686_16_gram751_run0 :=
  box27686_16_gram751_run0_eq

def box27686_16_gram751 : Tree 12 := .close 15 0xa0848493807387a1984084a787a38493a0738073a471a371437187317031
private theorem box27686_16_gram751_checked : box27686_16_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram750_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram751_run (by decide +kernel)

private def box27686_16_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram750_right.bind (run row27686Orientation.signs 24 0xa980a9109810a08491748493a9839783807387a198718471403184a0974084a787a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_16_gram752_run0 : Option (Grid 12) := box27686_16_gram752_run0Rows.map Grid.ofRows
private theorem box27686_16_gram752_run0_eq : (box27686_16_gram750_right.bind (run row27686Orientation.signs 24 0xa980a9109810a08491748493a9839783807387a198718471403184a0974084a787a380a3a0739143a471a37143717031)) = box27686_16_gram752_run0 := by decide +kernel

private theorem box27686_16_gram752_run : box27686_16_gram750_right.bind (run row27686Orientation.signs 24 0xa980a9109810a08491748493a9839783807387a198718471403184a0974084a787a380a3a0739143a471a37143717031) = box27686_16_gram752_run0 :=
  box27686_16_gram752_run0_eq

def box27686_16_gram752 : Tree 12 := .close 24 0xa980a9109810a08491748493a9839783807387a198718471403184a0974084a787a380a3a0739143a471a37143717031
private theorem box27686_16_gram752_checked : box27686_16_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram750_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram752_run (by decide +kernel)

def box27686_16_gram750 : Tree 12 := .split 3 0x403143719731 1 7 (-79948863757265) box27686_16_gram751 box27686_16_gram752
private theorem box27686_16_gram750_checked : box27686_16_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram746_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram750_run box27686_16_gram750_left_eq box27686_16_gram750_right_eq box27686_16_gram751_checked box27686_16_gram752_checked

def box27686_16_gram746 : Tree 12 := .split 5 0xa051507375a1a4717031 3 7 (75615993679327) box27686_16_gram747 box27686_16_gram750
private theorem box27686_16_gram746_checked : box27686_16_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram742_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram746_run box27686_16_gram746_left_eq box27686_16_gram746_right_eq box27686_16_gram747_checked box27686_16_gram750_checked

def box27686_16_gram742 : Tree 12 := .split 4 0x4351a94154a1a471 1 7 (-91492429629099) box27686_16_gram743 box27686_16_gram746
private theorem box27686_16_gram742_checked : box27686_16_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram732_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram742_run box27686_16_gram742_left_eq box27686_16_gram742_right_eq box27686_16_gram743_checked box27686_16_gram746_checked

def box27686_16_gram732 : Tree 12 := .split 0 0x0 1 10 (91492429629098) box27686_16_gram733 box27686_16_gram742
private theorem box27686_16_gram732_checked : box27686_16_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram731_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram732_run box27686_16_gram732_left_eq box27686_16_gram732_right_eq box27686_16_gram733_checked box27686_16_gram742_checked

private def box27686_16_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram731_right.bind (run row27686Orientation.signs 7 0x21303210a2732130321021303271))).map Grid.toRows)
private def box27686_16_gram753_run0 : Option (Grid 12) := box27686_16_gram753_run0Rows.map Grid.ofRows
private theorem box27686_16_gram753_run0_eq : (box27686_16_gram731_right.bind (run row27686Orientation.signs 7 0x21303210a2732130321021303271)) = box27686_16_gram753_run0 := by decide +kernel

private theorem box27686_16_gram753_run : box27686_16_gram731_right.bind (run row27686Orientation.signs 7 0x21303210a2732130321021303271) = box27686_16_gram753_run0 :=
  box27686_16_gram753_run0_eq

private def box27686_16_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram753_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram753_left : Option (Grid 12) := box27686_16_gram753_leftRows.map Grid.ofRows
private theorem box27686_16_gram753_left_eq : splitChild? row27686Orientation.signs box27686_16_gram753_run0 0 0 1 10 (91492429629098) false = box27686_16_gram753_left := by decide +kernel

private def box27686_16_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram753_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram753_right : Option (Grid 12) := box27686_16_gram753_rightRows.map Grid.ofRows
private theorem box27686_16_gram753_right_eq : splitChild? row27686Orientation.signs box27686_16_gram753_run0 0 0 1 10 (91492429629098) true = box27686_16_gram753_right := by decide +kernel

private theorem box27686_16_gram754_run : box27686_16_gram753_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram753_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram753_left

private def box27686_16_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram753_left 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram754_left : Option (Grid 12) := box27686_16_gram754_leftRows.map Grid.ofRows
private theorem box27686_16_gram754_left_eq : splitChild? row27686Orientation.signs box27686_16_gram753_left 0 0 1 7 (-91492429629099) false = box27686_16_gram754_left := by decide +kernel

private def box27686_16_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram753_left 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram754_right : Option (Grid 12) := box27686_16_gram754_rightRows.map Grid.ofRows
private theorem box27686_16_gram754_right_eq : splitChild? row27686Orientation.signs box27686_16_gram753_left 0 0 1 7 (-91492429629099) true = box27686_16_gram754_right := by decide +kernel

private def box27686_16_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram754_left.bind (run row27686Orientation.signs 7 0xa18787a5857387a175a187317531))).map Grid.toRows)
private def box27686_16_gram755_run0 : Option (Grid 12) := box27686_16_gram755_run0Rows.map Grid.ofRows
private theorem box27686_16_gram755_run0_eq : (box27686_16_gram754_left.bind (run row27686Orientation.signs 7 0xa18787a5857387a175a187317531)) = box27686_16_gram755_run0 := by decide +kernel

private theorem box27686_16_gram755_run : box27686_16_gram754_left.bind (run row27686Orientation.signs 7 0xa18787a5857387a175a187317531) = box27686_16_gram755_run0 :=
  box27686_16_gram755_run0_eq

def box27686_16_gram755 : Tree 12 := .close 7 0xa18787a5857387a175a187317531
private theorem box27686_16_gram755_checked : box27686_16_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram754_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram755_run (by decide +kernel)

private def box27686_16_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram754_right.bind (run row27686Orientation.signs 14 0x403198404351a05184a78073504354a1a47184714371a27187317031))).map Grid.toRows)
private def box27686_16_gram756_run0 : Option (Grid 12) := box27686_16_gram756_run0Rows.map Grid.ofRows
private theorem box27686_16_gram756_run0_eq : (box27686_16_gram754_right.bind (run row27686Orientation.signs 14 0x403198404351a05184a78073504354a1a47184714371a27187317031)) = box27686_16_gram756_run0 := by decide +kernel

private theorem box27686_16_gram756_run : box27686_16_gram754_right.bind (run row27686Orientation.signs 14 0x403198404351a05184a78073504354a1a47184714371a27187317031) = box27686_16_gram756_run0 :=
  box27686_16_gram756_run0_eq

private def box27686_16_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram756_run0 0 0 3 7 (99490919982621) false).map Grid.toRows)
private def box27686_16_gram756_left : Option (Grid 12) := box27686_16_gram756_leftRows.map Grid.ofRows
private theorem box27686_16_gram756_left_eq : splitChild? row27686Orientation.signs box27686_16_gram756_run0 0 0 3 7 (99490919982621) false = box27686_16_gram756_left := by decide +kernel

private def box27686_16_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram756_run0 0 0 3 7 (99490919982621) true).map Grid.toRows)
private def box27686_16_gram756_right : Option (Grid 12) := box27686_16_gram756_rightRows.map Grid.ofRows
private theorem box27686_16_gram756_right_eq : splitChild? row27686Orientation.signs box27686_16_gram756_run0 0 0 3 7 (99490919982621) true = box27686_16_gram756_right := by decide +kernel

private def box27686_16_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram756_left.bind (run row27686Orientation.signs 17 0x8174817387a184a08490984084a7807387a282a1403184938273a073a37143717031))).map Grid.toRows)
private def box27686_16_gram757_run0 : Option (Grid 12) := box27686_16_gram757_run0Rows.map Grid.ofRows
private theorem box27686_16_gram757_run0_eq : (box27686_16_gram756_left.bind (run row27686Orientation.signs 17 0x8174817387a184a08490984084a7807387a282a1403184938273a073a37143717031)) = box27686_16_gram757_run0 := by decide +kernel

private theorem box27686_16_gram757_run : box27686_16_gram756_left.bind (run row27686Orientation.signs 17 0x8174817387a184a08490984084a7807387a282a1403184938273a073a37143717031) = box27686_16_gram757_run0 :=
  box27686_16_gram757_run0_eq

def box27686_16_gram757 : Tree 12 := .close 17 0x8174817387a184a08490984084a7807387a282a1403184938273a073a37143717031
private theorem box27686_16_gram757_checked : box27686_16_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram756_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram757_run (by decide +kernel)

private def box27686_16_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram756_right.bind (run row27686Orientation.signs 15 0x8174817387a187a084a08490984081a78493a0738073a371437187317031))).map Grid.toRows)
private def box27686_16_gram758_run0 : Option (Grid 12) := box27686_16_gram758_run0Rows.map Grid.ofRows
private theorem box27686_16_gram758_run0_eq : (box27686_16_gram756_right.bind (run row27686Orientation.signs 15 0x8174817387a187a084a08490984081a78493a0738073a371437187317031)) = box27686_16_gram758_run0 := by decide +kernel

private theorem box27686_16_gram758_run : box27686_16_gram756_right.bind (run row27686Orientation.signs 15 0x8174817387a187a084a08490984081a78493a0738073a371437187317031) = box27686_16_gram758_run0 :=
  box27686_16_gram758_run0_eq

def box27686_16_gram758 : Tree 12 := .close 15 0x8174817387a187a084a08490984081a78493a0738073a371437187317031
private theorem box27686_16_gram758_checked : box27686_16_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram756_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram758_run (by decide +kernel)

def box27686_16_gram756 : Tree 12 := .split 14 0x403198404351a05184a78073504354a1a47184714371a27187317031 3 7 (99490919982621) box27686_16_gram757 box27686_16_gram758
private theorem box27686_16_gram756_checked : box27686_16_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram754_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram756_run box27686_16_gram756_left_eq box27686_16_gram756_right_eq box27686_16_gram757_checked box27686_16_gram758_checked

def box27686_16_gram754 : Tree 12 := .split 0 0x0 1 7 (-91492429629099) box27686_16_gram755 box27686_16_gram756
private theorem box27686_16_gram754_checked : box27686_16_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram753_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram754_run box27686_16_gram754_left_eq box27686_16_gram754_right_eq box27686_16_gram755_checked box27686_16_gram756_checked

private theorem box27686_16_gram759_run : box27686_16_gram753_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram753_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram753_right

private def box27686_16_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram753_right 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram759_left : Option (Grid 12) := box27686_16_gram759_leftRows.map Grid.ofRows
private theorem box27686_16_gram759_left_eq : splitChild? row27686Orientation.signs box27686_16_gram753_right 0 0 1 7 (-91492429629099) false = box27686_16_gram759_left := by decide +kernel

private def box27686_16_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram753_right 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram759_right : Option (Grid 12) := box27686_16_gram759_rightRows.map Grid.ofRows
private theorem box27686_16_gram759_right_eq : splitChild? row27686Orientation.signs box27686_16_gram753_right 0 0 1 7 (-91492429629099) true = box27686_16_gram759_right := by decide +kernel

private def box27686_16_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram759_left.bind (run row27686Orientation.signs 8 0x723173212130321071a5217332717531))).map Grid.toRows)
private def box27686_16_gram760_run0 : Option (Grid 12) := box27686_16_gram760_run0Rows.map Grid.ofRows
private theorem box27686_16_gram760_run0_eq : (box27686_16_gram759_left.bind (run row27686Orientation.signs 8 0x723173212130321071a5217332717531)) = box27686_16_gram760_run0 := by decide +kernel

private theorem box27686_16_gram760_run : box27686_16_gram759_left.bind (run row27686Orientation.signs 8 0x723173212130321071a5217332717531) = box27686_16_gram760_run0 :=
  box27686_16_gram760_run0_eq

def box27686_16_gram760 : Tree 12 := .close 8 0x723173212130321071a5217332717531
private theorem box27686_16_gram760_checked : box27686_16_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram759_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram760_run (by decide +kernel)

private def box27686_16_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram759_right.bind (run row27686Orientation.signs 9 0x43515471a05184a7507375a1a47187317031))).map Grid.toRows)
private def box27686_16_gram761_run0 : Option (Grid 12) := box27686_16_gram761_run0Rows.map Grid.ofRows
private theorem box27686_16_gram761_run0_eq : (box27686_16_gram759_right.bind (run row27686Orientation.signs 9 0x43515471a05184a7507375a1a47187317031)) = box27686_16_gram761_run0 := by decide +kernel

private theorem box27686_16_gram761_run : box27686_16_gram759_right.bind (run row27686Orientation.signs 9 0x43515471a05184a7507375a1a47187317031) = box27686_16_gram761_run0 :=
  box27686_16_gram761_run0_eq

private def box27686_16_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram761_run0 0 0 3 7 (99490919982621) false).map Grid.toRows)
private def box27686_16_gram761_left : Option (Grid 12) := box27686_16_gram761_leftRows.map Grid.ofRows
private theorem box27686_16_gram761_left_eq : splitChild? row27686Orientation.signs box27686_16_gram761_run0 0 0 3 7 (99490919982621) false = box27686_16_gram761_left := by decide +kernel

private def box27686_16_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram761_run0 0 0 3 7 (99490919982621) true).map Grid.toRows)
private def box27686_16_gram761_right : Option (Grid 12) := box27686_16_gram761_rightRows.map Grid.ofRows
private theorem box27686_16_gram761_right_eq : splitChild? row27686Orientation.signs box27686_16_gram761_run0 0 0 3 7 (99490919982621) true = box27686_16_gram761_right := by decide +kernel

private def box27686_16_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram761_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031))).map Grid.toRows)
private def box27686_16_gram762_run0 : Option (Grid 12) := box27686_16_gram762_run0Rows.map Grid.ofRows
private theorem box27686_16_gram762_run0_eq : (box27686_16_gram761_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031)) = box27686_16_gram762_run0 := by decide +kernel

private theorem box27686_16_gram762_run : box27686_16_gram761_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031) = box27686_16_gram762_run0 :=
  box27686_16_gram762_run0_eq

private def box27686_16_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram762_run0 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram762_left : Option (Grid 12) := box27686_16_gram762_leftRows.map Grid.ofRows
private theorem box27686_16_gram762_left_eq : splitChild? row27686Orientation.signs box27686_16_gram762_run0 0 0 1 7 (-79948863757265) false = box27686_16_gram762_left := by decide +kernel

private def box27686_16_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram762_run0 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram762_right : Option (Grid 12) := box27686_16_gram762_rightRows.map Grid.ofRows
private theorem box27686_16_gram762_right_eq : splitChild? row27686Orientation.signs box27686_16_gram762_run0 0 0 1 7 (-79948863757265) true = box27686_16_gram762_right := by decide +kernel

private def box27686_16_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram762_left.bind (run row27686Orientation.signs 9 0x87a187a0873080a484938043a47143717031))).map Grid.toRows)
private def box27686_16_gram763_run0 : Option (Grid 12) := box27686_16_gram763_run0Rows.map Grid.ofRows
private theorem box27686_16_gram763_run0_eq : (box27686_16_gram762_left.bind (run row27686Orientation.signs 9 0x87a187a0873080a484938043a47143717031)) = box27686_16_gram763_run0 := by decide +kernel

private theorem box27686_16_gram763_run : box27686_16_gram762_left.bind (run row27686Orientation.signs 9 0x87a187a0873080a484938043a47143717031) = box27686_16_gram763_run0 :=
  box27686_16_gram763_run0_eq

def box27686_16_gram763 : Tree 12 := .close 9 0x87a187a0873080a484938043a47143717031
private theorem box27686_16_gram763_checked : box27686_16_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram762_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram763_run (by decide +kernel)

private def box27686_16_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram762_right.bind (run row27686Orientation.signs 17 0x9174978391838173984387a184a184a087a384938193a07391438043a471a3714371))).map Grid.toRows)
private def box27686_16_gram764_run0 : Option (Grid 12) := box27686_16_gram764_run0Rows.map Grid.ofRows
private theorem box27686_16_gram764_run0_eq : (box27686_16_gram762_right.bind (run row27686Orientation.signs 17 0x9174978391838173984387a184a184a087a384938193a07391438043a471a3714371)) = box27686_16_gram764_run0 := by decide +kernel

private theorem box27686_16_gram764_run : box27686_16_gram762_right.bind (run row27686Orientation.signs 17 0x9174978391838173984387a184a184a087a384938193a07391438043a471a3714371) = box27686_16_gram764_run0 :=
  box27686_16_gram764_run0_eq

def box27686_16_gram764 : Tree 12 := .close 17 0x9174978391838173984387a184a184a087a384938193a07391438043a471a3714371
private theorem box27686_16_gram764_checked : box27686_16_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram762_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram764_run (by decide +kernel)

def box27686_16_gram762 : Tree 12 := .split 9 0x984084a084934031a0738073a37143717031 1 7 (-79948863757265) box27686_16_gram763 box27686_16_gram764
private theorem box27686_16_gram762_checked : box27686_16_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram761_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram762_run box27686_16_gram762_left_eq box27686_16_gram762_right_eq box27686_16_gram763_checked box27686_16_gram764_checked

private def box27686_16_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram761_right.bind (run row27686Orientation.signs 15 0x973171949174978387a1984187a084a084939173a0738073a37143717031))).map Grid.toRows)
private def box27686_16_gram765_run0 : Option (Grid 12) := box27686_16_gram765_run0Rows.map Grid.ofRows
private theorem box27686_16_gram765_run0_eq : (box27686_16_gram761_right.bind (run row27686Orientation.signs 15 0x973171949174978387a1984187a084a084939173a0738073a37143717031)) = box27686_16_gram765_run0 := by decide +kernel

private theorem box27686_16_gram765_run : box27686_16_gram761_right.bind (run row27686Orientation.signs 15 0x973171949174978387a1984187a084a084939173a0738073a37143717031) = box27686_16_gram765_run0 :=
  box27686_16_gram765_run0_eq

def box27686_16_gram765 : Tree 12 := .close 15 0x973171949174978387a1984187a084a084939173a0738073a37143717031
private theorem box27686_16_gram765_checked : box27686_16_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram761_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram765_run (by decide +kernel)

def box27686_16_gram761 : Tree 12 := .split 9 0x43515471a05184a7507375a1a47187317031 3 7 (99490919982621) box27686_16_gram762 box27686_16_gram765
private theorem box27686_16_gram761_checked : box27686_16_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram759_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram761_run box27686_16_gram761_left_eq box27686_16_gram761_right_eq box27686_16_gram762_checked box27686_16_gram765_checked

def box27686_16_gram759 : Tree 12 := .split 0 0x0 1 7 (-91492429629099) box27686_16_gram760 box27686_16_gram761
private theorem box27686_16_gram759_checked : box27686_16_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram753_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram759_run box27686_16_gram759_left_eq box27686_16_gram759_right_eq box27686_16_gram760_checked box27686_16_gram761_checked

def box27686_16_gram753 : Tree 12 := .split 7 0x21303210a2732130321021303271 1 10 (91492429629098) box27686_16_gram754 box27686_16_gram759
private theorem box27686_16_gram753_checked : box27686_16_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram731_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram753_run box27686_16_gram753_left_eq box27686_16_gram753_right_eq box27686_16_gram754_checked box27686_16_gram759_checked

def box27686_16_gram731 : Tree 12 := .split 0 0x0 3 7 (87553456830974) box27686_16_gram732 box27686_16_gram753
private theorem box27686_16_gram731_checked : box27686_16_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram715_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram731_run box27686_16_gram731_left_eq box27686_16_gram731_right_eq box27686_16_gram732_checked box27686_16_gram753_checked

def box27686_16_gram715 : Tree 12 := .split 0 0x0 1 10 (68405297885429) box27686_16_gram716 box27686_16_gram731
theorem box27686_16_gram715_checked : box27686_16_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram714_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram715_run box27686_16_gram715_left_eq box27686_16_gram715_right_eq box27686_16_gram716_checked box27686_16_gram731_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
