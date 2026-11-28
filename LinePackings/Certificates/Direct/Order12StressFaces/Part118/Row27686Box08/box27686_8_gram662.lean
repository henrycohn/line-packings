module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram661_left.bind (run row27686Orientation.signs 7 0x95414375a974a471547197417031))).map Grid.toRows)
private def box27686_8_gram662_run0 : Option (Grid 12) := box27686_8_gram662_run0Rows.map Grid.ofRows
private theorem box27686_8_gram662_run0_eq : (box27686_8_gram661_left.bind (run row27686Orientation.signs 7 0x95414375a974a471547197417031)) = box27686_8_gram662_run0 := by decide +kernel

private theorem box27686_8_gram662_run : box27686_8_gram661_left.bind (run row27686Orientation.signs 7 0x95414375a974a471547197417031) = box27686_8_gram662_run0 :=
  box27686_8_gram662_run0_eq

private def box27686_8_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram662_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram662_left : Option (Grid 12) := box27686_8_gram662_leftRows.map Grid.ofRows
private theorem box27686_8_gram662_left_eq : splitChild? row27686Orientation.signs box27686_8_gram662_run0 0 0 1 10 (135120817922785) false = box27686_8_gram662_left := by decide +kernel

private def box27686_8_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram662_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram662_right : Option (Grid 12) := box27686_8_gram662_rightRows.map Grid.ofRows
private theorem box27686_8_gram662_right_eq : splitChild? row27686Orientation.signs box27686_8_gram662_run0 0 0 1 10 (135120817922785) true = box27686_8_gram662_right := by decide +kernel

private theorem box27686_8_gram663_run : box27686_8_gram662_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram662_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram662_left

private def box27686_8_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram662_left 0 0 3 7 (24712096802127) false).map Grid.toRows)
private def box27686_8_gram663_left : Option (Grid 12) := box27686_8_gram663_leftRows.map Grid.ofRows
private theorem box27686_8_gram663_left_eq : splitChild? row27686Orientation.signs box27686_8_gram662_left 0 0 3 7 (24712096802127) false = box27686_8_gram663_left := by decide +kernel

private def box27686_8_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram662_left 0 0 3 7 (24712096802127) true).map Grid.toRows)
private def box27686_8_gram663_right : Option (Grid 12) := box27686_8_gram663_rightRows.map Grid.ofRows
private theorem box27686_8_gram663_right_eq : splitChild? row27686Orientation.signs box27686_8_gram662_left 0 0 3 7 (24712096802127) true = box27686_8_gram663_right := by decide +kernel

private def box27686_8_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram663_left.bind (run row27686Orientation.signs 3 0x914040314371))).map Grid.toRows)
private def box27686_8_gram664_run0 : Option (Grid 12) := box27686_8_gram664_run0Rows.map Grid.ofRows
private theorem box27686_8_gram664_run0_eq : (box27686_8_gram663_left.bind (run row27686Orientation.signs 3 0x914040314371)) = box27686_8_gram664_run0 := by decide +kernel

private theorem box27686_8_gram664_run : box27686_8_gram663_left.bind (run row27686Orientation.signs 3 0x914040314371) = box27686_8_gram664_run0 :=
  box27686_8_gram664_run0_eq

private def box27686_8_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram664_run0 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram664_left : Option (Grid 12) := box27686_8_gram664_leftRows.map Grid.ofRows
private theorem box27686_8_gram664_left_eq : splitChild? row27686Orientation.signs box27686_8_gram664_run0 0 0 1 7 (-99956054524324) false = box27686_8_gram664_left := by decide +kernel

private def box27686_8_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram664_run0 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram664_right : Option (Grid 12) := box27686_8_gram664_rightRows.map Grid.ofRows
private theorem box27686_8_gram664_right_eq : splitChild? row27686Orientation.signs box27686_8_gram664_run0 0 0 1 7 (-99956054524324) true = box27686_8_gram664_right := by decide +kernel

private def box27686_8_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram664_left.bind (run row27686Orientation.signs 16 0xa094a0848493a983a073807380919871974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_8_gram665_run0 : Option (Grid 12) := box27686_8_gram665_run0Rows.map Grid.ofRows
private theorem box27686_8_gram665_run0_eq : (box27686_8_gram664_left.bind (run row27686Orientation.signs 16 0xa094a0848493a983a073807380919871974087a39143a471a371437197417031)) = box27686_8_gram665_run0 := by decide +kernel

private theorem box27686_8_gram665_run : box27686_8_gram664_left.bind (run row27686Orientation.signs 16 0xa094a0848493a983a073807380919871974087a39143a471a371437197417031) = box27686_8_gram665_run0 :=
  box27686_8_gram665_run0_eq

def box27686_8_gram665 : Tree 12 := .close 16 0xa094a0848493a983a073807380919871974087a39143a471a371437197417031
private theorem box27686_8_gram665_checked : box27686_8_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram664_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram665_run (by decide +kernel)

private def box27686_8_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram664_right.bind (run row27686Orientation.signs 26 0x40a884a580a4a0948493a98385738473a07380738091987185715471a34197314031a94087a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_8_gram666_run0 : Option (Grid 12) := box27686_8_gram666_run0Rows.map Grid.ofRows
private theorem box27686_8_gram666_run0_eq : (box27686_8_gram664_right.bind (run row27686Orientation.signs 26 0x40a884a580a4a0948493a98385738473a07380738091987185715471a34197314031a94087a3a073914375a1a471a37143717031)) = box27686_8_gram666_run0 := by decide +kernel

private theorem box27686_8_gram666_run : box27686_8_gram664_right.bind (run row27686Orientation.signs 26 0x40a884a580a4a0948493a98385738473a07380738091987185715471a34197314031a94087a3a073914375a1a471a37143717031) = box27686_8_gram666_run0 :=
  box27686_8_gram666_run0_eq

def box27686_8_gram666 : Tree 12 := .close 26 0x40a884a580a4a0948493a98385738473a07380738091987185715471a34197314031a94087a3a073914375a1a471a37143717031
private theorem box27686_8_gram666_checked : box27686_8_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram664_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram666_run (by decide +kernel)

def box27686_8_gram664 : Tree 12 := .split 3 0x914040314371 1 7 (-99956054524324) box27686_8_gram665 box27686_8_gram666
private theorem box27686_8_gram664_checked : box27686_8_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram663_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram664_run box27686_8_gram664_left_eq box27686_8_gram664_right_eq box27686_8_gram665_checked box27686_8_gram666_checked

private def box27686_8_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram663_right.bind (run row27686Orientation.signs 4 0x9731403191434371))).map Grid.toRows)
private def box27686_8_gram667_run0 : Option (Grid 12) := box27686_8_gram667_run0Rows.map Grid.ofRows
private theorem box27686_8_gram667_run0_eq : (box27686_8_gram663_right.bind (run row27686Orientation.signs 4 0x9731403191434371)) = box27686_8_gram667_run0 := by decide +kernel

private theorem box27686_8_gram667_run : box27686_8_gram663_right.bind (run row27686Orientation.signs 4 0x9731403191434371) = box27686_8_gram667_run0 :=
  box27686_8_gram667_run0_eq

private def box27686_8_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram667_run0 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram667_left : Option (Grid 12) := box27686_8_gram667_leftRows.map Grid.ofRows
private theorem box27686_8_gram667_left_eq : splitChild? row27686Orientation.signs box27686_8_gram667_run0 0 0 1 7 (-99956054524324) false = box27686_8_gram667_left := by decide +kernel

private def box27686_8_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram667_run0 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram667_right : Option (Grid 12) := box27686_8_gram667_rightRows.map Grid.ofRows
private theorem box27686_8_gram667_right_eq : splitChild? row27686Orientation.signs box27686_8_gram667_run0 0 0 1 7 (-99956054524324) true = box27686_8_gram667_right := by decide +kernel

private def box27686_8_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram667_left.bind (run row27686Orientation.signs 12 0x817487a3849398739871a341974087a3a471a37143717031))).map Grid.toRows)
private def box27686_8_gram668_run0 : Option (Grid 12) := box27686_8_gram668_run0Rows.map Grid.ofRows
private theorem box27686_8_gram668_run0_eq : (box27686_8_gram667_left.bind (run row27686Orientation.signs 12 0x817487a3849398739871a341974087a3a471a37143717031)) = box27686_8_gram668_run0 := by decide +kernel

private theorem box27686_8_gram668_run : box27686_8_gram667_left.bind (run row27686Orientation.signs 12 0x817487a3849398739871a341974087a3a471a37143717031) = box27686_8_gram668_run0 :=
  box27686_8_gram668_run0_eq

def box27686_8_gram668 : Tree 12 := .close 12 0x817487a3849398739871a341974087a3a471a37143717031
private theorem box27686_8_gram668_checked : box27686_8_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram667_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram668_run (by decide +kernel)

private def box27686_8_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram667_right.bind (run row27686Orientation.signs 15 0xa094a0848493a9839873a07380739871a341974087a3a471a37143717031))).map Grid.toRows)
private def box27686_8_gram669_run0 : Option (Grid 12) := box27686_8_gram669_run0Rows.map Grid.ofRows
private theorem box27686_8_gram669_run0_eq : (box27686_8_gram667_right.bind (run row27686Orientation.signs 15 0xa094a0848493a9839873a07380739871a341974087a3a471a37143717031)) = box27686_8_gram669_run0 := by decide +kernel

private theorem box27686_8_gram669_run : box27686_8_gram667_right.bind (run row27686Orientation.signs 15 0xa094a0848493a9839873a07380739871a341974087a3a471a37143717031) = box27686_8_gram669_run0 :=
  box27686_8_gram669_run0_eq

def box27686_8_gram669 : Tree 12 := .close 15 0xa094a0848493a9839873a07380739871a341974087a3a471a37143717031
private theorem box27686_8_gram669_checked : box27686_8_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram667_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram669_run (by decide +kernel)

def box27686_8_gram667 : Tree 12 := .split 4 0x9731403191434371 1 7 (-99956054524324) box27686_8_gram668 box27686_8_gram669
private theorem box27686_8_gram667_checked : box27686_8_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram663_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram667_run box27686_8_gram667_left_eq box27686_8_gram667_right_eq box27686_8_gram668_checked box27686_8_gram669_checked

def box27686_8_gram663 : Tree 12 := .split 0 0x0 3 7 (24712096802127) box27686_8_gram664 box27686_8_gram667
private theorem box27686_8_gram663_checked : box27686_8_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram662_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram663_run box27686_8_gram663_left_eq box27686_8_gram663_right_eq box27686_8_gram664_checked box27686_8_gram667_checked

private def box27686_8_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram662_right.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_8_gram670_run0 : Option (Grid 12) := box27686_8_gram670_run0Rows.map Grid.ofRows
private theorem box27686_8_gram670_run0_eq : (box27686_8_gram662_right.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_8_gram670_run0 := by decide +kernel

private theorem box27686_8_gram670_run : box27686_8_gram662_right.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_8_gram670_run0 :=
  box27686_8_gram670_run0_eq

private def box27686_8_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram670_run0 0 0 3 7 (24712096802127) false).map Grid.toRows)
private def box27686_8_gram670_left : Option (Grid 12) := box27686_8_gram670_leftRows.map Grid.ofRows
private theorem box27686_8_gram670_left_eq : splitChild? row27686Orientation.signs box27686_8_gram670_run0 0 0 3 7 (24712096802127) false = box27686_8_gram670_left := by decide +kernel

private def box27686_8_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram670_run0 0 0 3 7 (24712096802127) true).map Grid.toRows)
private def box27686_8_gram670_right : Option (Grid 12) := box27686_8_gram670_rightRows.map Grid.ofRows
private theorem box27686_8_gram670_right_eq : splitChild? row27686Orientation.signs box27686_8_gram670_run0 0 0 3 7 (24712096802127) true = box27686_8_gram670_right := by decide +kernel

private def box27686_8_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram670_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_8_gram671_run0 : Option (Grid 12) := box27686_8_gram671_run0Rows.map Grid.ofRows
private theorem box27686_8_gram671_run0_eq : (box27686_8_gram670_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_8_gram671_run0 := by decide +kernel

private theorem box27686_8_gram671_run : box27686_8_gram670_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_8_gram671_run0 :=
  box27686_8_gram671_run0_eq

private def box27686_8_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram671_run0 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram671_left : Option (Grid 12) := box27686_8_gram671_leftRows.map Grid.ofRows
private theorem box27686_8_gram671_left_eq : splitChild? row27686Orientation.signs box27686_8_gram671_run0 0 0 1 7 (-99956054524324) false = box27686_8_gram671_left := by decide +kernel

private def box27686_8_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram671_run0 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram671_right : Option (Grid 12) := box27686_8_gram671_rightRows.map Grid.ofRows
private theorem box27686_8_gram671_right_eq : splitChild? row27686Orientation.signs box27686_8_gram671_run0 0 0 1 7 (-99956054524324) true = box27686_8_gram671_right := by decide +kernel

private def box27686_8_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram671_left.bind (run row27686Orientation.signs 18 0x8793984084a78793849321738073987140313270974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_8_gram672_run0 : Option (Grid 12) := box27686_8_gram672_run0Rows.map Grid.ofRows
private theorem box27686_8_gram672_run0_eq : (box27686_8_gram671_left.bind (run row27686Orientation.signs 18 0x8793984084a78793849321738073987140313270974087a39143a471a371437197417031)) = box27686_8_gram672_run0 := by decide +kernel

private theorem box27686_8_gram672_run : box27686_8_gram671_left.bind (run row27686Orientation.signs 18 0x8793984084a78793849321738073987140313270974087a39143a471a371437197417031) = box27686_8_gram672_run0 :=
  box27686_8_gram672_run0_eq

private def box27686_8_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram672_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram672_left : Option (Grid 12) := box27686_8_gram672_leftRows.map Grid.ofRows
private theorem box27686_8_gram672_left_eq : splitChild? row27686Orientation.signs box27686_8_gram672_run0 0 0 1 10 (146842405722272) false = box27686_8_gram672_left := by decide +kernel

private def box27686_8_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram672_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram672_right : Option (Grid 12) := box27686_8_gram672_rightRows.map Grid.ofRows
private theorem box27686_8_gram672_right_eq : splitChild? row27686Orientation.signs box27686_8_gram672_run0 0 0 1 10 (146842405722272) true = box27686_8_gram672_right := by decide +kernel

private def box27686_8_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram672_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341))).map Grid.toRows)
private def box27686_8_gram673_run0 : Option (Grid 12) := box27686_8_gram673_run0Rows.map Grid.ofRows
private theorem box27686_8_gram673_run0_eq : (box27686_8_gram672_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341)) = box27686_8_gram673_run0 := by decide +kernel

private theorem box27686_8_gram673_run : box27686_8_gram672_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341) = box27686_8_gram673_run0 :=
  box27686_8_gram673_run0_eq

def box27686_8_gram673 : Tree 12 := .close 5 0xa094a983a073a471a341
private theorem box27686_8_gram673_checked : box27686_8_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram672_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram673_run (by decide +kernel)

private def box27686_8_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram672_right.bind (run row27686Orientation.signs 27 0x21b6b1a561a5b2a3b193b573ba32a621b3a9b39861a5b794917497a3a983b7839873a341a621a940974061a5a27375a1a471a341a041))).map Grid.toRows)
private def box27686_8_gram674_run0 : Option (Grid 12) := box27686_8_gram674_run0Rows.map Grid.ofRows
private theorem box27686_8_gram674_run0_eq : (box27686_8_gram672_right.bind (run row27686Orientation.signs 27 0x21b6b1a561a5b2a3b193b573ba32a621b3a9b39861a5b794917497a3a983b7839873a341a621a940974061a5a27375a1a471a341a041)) = box27686_8_gram674_run0 := by decide +kernel

private theorem box27686_8_gram674_run : box27686_8_gram672_right.bind (run row27686Orientation.signs 27 0x21b6b1a561a5b2a3b193b573ba32a621b3a9b39861a5b794917497a3a983b7839873a341a621a940974061a5a27375a1a471a341a041) = box27686_8_gram674_run0 :=
  box27686_8_gram674_run0_eq

def box27686_8_gram674 : Tree 12 := .close 27 0x21b6b1a561a5b2a3b193b573ba32a621b3a9b39861a5b794917497a3a983b7839873a341a621a940974061a5a27375a1a471a341a041
private theorem box27686_8_gram674_checked : box27686_8_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram672_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram674_run (by decide +kernel)

def box27686_8_gram672 : Tree 12 := .split 18 0x8793984084a78793849321738073987140313270974087a39143a471a371437197417031 1 10 (146842405722272) box27686_8_gram673 box27686_8_gram674
private theorem box27686_8_gram672_checked : box27686_8_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram671_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram672_run box27686_8_gram672_left_eq box27686_8_gram672_right_eq box27686_8_gram673_checked box27686_8_gram674_checked

private def box27686_8_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram671_right.bind (run row27686Orientation.signs 17 0xa940984084a787938493987197402173807397314031327087a3a471a37143717031))).map Grid.toRows)
private def box27686_8_gram675_run0 : Option (Grid 12) := box27686_8_gram675_run0Rows.map Grid.ofRows
private theorem box27686_8_gram675_run0_eq : (box27686_8_gram671_right.bind (run row27686Orientation.signs 17 0xa940984084a787938493987197402173807397314031327087a3a471a37143717031)) = box27686_8_gram675_run0 := by decide +kernel

private theorem box27686_8_gram675_run : box27686_8_gram671_right.bind (run row27686Orientation.signs 17 0xa940984084a787938493987197402173807397314031327087a3a471a37143717031) = box27686_8_gram675_run0 :=
  box27686_8_gram675_run0_eq

private def box27686_8_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram675_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram675_left : Option (Grid 12) := box27686_8_gram675_leftRows.map Grid.ofRows
private theorem box27686_8_gram675_left_eq : splitChild? row27686Orientation.signs box27686_8_gram675_run0 0 0 1 10 (146842405722272) false = box27686_8_gram675_left := by decide +kernel

private def box27686_8_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram675_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram675_right : Option (Grid 12) := box27686_8_gram675_rightRows.map Grid.ofRows
private theorem box27686_8_gram675_right_eq : splitChild? row27686Orientation.signs box27686_8_gram675_run0 0 0 1 10 (146842405722272) true = box27686_8_gram675_right := by decide +kernel

private def box27686_8_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram675_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a490a94087a390a3a983a073a471a371a051a341))).map Grid.toRows)
private def box27686_8_gram676_run0 : Option (Grid 12) := box27686_8_gram676_run0Rows.map Grid.ofRows
private theorem box27686_8_gram676_run0_eq : (box27686_8_gram675_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a490a94087a390a3a983a073a471a371a051a341)) = box27686_8_gram676_run0 := by decide +kernel

private theorem box27686_8_gram676_run : box27686_8_gram675_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a490a94087a390a3a983a073a471a371a051a341) = box27686_8_gram676_run0 :=
  box27686_8_gram676_run0_eq

def box27686_8_gram676 : Tree 12 := .close 15 0x93a898a3a9839873a341a490a94087a390a3a983a073a471a371a051a341
private theorem box27686_8_gram676_checked : box27686_8_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram675_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram676_run (by decide +kernel)

private def box27686_8_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram675_right.bind (run row27686Orientation.signs 32 0x869196719861862186b996b898b696a561a598739671a651a621862161a595738273917376a2a621a94061a597a387a390a38793a983a2735371a051a341a62161a5a675a273507375a1a471a341))).map Grid.toRows)
private def box27686_8_gram677_run0 : Option (Grid 12) := box27686_8_gram677_run0Rows.map Grid.ofRows
private theorem box27686_8_gram677_run0_eq : (box27686_8_gram675_right.bind (run row27686Orientation.signs 32 0x869196719861862186b996b898b696a561a598739671a651a621862161a595738273917376a2a621a94061a597a387a390a38793a983a2735371a051a341a62161a5a675a273507375a1a471a341)) = box27686_8_gram677_run0 := by decide +kernel

private def box27686_8_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram677_run0.bind (run row27686Orientation.signs 7 0x869196719861862186b996b898b6))).map Grid.toRows)
private def box27686_8_gram677_run32 : Option (Grid 12) := box27686_8_gram677_run32Rows.map Grid.ofRows
private theorem box27686_8_gram677_run32_eq : (box27686_8_gram677_run0.bind (run row27686Orientation.signs 7 0x869196719861862186b996b898b6)) = box27686_8_gram677_run32 := by decide +kernel

private theorem box27686_8_gram677_run : box27686_8_gram675_right.bind (run row27686Orientation.signs 39 0x869196719861862186b996b898b696a561a598739671a651a621862161a595738273917376a2a621a94061a597a387a390a38793a983a2735371a051a341a62161a5a675a273507375a1a471a341) = box27686_8_gram677_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x869196719861862186b996b898b696a561a598739671a651a621862161a595738273917376a2a621a94061a597a387a390a38793a983a2735371a051a341a62161a5a675a273507375a1a471a341 box27686_8_gram677_run0_eq (box27686_8_gram677_run32_eq)

def box27686_8_gram677 : Tree 12 := .close 39 0x869196719861862186b996b898b696a561a598739671a651a621862161a595738273917376a2a621a94061a597a387a390a38793a983a2735371a051a341a62161a5a675a273507375a1a471a341
private theorem box27686_8_gram677_checked : box27686_8_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram675_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram677_run (by decide +kernel)

def box27686_8_gram675 : Tree 12 := .split 17 0xa940984084a787938493987197402173807397314031327087a3a471a37143717031 1 10 (146842405722272) box27686_8_gram676 box27686_8_gram677
private theorem box27686_8_gram675_checked : box27686_8_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram671_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram675_run box27686_8_gram675_left_eq box27686_8_gram675_right_eq box27686_8_gram676_checked box27686_8_gram677_checked

def box27686_8_gram671 : Tree 12 := .split 2 0x91434371 1 7 (-99956054524324) box27686_8_gram672 box27686_8_gram675
private theorem box27686_8_gram671_checked : box27686_8_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram670_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram671_run box27686_8_gram671_left_eq box27686_8_gram671_right_eq box27686_8_gram672_checked box27686_8_gram675_checked

private def box27686_8_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram670_right.bind (run row27686Orientation.signs 5 0x97414031917391434371))).map Grid.toRows)
private def box27686_8_gram678_run0 : Option (Grid 12) := box27686_8_gram678_run0Rows.map Grid.ofRows
private theorem box27686_8_gram678_run0_eq : (box27686_8_gram670_right.bind (run row27686Orientation.signs 5 0x97414031917391434371)) = box27686_8_gram678_run0 := by decide +kernel

private theorem box27686_8_gram678_run : box27686_8_gram670_right.bind (run row27686Orientation.signs 5 0x97414031917391434371) = box27686_8_gram678_run0 :=
  box27686_8_gram678_run0_eq

private def box27686_8_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram678_run0 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram678_left : Option (Grid 12) := box27686_8_gram678_leftRows.map Grid.ofRows
private theorem box27686_8_gram678_left_eq : splitChild? row27686Orientation.signs box27686_8_gram678_run0 0 0 1 7 (-99956054524324) false = box27686_8_gram678_left := by decide +kernel

private def box27686_8_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram678_run0 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram678_right : Option (Grid 12) := box27686_8_gram678_rightRows.map Grid.ofRows
private theorem box27686_8_gram678_right_eq : splitChild? row27686Orientation.signs box27686_8_gram678_run0 0 0 1 7 (-99956054524324) true = box27686_8_gram678_right := by decide +kernel

private def box27686_8_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram678_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a273b781a341a490b3a9b398b79497a38793b1938193a9839873a341a490a9409840974084a787a38793a9835273a073907380739871a34140313270974087a39173914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_8_gram679_run0 : Option (Grid 12) := box27686_8_gram679_run0Rows.map Grid.ofRows
private theorem box27686_8_gram679_run0_eq : (box27686_8_gram678_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a273b781a341a490b3a9b398b79497a38793b1938193a9839873a341a490a9409840974084a787a38793a9835273a073907380739871a34140313270974087a39173914375a1a471a371537143717031)) = box27686_8_gram679_run0 := by decide +kernel

private def box27686_8_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram679_run0.bind (run row27686Orientation.signs 12 0x52b6b2a3ba83b573a273b781a341a490b3a9b398b79497a3))).map Grid.toRows)
private def box27686_8_gram679_run32 : Option (Grid 12) := box27686_8_gram679_run32Rows.map Grid.ofRows
private theorem box27686_8_gram679_run32_eq : (box27686_8_gram679_run0.bind (run row27686Orientation.signs 12 0x52b6b2a3ba83b573a273b781a341a490b3a9b398b79497a3)) = box27686_8_gram679_run32 := by decide +kernel

private theorem box27686_8_gram679_run : box27686_8_gram678_left.bind (run row27686Orientation.signs 44 0x52b6b2a3ba83b573a273b781a341a490b3a9b398b79497a38793b1938193a9839873a341a490a9409840974084a787a38793a9835273a073907380739871a34140313270974087a39173914375a1a471a371537143717031) = box27686_8_gram679_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b2a3ba83b573a273b781a341a490b3a9b398b79497a38793b1938193a9839873a341a490a9409840974084a787a38793a9835273a073907380739871a34140313270974087a39173914375a1a471a371537143717031 box27686_8_gram679_run0_eq (box27686_8_gram679_run32_eq)

def box27686_8_gram679 : Tree 12 := .close 44 0x52b6b2a3ba83b573a273b781a341a490b3a9b398b79497a38793b1938193a9839873a341a490a9409840974084a787a38793a9835273a073907380739871a34140313270974087a39173914375a1a471a371537143717031
private theorem box27686_8_gram679_checked : box27686_8_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram678_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram679_run (by decide +kernel)

private def box27686_8_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram678_right.bind (run row27686Orientation.signs 19 0x8493984084a787938493927321738073987140313270a940974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_8_gram680_run0 : Option (Grid 12) := box27686_8_gram680_run0Rows.map Grid.ofRows
private theorem box27686_8_gram680_run0_eq : (box27686_8_gram678_right.bind (run row27686Orientation.signs 19 0x8493984084a787938493927321738073987140313270a940974087a39143a471a37143717031)) = box27686_8_gram680_run0 := by decide +kernel

private theorem box27686_8_gram680_run : box27686_8_gram678_right.bind (run row27686Orientation.signs 19 0x8493984084a787938493927321738073987140313270a940974087a39143a471a37143717031) = box27686_8_gram680_run0 :=
  box27686_8_gram680_run0_eq

private def box27686_8_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram680_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram680_left : Option (Grid 12) := box27686_8_gram680_leftRows.map Grid.ofRows
private theorem box27686_8_gram680_left_eq : splitChild? row27686Orientation.signs box27686_8_gram680_run0 0 0 1 10 (146842405722272) false = box27686_8_gram680_left := by decide +kernel

private def box27686_8_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram680_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram680_right : Option (Grid 12) := box27686_8_gram680_rightRows.map Grid.ofRows
private theorem box27686_8_gram680_right_eq : splitChild? row27686Orientation.signs box27686_8_gram680_run0 0 0 1 10 (146842405722272) true = box27686_8_gram680_right := by decide +kernel

private def box27686_8_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram680_left.bind (run row27686Orientation.signs 10 0x40a8a09490a380a3a983a073a471a371a051a341))).map Grid.toRows)
private def box27686_8_gram681_run0 : Option (Grid 12) := box27686_8_gram681_run0Rows.map Grid.ofRows
private theorem box27686_8_gram681_run0_eq : (box27686_8_gram680_left.bind (run row27686Orientation.signs 10 0x40a8a09490a380a3a983a073a471a371a051a341)) = box27686_8_gram681_run0 := by decide +kernel

private theorem box27686_8_gram681_run : box27686_8_gram680_left.bind (run row27686Orientation.signs 10 0x40a8a09490a380a3a983a073a471a371a051a341) = box27686_8_gram681_run0 :=
  box27686_8_gram681_run0_eq

def box27686_8_gram681 : Tree 12 := .close 10 0x40a8a09490a380a3a983a073a471a371a051a341
private theorem box27686_8_gram681_checked : box27686_8_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram680_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram681_run (by decide +kernel)

private def box27686_8_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram680_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b265b2a3b193ba83b573a2732173b792a341a62192a032a0a9409740b3a9b39861a5b79490a39873a27352732173a62132a0a940974061a5a67597a387a390a3a983a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_8_gram682_run0 : Option (Grid 12) := box27686_8_gram682_run0Rows.map Grid.ofRows
private theorem box27686_8_gram682_run0_eq : (box27686_8_gram680_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b265b2a3b193ba83b573a2732173b792a341a62192a032a0a9409740b3a9b39861a5b79490a39873a27352732173a62132a0a940974061a5a67597a387a390a3a983a273a07375a1a471a051a341)) = box27686_8_gram682_run0 := by decide +kernel

private def box27686_8_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram682_run0.bind (run row27686Orientation.signs 10 0x21b6b1a561a5b265b2a3b193ba83b573a2732173))).map Grid.toRows)
private def box27686_8_gram682_run32 : Option (Grid 12) := box27686_8_gram682_run32Rows.map Grid.ofRows
private theorem box27686_8_gram682_run32_eq : (box27686_8_gram682_run0.bind (run row27686Orientation.signs 10 0x21b6b1a561a5b265b2a3b193ba83b573a2732173)) = box27686_8_gram682_run32 := by decide +kernel

private theorem box27686_8_gram682_run : box27686_8_gram680_right.bind (run row27686Orientation.signs 42 0x21b6b1a561a5b265b2a3b193ba83b573a2732173b792a341a62192a032a0a9409740b3a9b39861a5b79490a39873a27352732173a62132a0a940974061a5a67597a387a390a3a983a273a07375a1a471a051a341) = box27686_8_gram682_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x21b6b1a561a5b265b2a3b193ba83b573a2732173b792a341a62192a032a0a9409740b3a9b39861a5b79490a39873a27352732173a62132a0a940974061a5a67597a387a390a3a983a273a07375a1a471a051a341 box27686_8_gram682_run0_eq (box27686_8_gram682_run32_eq)

def box27686_8_gram682 : Tree 12 := .close 42 0x21b6b1a561a5b265b2a3b193ba83b573a2732173b792a341a62192a032a0a9409740b3a9b39861a5b79490a39873a27352732173a62132a0a940974061a5a67597a387a390a3a983a273a07375a1a471a051a341
private theorem box27686_8_gram682_checked : box27686_8_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram680_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram682_run (by decide +kernel)

def box27686_8_gram680 : Tree 12 := .split 19 0x8493984084a787938493927321738073987140313270a940974087a39143a471a37143717031 1 10 (146842405722272) box27686_8_gram681 box27686_8_gram682
private theorem box27686_8_gram680_checked : box27686_8_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram678_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram680_run box27686_8_gram680_left_eq box27686_8_gram680_right_eq box27686_8_gram681_checked box27686_8_gram682_checked

def box27686_8_gram678 : Tree 12 := .split 5 0x97414031917391434371 1 7 (-99956054524324) box27686_8_gram679 box27686_8_gram680
private theorem box27686_8_gram678_checked : box27686_8_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram670_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram678_run box27686_8_gram678_left_eq box27686_8_gram678_right_eq box27686_8_gram679_checked box27686_8_gram680_checked

def box27686_8_gram670 : Tree 12 := .split 3 0xa051507375a1 3 7 (24712096802127) box27686_8_gram671 box27686_8_gram678
private theorem box27686_8_gram670_checked : box27686_8_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram662_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram670_run box27686_8_gram670_left_eq box27686_8_gram670_right_eq box27686_8_gram671_checked box27686_8_gram678_checked

def box27686_8_gram662 : Tree 12 := .split 7 0x95414375a974a471547197417031 1 10 (135120817922785) box27686_8_gram663 box27686_8_gram670
theorem box27686_8_gram662_checked : box27686_8_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram661_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram662_run box27686_8_gram662_left_eq box27686_8_gram662_right_eq box27686_8_gram663_checked box27686_8_gram670_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
