module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_15_gram80_run : box36653_15_gram79_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram79_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram79_left

private def box36653_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram79_left 0 0 0 5 (53751889668118) false).map Grid.toRows)
private def box36653_15_gram80_left : Option (Grid 11) := box36653_15_gram80_leftRows.map Grid.ofRows
private theorem box36653_15_gram80_left_eq : splitChild? row36653Orientation.signs box36653_15_gram79_left 0 0 0 5 (53751889668118) false = box36653_15_gram80_left := by decide +kernel

private def box36653_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram79_left 0 0 0 5 (53751889668118) true).map Grid.toRows)
private def box36653_15_gram80_right : Option (Grid 11) := box36653_15_gram80_rightRows.map Grid.ofRows
private theorem box36653_15_gram80_right_eq : splitChild? row36653Orientation.signs box36653_15_gram79_left 0 0 0 5 (53751889668118) true = box36653_15_gram80_right := by decide +kernel

private def box36653_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram80_left.bind (run row36653Orientation.signs 4 0x5021215050212150))).map Grid.toRows)
private def box36653_15_gram81_run0 : Option (Grid 11) := box36653_15_gram81_run0Rows.map Grid.ofRows
private theorem box36653_15_gram81_run0_eq : (box36653_15_gram80_left.bind (run row36653Orientation.signs 4 0x5021215050212150)) = box36653_15_gram81_run0 := by decide +kernel

private theorem box36653_15_gram81_run : box36653_15_gram80_left.bind (run row36653Orientation.signs 4 0x5021215050212150) = box36653_15_gram81_run0 :=
  box36653_15_gram81_run0_eq

private def box36653_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram81_run0 0 0 0 8 (151981013213558) false).map Grid.toRows)
private def box36653_15_gram81_left : Option (Grid 11) := box36653_15_gram81_leftRows.map Grid.ofRows
private theorem box36653_15_gram81_left_eq : splitChild? row36653Orientation.signs box36653_15_gram81_run0 0 0 0 8 (151981013213558) false = box36653_15_gram81_left := by decide +kernel

private def box36653_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram81_run0 0 0 0 8 (151981013213558) true).map Grid.toRows)
private def box36653_15_gram81_right : Option (Grid 11) := box36653_15_gram81_rightRows.map Grid.ofRows
private theorem box36653_15_gram81_right_eq : splitChild? row36653Orientation.signs box36653_15_gram81_run0 0 0 0 8 (151981013213558) true = box36653_15_gram81_right := by decide +kernel

private def box36653_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram81_left.bind (run row36653Orientation.signs 1 0x8210))).map Grid.toRows)
private def box36653_15_gram82_run0 : Option (Grid 11) := box36653_15_gram82_run0Rows.map Grid.ofRows
private theorem box36653_15_gram82_run0_eq : (box36653_15_gram81_left.bind (run row36653Orientation.signs 1 0x8210)) = box36653_15_gram82_run0 := by decide +kernel

private theorem box36653_15_gram82_run : box36653_15_gram81_left.bind (run row36653Orientation.signs 1 0x8210) = box36653_15_gram82_run0 :=
  box36653_15_gram82_run0_eq

private def box36653_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram82_run0 0 0 5 8 (-151981013213558) false).map Grid.toRows)
private def box36653_15_gram82_left : Option (Grid 11) := box36653_15_gram82_leftRows.map Grid.ofRows
private theorem box36653_15_gram82_left_eq : splitChild? row36653Orientation.signs box36653_15_gram82_run0 0 0 5 8 (-151981013213558) false = box36653_15_gram82_left := by decide +kernel

private def box36653_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram82_run0 0 0 5 8 (-151981013213558) true).map Grid.toRows)
private def box36653_15_gram82_right : Option (Grid 11) := box36653_15_gram82_rightRows.map Grid.ofRows
private theorem box36653_15_gram82_right_eq : splitChild? row36653Orientation.signs box36653_15_gram82_run0 0 0 5 8 (-151981013213558) true = box36653_15_gram82_right := by decide +kernel

private def box36653_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram82_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a052a3424210a254425140514210321054a8a285408131808150))).map Grid.toRows)
private def box36653_15_gram83_run0 : Option (Grid 11) := box36653_15_gram83_run0Rows.map Grid.ofRows
private theorem box36653_15_gram83_run0_eq : (box36653_15_gram82_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a052a3424210a254425140514210321054a8a285408131808150)) = box36653_15_gram83_run0 := by decide +kernel

private def box36653_15_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram83_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a083a052a3424210a2544251))).map Grid.toRows)
private def box36653_15_gram83_run8 : Option (Grid 11) := box36653_15_gram83_run8Rows.map Grid.ofRows
private theorem box36653_15_gram83_run8_eq : (box36653_15_gram83_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a083a052a3424210a2544251)) = box36653_15_gram83_run8 := by decide +kernel

private def box36653_15_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram83_run8.bind (run row36653Orientation.signs 1 0xa450))).map Grid.toRows)
private def box36653_15_gram83_run16 : Option (Grid 11) := box36653_15_gram83_run16Rows.map Grid.ofRows
private theorem box36653_15_gram83_run16_eq : (box36653_15_gram83_run8.bind (run row36653Orientation.signs 1 0xa450)) = box36653_15_gram83_run16 := by decide +kernel

private theorem box36653_15_gram83_run : box36653_15_gram82_left.bind (run row36653Orientation.signs 17 0xa450541040a5a083a052a3424210a254425140514210321054a8a285408131808150) = box36653_15_gram83_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa450541040a5a083a052a3424210a254425140514210321054a8a285408131808150 box36653_15_gram83_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa450541040a5a083a052a3424210a2544251 box36653_15_gram83_run8_eq (box36653_15_gram83_run16_eq))

def box36653_15_gram83 : Tree 11 := .close 17 0xa450541040a5a083a052a3424210a254425140514210321054a8a285408131808150
private theorem box36653_15_gram83_checked : box36653_15_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram82_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram83_run (by decide +kernel)

private def box36653_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram82_right.bind (run row36653Orientation.signs 4 0x531053a831808150))).map Grid.toRows)
private def box36653_15_gram84_run0 : Option (Grid 11) := box36653_15_gram84_run0Rows.map Grid.ofRows
private theorem box36653_15_gram84_run0_eq : (box36653_15_gram82_right.bind (run row36653Orientation.signs 4 0x531053a831808150)) = box36653_15_gram84_run0 := by decide +kernel

private theorem box36653_15_gram84_run : box36653_15_gram82_right.bind (run row36653Orientation.signs 4 0x531053a831808150) = box36653_15_gram84_run0 :=
  box36653_15_gram84_run0_eq

private def box36653_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram84_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram84_left : Option (Grid 11) := box36653_15_gram84_leftRows.map Grid.ofRows
private theorem box36653_15_gram84_left_eq : splitChild? row36653Orientation.signs box36653_15_gram84_run0 0 0 0 8 (127423732327198) false = box36653_15_gram84_left := by decide +kernel

private def box36653_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram84_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram84_right : Option (Grid 11) := box36653_15_gram84_rightRows.map Grid.ofRows
private theorem box36653_15_gram84_right_eq : splitChild? row36653Orientation.signs box36653_15_gram84_run0 0 0 0 8 (127423732327198) true = box36653_15_gram84_right := by decide +kernel

private def box36653_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram84_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_15_gram85_run0 : Option (Grid 11) := box36653_15_gram85_run0Rows.map Grid.ofRows
private theorem box36653_15_gram85_run0_eq : (box36653_15_gram84_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_15_gram85_run0 := by decide +kernel

private theorem box36653_15_gram85_run : box36653_15_gram84_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_15_gram85_run0 :=
  box36653_15_gram85_run0_eq

def box36653_15_gram85 : Tree 11 := .close 2 0x80535380
private theorem box36653_15_gram85_checked : box36653_15_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram85_run (by decide +kernel)

private def box36653_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram84_right.bind (run row36653Orientation.signs 2 0x50835380))).map Grid.toRows)
private def box36653_15_gram86_run0 : Option (Grid 11) := box36653_15_gram86_run0Rows.map Grid.ofRows
private theorem box36653_15_gram86_run0_eq : (box36653_15_gram84_right.bind (run row36653Orientation.signs 2 0x50835380)) = box36653_15_gram86_run0 := by decide +kernel

private theorem box36653_15_gram86_run : box36653_15_gram84_right.bind (run row36653Orientation.signs 2 0x50835380) = box36653_15_gram86_run0 :=
  box36653_15_gram86_run0_eq

def box36653_15_gram86 : Tree 11 := .close 2 0x50835380
private theorem box36653_15_gram86_checked : box36653_15_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram86_run (by decide +kernel)

def box36653_15_gram84 : Tree 11 := .split 4 0x531053a831808150 0 8 (127423732327198) box36653_15_gram85 box36653_15_gram86
private theorem box36653_15_gram84_checked : box36653_15_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram82_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram84_run box36653_15_gram84_left_eq box36653_15_gram84_right_eq box36653_15_gram85_checked box36653_15_gram86_checked

def box36653_15_gram82 : Tree 11 := .split 1 0x8210 5 8 (-151981013213558) box36653_15_gram83 box36653_15_gram84
private theorem box36653_15_gram82_checked : box36653_15_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram81_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram82_run box36653_15_gram82_left_eq box36653_15_gram82_right_eq box36653_15_gram83_checked box36653_15_gram84_checked

private def box36653_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram81_right.bind (run row36653Orientation.signs 8 0x42103210408331606152502153602150652053108210608350213180815021508130))).map Grid.toRows)
private def box36653_15_gram87_run0 : Option (Grid 11) := box36653_15_gram87_run0Rows.map Grid.ofRows
private theorem box36653_15_gram87_run0_eq : (box36653_15_gram81_right.bind (run row36653Orientation.signs 8 0x42103210408331606152502153602150652053108210608350213180815021508130)) = box36653_15_gram87_run0 := by decide +kernel

private def box36653_15_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram87_run0.bind (run row36653Orientation.signs 8 0x421032104083316061525021536021506520))).map Grid.toRows)
private def box36653_15_gram87_run8 : Option (Grid 11) := box36653_15_gram87_run8Rows.map Grid.ofRows
private theorem box36653_15_gram87_run8_eq : (box36653_15_gram87_run0.bind (run row36653Orientation.signs 8 0x421032104083316061525021536021506520)) = box36653_15_gram87_run8 := by decide +kernel

private def box36653_15_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram87_run8.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_15_gram87_run16 : Option (Grid 11) := box36653_15_gram87_run16Rows.map Grid.ofRows
private theorem box36653_15_gram87_run16_eq : (box36653_15_gram87_run8.bind (run row36653Orientation.signs 1 0x4210)) = box36653_15_gram87_run16 := by decide +kernel

private theorem box36653_15_gram87_run : box36653_15_gram81_right.bind (run row36653Orientation.signs 17 0x42103210408331606152502153602150652053108210608350213180815021508130) = box36653_15_gram87_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x42103210408331606152502153602150652053108210608350213180815021508130 box36653_15_gram87_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x421032104083316061525021536021506520 box36653_15_gram87_run8_eq (box36653_15_gram87_run16_eq))

private def box36653_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram87_run16 0 0 5 8 (-151981013213558) false).map Grid.toRows)
private def box36653_15_gram87_left : Option (Grid 11) := box36653_15_gram87_leftRows.map Grid.ofRows
private theorem box36653_15_gram87_left_eq : splitChild? row36653Orientation.signs box36653_15_gram87_run16 0 0 5 8 (-151981013213558) false = box36653_15_gram87_left := by decide +kernel

private def box36653_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram87_run16 0 0 5 8 (-151981013213558) true).map Grid.toRows)
private def box36653_15_gram87_right : Option (Grid 11) := box36653_15_gram87_rightRows.map Grid.ofRows
private theorem box36653_15_gram87_right_eq : splitChild? row36653Orientation.signs box36653_15_gram87_run16 0 0 5 8 (-151981013213558) true = box36653_15_gram87_right := by decide +kernel

private def box36653_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram87_left.bind (run row36653Orientation.signs 8 0x53a8a361536063503150653053a860a8a154a054a083a052a342425143803160421054a8a685a285408561526580))).map Grid.toRows)
private def box36653_15_gram88_run0 : Option (Grid 11) := box36653_15_gram88_run0Rows.map Grid.ofRows
private theorem box36653_15_gram88_run0_eq : (box36653_15_gram87_left.bind (run row36653Orientation.signs 8 0x53a8a361536063503150653053a860a8a154a054a083a052a342425143803160421054a8a685a285408561526580)) = box36653_15_gram88_run0 := by decide +kernel

private def box36653_15_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram88_run0.bind (run row36653Orientation.signs 8 0x53a8a361536063503150653053a860a8a154a054a083a052a34242514380))).map Grid.toRows)
private def box36653_15_gram88_run8 : Option (Grid 11) := box36653_15_gram88_run8Rows.map Grid.ofRows
private theorem box36653_15_gram88_run8_eq : (box36653_15_gram88_run0.bind (run row36653Orientation.signs 8 0x53a8a361536063503150653053a860a8a154a054a083a052a34242514380)) = box36653_15_gram88_run8 := by decide +kernel

private def box36653_15_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram88_run8.bind (run row36653Orientation.signs 7 0x53a8a361536063503150653053a8))).map Grid.toRows)
private def box36653_15_gram88_run16 : Option (Grid 11) := box36653_15_gram88_run16Rows.map Grid.ofRows
private theorem box36653_15_gram88_run16_eq : (box36653_15_gram88_run8.bind (run row36653Orientation.signs 7 0x53a8a361536063503150653053a8)) = box36653_15_gram88_run16 := by decide +kernel

private theorem box36653_15_gram88_run : box36653_15_gram87_left.bind (run row36653Orientation.signs 23 0x53a8a361536063503150653053a860a8a154a054a083a052a342425143803160421054a8a685a285408561526580) = box36653_15_gram88_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x53a8a361536063503150653053a860a8a154a054a083a052a342425143803160421054a8a685a285408561526580 box36653_15_gram88_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x53a8a361536063503150653053a860a8a154a054a083a052a34242514380 box36653_15_gram88_run8_eq (box36653_15_gram88_run16_eq))

def box36653_15_gram88 : Tree 11 := .close 23 0x53a8a361536063503150653053a860a8a154a054a083a052a342425143803160421054a8a685a285408561526580
private theorem box36653_15_gram88_checked : box36653_15_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram88_run (by decide +kernel)

private def box36653_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram87_right.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_15_gram89_run0 : Option (Grid 11) := box36653_15_gram89_run0Rows.map Grid.ofRows
private theorem box36653_15_gram89_run0_eq : (box36653_15_gram87_right.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_15_gram89_run0 := by decide +kernel

private theorem box36653_15_gram89_run : box36653_15_gram87_right.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_15_gram89_run0 :=
  box36653_15_gram89_run0_eq

private def box36653_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram89_run0 0 0 0 8 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram89_left : Option (Grid 11) := box36653_15_gram89_leftRows.map Grid.ofRows
private theorem box36653_15_gram89_left_eq : splitChild? row36653Orientation.signs box36653_15_gram89_run0 0 0 0 8 (176538294099918) false = box36653_15_gram89_left := by decide +kernel

private def box36653_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram89_run0 0 0 0 8 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram89_right : Option (Grid 11) := box36653_15_gram89_rightRows.map Grid.ofRows
private theorem box36653_15_gram89_right_eq : splitChild? row36653Orientation.signs box36653_15_gram89_run0 0 0 0 8 (176538294099918) true = box36653_15_gram89_right := by decide +kernel

private def box36653_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram89_left.bind (run row36653Orientation.signs 6 0x53a8a3424231538043803180))).map Grid.toRows)
private def box36653_15_gram90_run0 : Option (Grid 11) := box36653_15_gram90_run0Rows.map Grid.ofRows
private theorem box36653_15_gram90_run0_eq : (box36653_15_gram89_left.bind (run row36653Orientation.signs 6 0x53a8a3424231538043803180)) = box36653_15_gram90_run0 := by decide +kernel

private theorem box36653_15_gram90_run : box36653_15_gram89_left.bind (run row36653Orientation.signs 6 0x53a8a3424231538043803180) = box36653_15_gram90_run0 :=
  box36653_15_gram90_run0_eq

def box36653_15_gram90 : Tree 11 := .close 6 0x53a8a3424231538043803180
private theorem box36653_15_gram90_checked : box36653_15_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram89_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram90_run (by decide +kernel)

private def box36653_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram89_right.bind (run row36653Orientation.signs 8 0x3250321053a832a8a285a342423143803180825081508130))).map Grid.toRows)
private def box36653_15_gram91_run0 : Option (Grid 11) := box36653_15_gram91_run0Rows.map Grid.ofRows
private theorem box36653_15_gram91_run0_eq : (box36653_15_gram89_right.bind (run row36653Orientation.signs 8 0x3250321053a832a8a285a342423143803180825081508130)) = box36653_15_gram91_run0 := by decide +kernel

private def box36653_15_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram91_run0.bind (run row36653Orientation.signs 4 0x3250321053a832a8))).map Grid.toRows)
private def box36653_15_gram91_run8 : Option (Grid 11) := box36653_15_gram91_run8Rows.map Grid.ofRows
private theorem box36653_15_gram91_run8_eq : (box36653_15_gram91_run0.bind (run row36653Orientation.signs 4 0x3250321053a832a8)) = box36653_15_gram91_run8 := by decide +kernel

private theorem box36653_15_gram91_run : box36653_15_gram89_right.bind (run row36653Orientation.signs 12 0x3250321053a832a8a285a342423143803180825081508130) = box36653_15_gram91_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x3250321053a832a8a285a342423143803180825081508130 box36653_15_gram91_run0_eq (box36653_15_gram91_run8_eq)

def box36653_15_gram91 : Tree 11 := .close 12 0x3250321053a832a8a285a342423143803180825081508130
private theorem box36653_15_gram91_checked : box36653_15_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram89_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram91_run (by decide +kernel)

def box36653_15_gram89 : Tree 11 := .split 2 0xa2858250 0 8 (176538294099918) box36653_15_gram90 box36653_15_gram91
private theorem box36653_15_gram89_checked : box36653_15_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram87_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram89_run box36653_15_gram89_left_eq box36653_15_gram89_right_eq box36653_15_gram90_checked box36653_15_gram91_checked

def box36653_15_gram87 : Tree 11 := .split 17 0x42103210408331606152502153602150652053108210608350213180815021508130 5 8 (-151981013213558) box36653_15_gram88 box36653_15_gram89
private theorem box36653_15_gram87_checked : box36653_15_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram87_run box36653_15_gram87_left_eq box36653_15_gram87_right_eq box36653_15_gram88_checked box36653_15_gram89_checked

def box36653_15_gram81 : Tree 11 := .split 4 0x5021215050212150 0 8 (151981013213558) box36653_15_gram82 box36653_15_gram87
private theorem box36653_15_gram81_checked : box36653_15_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram80_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram81_run box36653_15_gram81_left_eq box36653_15_gram81_right_eq box36653_15_gram82_checked box36653_15_gram87_checked

private def box36653_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram80_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram92_run0 : Option (Grid 11) := box36653_15_gram92_run0Rows.map Grid.ofRows
private theorem box36653_15_gram92_run0_eq : (box36653_15_gram80_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram92_run0 := by decide +kernel

private theorem box36653_15_gram92_run : box36653_15_gram80_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram92_run0 :=
  box36653_15_gram92_run0_eq

private def box36653_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram92_run0 0 0 0 8 (151981013213558) false).map Grid.toRows)
private def box36653_15_gram92_left : Option (Grid 11) := box36653_15_gram92_leftRows.map Grid.ofRows
private theorem box36653_15_gram92_left_eq : splitChild? row36653Orientation.signs box36653_15_gram92_run0 0 0 0 8 (151981013213558) false = box36653_15_gram92_left := by decide +kernel

private def box36653_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram92_run0 0 0 0 8 (151981013213558) true).map Grid.toRows)
private def box36653_15_gram92_right : Option (Grid 11) := box36653_15_gram92_rightRows.map Grid.ofRows
private theorem box36653_15_gram92_right_eq : splitChild? row36653Orientation.signs box36653_15_gram92_run0 0 0 0 8 (151981013213558) true = box36653_15_gram92_right := by decide +kernel

private theorem box36653_15_gram93_run : box36653_15_gram92_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram92_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram92_left

private def box36653_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram92_left 0 0 5 8 (-151981013213558) false).map Grid.toRows)
private def box36653_15_gram93_left : Option (Grid 11) := box36653_15_gram93_leftRows.map Grid.ofRows
private theorem box36653_15_gram93_left_eq : splitChild? row36653Orientation.signs box36653_15_gram92_left 0 0 5 8 (-151981013213558) false = box36653_15_gram93_left := by decide +kernel

private def box36653_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram92_left 0 0 5 8 (-151981013213558) true).map Grid.toRows)
private def box36653_15_gram93_right : Option (Grid 11) := box36653_15_gram93_rightRows.map Grid.ofRows
private theorem box36653_15_gram93_right_eq : splitChild? row36653Orientation.signs box36653_15_gram92_left 0 0 5 8 (-151981013213558) true = box36653_15_gram93_right := by decide +kernel

private def box36653_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram93_left.bind (run row36653Orientation.signs 3 0xa15454a882a5))).map Grid.toRows)
private def box36653_15_gram94_run0 : Option (Grid 11) := box36653_15_gram94_run0Rows.map Grid.ofRows
private theorem box36653_15_gram94_run0_eq : (box36653_15_gram93_left.bind (run row36653Orientation.signs 3 0xa15454a882a5)) = box36653_15_gram94_run0 := by decide +kernel

private theorem box36653_15_gram94_run : box36653_15_gram93_left.bind (run row36653Orientation.signs 3 0xa15454a882a5) = box36653_15_gram94_run0 :=
  box36653_15_gram94_run0_eq

private def box36653_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram94_run0 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram94_left : Option (Grid 11) := box36653_15_gram94_leftRows.map Grid.ofRows
private theorem box36653_15_gram94_left_eq : splitChild? row36653Orientation.signs box36653_15_gram94_run0 0 0 0 5 (78309170554478) false = box36653_15_gram94_left := by decide +kernel

private def box36653_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram94_run0 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram94_right : Option (Grid 11) := box36653_15_gram94_rightRows.map Grid.ofRows
private theorem box36653_15_gram94_right_eq : splitChild? row36653Orientation.signs box36653_15_gram94_run0 0 0 0 5 (78309170554478) true = box36653_15_gram94_right := by decide +kernel

private def box36653_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram94_left.bind (run row36653Orientation.signs 2 0x81502150))).map Grid.toRows)
private def box36653_15_gram95_run0 : Option (Grid 11) := box36653_15_gram95_run0Rows.map Grid.ofRows
private theorem box36653_15_gram95_run0_eq : (box36653_15_gram94_left.bind (run row36653Orientation.signs 2 0x81502150)) = box36653_15_gram95_run0 := by decide +kernel

private theorem box36653_15_gram95_run : box36653_15_gram94_left.bind (run row36653Orientation.signs 2 0x81502150) = box36653_15_gram95_run0 :=
  box36653_15_gram95_run0_eq

private def box36653_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram95_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram95_left : Option (Grid 11) := box36653_15_gram95_leftRows.map Grid.ofRows
private theorem box36653_15_gram95_left_eq : splitChild? row36653Orientation.signs box36653_15_gram95_run0 0 0 0 8 (127423732327198) false = box36653_15_gram95_left := by decide +kernel

private def box36653_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram95_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram95_right : Option (Grid 11) := box36653_15_gram95_rightRows.map Grid.ofRows
private theorem box36653_15_gram95_right_eq : splitChild? row36653Orientation.signs box36653_15_gram95_run0 0 0 0 8 (127423732327198) true = box36653_15_gram95_right := by decide +kernel

private def box36653_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram95_left.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210))).map Grid.toRows)
private def box36653_15_gram96_run0 : Option (Grid 11) := box36653_15_gram96_run0Rows.map Grid.ofRows
private theorem box36653_15_gram96_run0_eq : (box36653_15_gram95_left.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210)) = box36653_15_gram96_run0 := by decide +kernel

private theorem box36653_15_gram96_run : box36653_15_gram95_left.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210) = box36653_15_gram96_run0 :=
  box36653_15_gram96_run0_eq

private def box36653_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram96_run0 0 0 5 8 (-176538294099918) false).map Grid.toRows)
private def box36653_15_gram96_left : Option (Grid 11) := box36653_15_gram96_leftRows.map Grid.ofRows
private theorem box36653_15_gram96_left_eq : splitChild? row36653Orientation.signs box36653_15_gram96_run0 0 0 5 8 (-176538294099918) false = box36653_15_gram96_left := by decide +kernel

private def box36653_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram96_run0 0 0 5 8 (-176538294099918) true).map Grid.toRows)
private def box36653_15_gram96_right : Option (Grid 11) := box36653_15_gram96_rightRows.map Grid.ofRows
private theorem box36653_15_gram96_right_eq : splitChild? row36653Orientation.signs box36653_15_gram96_run0 0 0 5 8 (-176538294099918) true = box36653_15_gram96_right := by decide +kernel

private def box36653_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram96_left.bind (run row36653Orientation.signs 8 0xa083a34243804210321040a5a285a0545481408131808150))).map Grid.toRows)
private def box36653_15_gram97_run0 : Option (Grid 11) := box36653_15_gram97_run0Rows.map Grid.ofRows
private theorem box36653_15_gram97_run0_eq : (box36653_15_gram96_left.bind (run row36653Orientation.signs 8 0xa083a34243804210321040a5a285a0545481408131808150)) = box36653_15_gram97_run0 := by decide +kernel

private def box36653_15_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram97_run0.bind (run row36653Orientation.signs 4 0xa083a34243804210))).map Grid.toRows)
private def box36653_15_gram97_run8 : Option (Grid 11) := box36653_15_gram97_run8Rows.map Grid.ofRows
private theorem box36653_15_gram97_run8_eq : (box36653_15_gram97_run0.bind (run row36653Orientation.signs 4 0xa083a34243804210)) = box36653_15_gram97_run8 := by decide +kernel

private theorem box36653_15_gram97_run : box36653_15_gram96_left.bind (run row36653Orientation.signs 12 0xa083a34243804210321040a5a285a0545481408131808150) = box36653_15_gram97_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa083a34243804210321040a5a285a0545481408131808150 box36653_15_gram97_run0_eq (box36653_15_gram97_run8_eq)

def box36653_15_gram97 : Tree 11 := .close 12 0xa083a34243804210321040a5a285a0545481408131808150
private theorem box36653_15_gram97_checked : box36653_15_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram96_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram97_run (by decide +kernel)

private def box36653_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram96_right.bind (run row36653Orientation.signs 3 0xa85050a8a085))).map Grid.toRows)
private def box36653_15_gram98_run0 : Option (Grid 11) := box36653_15_gram98_run0Rows.map Grid.ofRows
private theorem box36653_15_gram98_run0_eq : (box36653_15_gram96_right.bind (run row36653Orientation.signs 3 0xa85050a8a085)) = box36653_15_gram98_run0 := by decide +kernel

private theorem box36653_15_gram98_run : box36653_15_gram96_right.bind (run row36653Orientation.signs 3 0xa85050a8a085) = box36653_15_gram98_run0 :=
  box36653_15_gram98_run0_eq

def box36653_15_gram98 : Tree 11 := .close 3 0xa85050a8a085
private theorem box36653_15_gram98_checked : box36653_15_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram96_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram98_run (by decide +kernel)

def box36653_15_gram96 : Tree 11 := .split 5 0xa054a052a285a0838210 5 8 (-176538294099918) box36653_15_gram97 box36653_15_gram98
private theorem box36653_15_gram96_checked : box36653_15_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram96_run box36653_15_gram96_left_eq box36653_15_gram96_right_eq box36653_15_gram97_checked box36653_15_gram98_checked

private def box36653_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram95_right.bind (run row36653Orientation.signs 8 0xa052438042103210a2854081318081508210))).map Grid.toRows)
private def box36653_15_gram99_run0 : Option (Grid 11) := box36653_15_gram99_run0Rows.map Grid.ofRows
private theorem box36653_15_gram99_run0_eq : (box36653_15_gram95_right.bind (run row36653Orientation.signs 8 0xa052438042103210a2854081318081508210)) = box36653_15_gram99_run0 := by decide +kernel

private def box36653_15_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram99_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_15_gram99_run8 : Option (Grid 11) := box36653_15_gram99_run8Rows.map Grid.ofRows
private theorem box36653_15_gram99_run8_eq : (box36653_15_gram99_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_15_gram99_run8 := by decide +kernel

private theorem box36653_15_gram99_run : box36653_15_gram95_right.bind (run row36653Orientation.signs 9 0xa052438042103210a2854081318081508210) = box36653_15_gram99_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa052438042103210a2854081318081508210 box36653_15_gram99_run0_eq (box36653_15_gram99_run8_eq)

private def box36653_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram99_run8 0 0 5 8 (-176538294099918) false).map Grid.toRows)
private def box36653_15_gram99_left : Option (Grid 11) := box36653_15_gram99_leftRows.map Grid.ofRows
private theorem box36653_15_gram99_left_eq : splitChild? row36653Orientation.signs box36653_15_gram99_run8 0 0 5 8 (-176538294099918) false = box36653_15_gram99_left := by decide +kernel

private def box36653_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram99_run8 0 0 5 8 (-176538294099918) true).map Grid.toRows)
private def box36653_15_gram99_right : Option (Grid 11) := box36653_15_gram99_rightRows.map Grid.ofRows
private theorem box36653_15_gram99_right_eq : splitChild? row36653Orientation.signs box36653_15_gram99_run8 0 0 5 8 (-176538294099918) true = box36653_15_gram99_right := by decide +kernel

private def box36653_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram99_left.bind (run row36653Orientation.signs 8 0xa083a361a685a154a0546152548165808150))).map Grid.toRows)
private def box36653_15_gram100_run0 : Option (Grid 11) := box36653_15_gram100_run0Rows.map Grid.ofRows
private theorem box36653_15_gram100_run0_eq : (box36653_15_gram99_left.bind (run row36653Orientation.signs 8 0xa083a361a685a154a0546152548165808150)) = box36653_15_gram100_run0 := by decide +kernel

private def box36653_15_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram100_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_15_gram100_run8 : Option (Grid 11) := box36653_15_gram100_run8Rows.map Grid.ofRows
private theorem box36653_15_gram100_run8_eq : (box36653_15_gram100_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_15_gram100_run8 := by decide +kernel

private theorem box36653_15_gram100_run : box36653_15_gram99_left.bind (run row36653Orientation.signs 9 0xa083a361a685a154a0546152548165808150) = box36653_15_gram100_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a361a685a154a0546152548165808150 box36653_15_gram100_run0_eq (box36653_15_gram100_run8_eq)

def box36653_15_gram100 : Tree 11 := .close 9 0xa083a361a685a154a0546152548165808150
private theorem box36653_15_gram100_checked : box36653_15_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram100_run (by decide +kernel)

private def box36653_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram99_right.bind (run row36653Orientation.signs 8 0xa083a3424380a25040a5a085a054a083a052a342a285))).map Grid.toRows)
private def box36653_15_gram101_run0 : Option (Grid 11) := box36653_15_gram101_run0Rows.map Grid.ofRows
private theorem box36653_15_gram101_run0_eq : (box36653_15_gram99_right.bind (run row36653Orientation.signs 8 0xa083a3424380a25040a5a085a054a083a052a342a285)) = box36653_15_gram101_run0 := by decide +kernel

private def box36653_15_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram101_run0.bind (run row36653Orientation.signs 3 0xa083a3424380))).map Grid.toRows)
private def box36653_15_gram101_run8 : Option (Grid 11) := box36653_15_gram101_run8Rows.map Grid.ofRows
private theorem box36653_15_gram101_run8_eq : (box36653_15_gram101_run0.bind (run row36653Orientation.signs 3 0xa083a3424380)) = box36653_15_gram101_run8 := by decide +kernel

private theorem box36653_15_gram101_run : box36653_15_gram99_right.bind (run row36653Orientation.signs 11 0xa083a3424380a25040a5a085a054a083a052a342a285) = box36653_15_gram101_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa083a3424380a25040a5a085a054a083a052a342a285 box36653_15_gram101_run0_eq (box36653_15_gram101_run8_eq)

def box36653_15_gram101 : Tree 11 := .close 11 0xa083a3424380a25040a5a085a054a083a052a342a285
private theorem box36653_15_gram101_checked : box36653_15_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram101_run (by decide +kernel)

def box36653_15_gram99 : Tree 11 := .split 9 0xa052438042103210a2854081318081508210 5 8 (-176538294099918) box36653_15_gram100 box36653_15_gram101
private theorem box36653_15_gram99_checked : box36653_15_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram95_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram99_run box36653_15_gram99_left_eq box36653_15_gram99_right_eq box36653_15_gram100_checked box36653_15_gram101_checked

def box36653_15_gram95 : Tree 11 := .split 2 0x81502150 0 8 (127423732327198) box36653_15_gram96 box36653_15_gram99
private theorem box36653_15_gram95_checked : box36653_15_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram94_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram95_run box36653_15_gram95_left_eq box36653_15_gram95_right_eq box36653_15_gram96_checked box36653_15_gram99_checked

private def box36653_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram94_right.bind (run row36653Orientation.signs 2 0x81502150))).map Grid.toRows)
private def box36653_15_gram102_run0 : Option (Grid 11) := box36653_15_gram102_run0Rows.map Grid.ofRows
private theorem box36653_15_gram102_run0_eq : (box36653_15_gram94_right.bind (run row36653Orientation.signs 2 0x81502150)) = box36653_15_gram102_run0 := by decide +kernel

private theorem box36653_15_gram102_run : box36653_15_gram94_right.bind (run row36653Orientation.signs 2 0x81502150) = box36653_15_gram102_run0 :=
  box36653_15_gram102_run0_eq

private def box36653_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram102_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram102_left : Option (Grid 11) := box36653_15_gram102_leftRows.map Grid.ofRows
private theorem box36653_15_gram102_left_eq : splitChild? row36653Orientation.signs box36653_15_gram102_run0 0 0 0 8 (127423732327198) false = box36653_15_gram102_left := by decide +kernel

private def box36653_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram102_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram102_right : Option (Grid 11) := box36653_15_gram102_rightRows.map Grid.ofRows
private theorem box36653_15_gram102_right_eq : splitChild? row36653Orientation.signs box36653_15_gram102_run0 0 0 0 8 (127423732327198) true = box36653_15_gram102_right := by decide +kernel

private def box36653_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram102_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210))).map Grid.toRows)
private def box36653_15_gram103_run0 : Option (Grid 11) := box36653_15_gram103_run0Rows.map Grid.ofRows
private theorem box36653_15_gram103_run0_eq : (box36653_15_gram102_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210)) = box36653_15_gram103_run0 := by decide +kernel

private theorem box36653_15_gram103_run : box36653_15_gram102_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210) = box36653_15_gram103_run0 :=
  box36653_15_gram103_run0_eq

private def box36653_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram103_run0 0 0 5 8 (-176538294099918) false).map Grid.toRows)
private def box36653_15_gram103_left : Option (Grid 11) := box36653_15_gram103_leftRows.map Grid.ofRows
private theorem box36653_15_gram103_left_eq : splitChild? row36653Orientation.signs box36653_15_gram103_run0 0 0 5 8 (-176538294099918) false = box36653_15_gram103_left := by decide +kernel

private def box36653_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram103_run0 0 0 5 8 (-176538294099918) true).map Grid.toRows)
private def box36653_15_gram103_right : Option (Grid 11) := box36653_15_gram103_rightRows.map Grid.ofRows
private theorem box36653_15_gram103_right_eq : splitChild? row36653Orientation.signs box36653_15_gram103_run0 0 0 5 8 (-176538294099918) true = box36653_15_gram103_right := by decide +kernel

private def box36653_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram103_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a34243804210a2854085))).map Grid.toRows)
private def box36653_15_gram104_run0 : Option (Grid 11) := box36653_15_gram104_run0Rows.map Grid.ofRows
private theorem box36653_15_gram104_run0_eq : (box36653_15_gram103_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a34243804210a2854085)) = box36653_15_gram104_run0 := by decide +kernel

private def box36653_15_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram104_run0.bind (run row36653Orientation.signs 1 0xa450))).map Grid.toRows)
private def box36653_15_gram104_run8 : Option (Grid 11) := box36653_15_gram104_run8Rows.map Grid.ofRows
private theorem box36653_15_gram104_run8_eq : (box36653_15_gram104_run0.bind (run row36653Orientation.signs 1 0xa450)) = box36653_15_gram104_run8 := by decide +kernel

private theorem box36653_15_gram104_run : box36653_15_gram103_left.bind (run row36653Orientation.signs 9 0xa450541040a5a083a34243804210a2854085) = box36653_15_gram104_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa450541040a5a083a34243804210a2854085 box36653_15_gram104_run0_eq (box36653_15_gram104_run8_eq)

def box36653_15_gram104 : Tree 11 := .close 9 0xa450541040a5a083a34243804210a2854085
private theorem box36653_15_gram104_checked : box36653_15_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram103_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram104_run (by decide +kernel)

private def box36653_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram103_right.bind (run row36653Orientation.signs 8 0xa083a360a083a321a250a120a083a3213260a120a685a0836052a321a12065a8a285a085))).map Grid.toRows)
private def box36653_15_gram105_run0 : Option (Grid 11) := box36653_15_gram105_run0Rows.map Grid.ofRows
private theorem box36653_15_gram105_run0_eq : (box36653_15_gram103_right.bind (run row36653Orientation.signs 8 0xa083a360a083a321a250a120a083a3213260a120a685a0836052a321a12065a8a285a085)) = box36653_15_gram105_run0 := by decide +kernel

private def box36653_15_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram105_run0.bind (run row36653Orientation.signs 8 0xa083a360a083a321a250a120a083a3213260a120))).map Grid.toRows)
private def box36653_15_gram105_run8 : Option (Grid 11) := box36653_15_gram105_run8Rows.map Grid.ofRows
private theorem box36653_15_gram105_run8_eq : (box36653_15_gram105_run0.bind (run row36653Orientation.signs 8 0xa083a360a083a321a250a120a083a3213260a120)) = box36653_15_gram105_run8 := by decide +kernel

private def box36653_15_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram105_run8.bind (run row36653Orientation.signs 2 0xa083a360))).map Grid.toRows)
private def box36653_15_gram105_run16 : Option (Grid 11) := box36653_15_gram105_run16Rows.map Grid.ofRows
private theorem box36653_15_gram105_run16_eq : (box36653_15_gram105_run8.bind (run row36653Orientation.signs 2 0xa083a360)) = box36653_15_gram105_run16 := by decide +kernel

private theorem box36653_15_gram105_run : box36653_15_gram103_right.bind (run row36653Orientation.signs 18 0xa083a360a083a321a250a120a083a3213260a120a685a0836052a321a12065a8a285a085) = box36653_15_gram105_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa083a360a083a321a250a120a083a3213260a120a685a0836052a321a12065a8a285a085 box36653_15_gram105_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa083a360a083a321a250a120a083a3213260a120 box36653_15_gram105_run8_eq (box36653_15_gram105_run16_eq))

def box36653_15_gram105 : Tree 11 := .close 18 0xa083a360a083a321a250a120a083a3213260a120a685a0836052a321a12065a8a285a085
private theorem box36653_15_gram105_checked : box36653_15_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram103_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram105_run (by decide +kernel)

def box36653_15_gram103 : Tree 11 := .split 8 0xa054a0528210a285a083318081508210 5 8 (-176538294099918) box36653_15_gram104 box36653_15_gram105
private theorem box36653_15_gram103_checked : box36653_15_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram102_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram103_run box36653_15_gram103_left_eq box36653_15_gram103_right_eq box36653_15_gram104_checked box36653_15_gram105_checked

private def box36653_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram102_right.bind (run row36653Orientation.signs 8 0xa05243804210a2854085a083605265808210))).map Grid.toRows)
private def box36653_15_gram106_run0 : Option (Grid 11) := box36653_15_gram106_run0Rows.map Grid.ofRows
private theorem box36653_15_gram106_run0_eq : (box36653_15_gram102_right.bind (run row36653Orientation.signs 8 0xa05243804210a2854085a083605265808210)) = box36653_15_gram106_run0 := by decide +kernel

private def box36653_15_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram106_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_15_gram106_run8 : Option (Grid 11) := box36653_15_gram106_run8Rows.map Grid.ofRows
private theorem box36653_15_gram106_run8_eq : (box36653_15_gram106_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_15_gram106_run8 := by decide +kernel

private theorem box36653_15_gram106_run : box36653_15_gram102_right.bind (run row36653Orientation.signs 9 0xa05243804210a2854085a083605265808210) = box36653_15_gram106_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa05243804210a2854085a083605265808210 box36653_15_gram106_run0_eq (box36653_15_gram106_run8_eq)

private def box36653_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram106_run8 0 0 5 8 (-176538294099918) false).map Grid.toRows)
private def box36653_15_gram106_left : Option (Grid 11) := box36653_15_gram106_leftRows.map Grid.ofRows
private theorem box36653_15_gram106_left_eq : splitChild? row36653Orientation.signs box36653_15_gram106_run8 0 0 5 8 (-176538294099918) false = box36653_15_gram106_left := by decide +kernel

private def box36653_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram106_run8 0 0 5 8 (-176538294099918) true).map Grid.toRows)
private def box36653_15_gram106_right : Option (Grid 11) := box36653_15_gram106_rightRows.map Grid.ofRows
private theorem box36653_15_gram106_right_eq : splitChild? row36653Orientation.signs box36653_15_gram106_run8 0 0 5 8 (-176538294099918) true = box36653_15_gram106_right := by decide +kernel

private def box36653_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram106_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a6854085a054605265805480))).map Grid.toRows)
private def box36653_15_gram107_run0 : Option (Grid 11) := box36653_15_gram107_run0Rows.map Grid.ofRows
private theorem box36653_15_gram107_run0_eq : (box36653_15_gram106_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a6854085a054605265805480)) = box36653_15_gram107_run0 := by decide +kernel

private def box36653_15_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram107_run0.bind (run row36653Orientation.signs 2 0xa054a083))).map Grid.toRows)
private def box36653_15_gram107_run8 : Option (Grid 11) := box36653_15_gram107_run8Rows.map Grid.ofRows
private theorem box36653_15_gram107_run8_eq : (box36653_15_gram107_run0.bind (run row36653Orientation.signs 2 0xa054a083)) = box36653_15_gram107_run8 := by decide +kernel

private theorem box36653_15_gram107_run : box36653_15_gram106_left.bind (run row36653Orientation.signs 10 0xa054a083a36054a8a6854085a054605265805480) = box36653_15_gram107_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa054a083a36054a8a6854085a054605265805480 box36653_15_gram107_run0_eq (box36653_15_gram107_run8_eq)

def box36653_15_gram107 : Tree 11 := .close 10 0xa054a083a36054a8a6854085a054605265805480
private theorem box36653_15_gram107_checked : box36653_15_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram106_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram107_run (by decide +kernel)

private def box36653_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram106_right.bind (run row36653Orientation.signs 8 0x6350653053a850a4a0836052a380a360653053a840a5a054a083a052a342a685a285))).map Grid.toRows)
private def box36653_15_gram108_run0 : Option (Grid 11) := box36653_15_gram108_run0Rows.map Grid.ofRows
private theorem box36653_15_gram108_run0_eq : (box36653_15_gram106_right.bind (run row36653Orientation.signs 8 0x6350653053a850a4a0836052a380a360653053a840a5a054a083a052a342a685a285)) = box36653_15_gram108_run0 := by decide +kernel

private def box36653_15_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram108_run0.bind (run row36653Orientation.signs 8 0x6350653053a850a4a0836052a380a3606530))).map Grid.toRows)
private def box36653_15_gram108_run8 : Option (Grid 11) := box36653_15_gram108_run8Rows.map Grid.ofRows
private theorem box36653_15_gram108_run8_eq : (box36653_15_gram108_run0.bind (run row36653Orientation.signs 8 0x6350653053a850a4a0836052a380a3606530)) = box36653_15_gram108_run8 := by decide +kernel

private def box36653_15_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram108_run8.bind (run row36653Orientation.signs 1 0x6350))).map Grid.toRows)
private def box36653_15_gram108_run16 : Option (Grid 11) := box36653_15_gram108_run16Rows.map Grid.ofRows
private theorem box36653_15_gram108_run16_eq : (box36653_15_gram108_run8.bind (run row36653Orientation.signs 1 0x6350)) = box36653_15_gram108_run16 := by decide +kernel

private theorem box36653_15_gram108_run : box36653_15_gram106_right.bind (run row36653Orientation.signs 17 0x6350653053a850a4a0836052a380a360653053a840a5a054a083a052a342a685a285) = box36653_15_gram108_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x6350653053a850a4a0836052a380a360653053a840a5a054a083a052a342a685a285 box36653_15_gram108_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x6350653053a850a4a0836052a380a3606530 box36653_15_gram108_run8_eq (box36653_15_gram108_run16_eq))

def box36653_15_gram108 : Tree 11 := .close 17 0x6350653053a850a4a0836052a380a360653053a840a5a054a083a052a342a685a285
private theorem box36653_15_gram108_checked : box36653_15_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram106_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram108_run (by decide +kernel)

def box36653_15_gram106 : Tree 11 := .split 9 0xa05243804210a2854085a083605265808210 5 8 (-176538294099918) box36653_15_gram107 box36653_15_gram108
private theorem box36653_15_gram106_checked : box36653_15_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram102_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram106_run box36653_15_gram106_left_eq box36653_15_gram106_right_eq box36653_15_gram107_checked box36653_15_gram108_checked

def box36653_15_gram102 : Tree 11 := .split 2 0x81502150 0 8 (127423732327198) box36653_15_gram103 box36653_15_gram106
private theorem box36653_15_gram102_checked : box36653_15_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram94_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram102_run box36653_15_gram102_left_eq box36653_15_gram102_right_eq box36653_15_gram103_checked box36653_15_gram106_checked

def box36653_15_gram94 : Tree 11 := .split 3 0xa15454a882a5 0 5 (78309170554478) box36653_15_gram95 box36653_15_gram102
private theorem box36653_15_gram94_checked : box36653_15_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram93_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram94_run box36653_15_gram94_left_eq box36653_15_gram94_right_eq box36653_15_gram95_checked box36653_15_gram102_checked

private def box36653_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram93_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_15_gram109_run0 : Option (Grid 11) := box36653_15_gram109_run0Rows.map Grid.ofRows
private theorem box36653_15_gram109_run0_eq : (box36653_15_gram93_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_15_gram109_run0 := by decide +kernel

private theorem box36653_15_gram109_run : box36653_15_gram93_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_15_gram109_run0 :=
  box36653_15_gram109_run0_eq

private def box36653_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram109_run0 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram109_left : Option (Grid 11) := box36653_15_gram109_leftRows.map Grid.ofRows
private theorem box36653_15_gram109_left_eq : splitChild? row36653Orientation.signs box36653_15_gram109_run0 0 0 0 5 (78309170554478) false = box36653_15_gram109_left := by decide +kernel

private def box36653_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram109_run0 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram109_right : Option (Grid 11) := box36653_15_gram109_rightRows.map Grid.ofRows
private theorem box36653_15_gram109_right_eq : splitChild? row36653Orientation.signs box36653_15_gram109_run0 0 0 0 5 (78309170554478) true = box36653_15_gram109_right := by decide +kernel

private theorem box36653_15_gram110_run : box36653_15_gram109_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram109_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram109_left

private def box36653_15_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram109_left 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram110_left : Option (Grid 11) := box36653_15_gram110_leftRows.map Grid.ofRows
private theorem box36653_15_gram110_left_eq : splitChild? row36653Orientation.signs box36653_15_gram109_left 0 0 0 8 (127423732327198) false = box36653_15_gram110_left := by decide +kernel

private def box36653_15_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram109_left 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram110_right : Option (Grid 11) := box36653_15_gram110_rightRows.map Grid.ofRows
private theorem box36653_15_gram110_right_eq : splitChild? row36653Orientation.signs box36653_15_gram109_left 0 0 0 8 (127423732327198) true = box36653_15_gram110_right := by decide +kernel

private def box36653_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram110_left.bind (run row36653Orientation.signs 4 0xa052a285a0838250))).map Grid.toRows)
private def box36653_15_gram111_run0 : Option (Grid 11) := box36653_15_gram111_run0Rows.map Grid.ofRows
private theorem box36653_15_gram111_run0_eq : (box36653_15_gram110_left.bind (run row36653Orientation.signs 4 0xa052a285a0838250)) = box36653_15_gram111_run0 := by decide +kernel

private theorem box36653_15_gram111_run : box36653_15_gram110_left.bind (run row36653Orientation.signs 4 0xa052a285a0838250) = box36653_15_gram111_run0 :=
  box36653_15_gram111_run0_eq

private def box36653_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram111_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram111_left : Option (Grid 11) := box36653_15_gram111_leftRows.map Grid.ofRows
private theorem box36653_15_gram111_left_eq : splitChild? row36653Orientation.signs box36653_15_gram111_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram111_left := by decide +kernel

private def box36653_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram111_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram111_right : Option (Grid 11) := box36653_15_gram111_rightRows.map Grid.ofRows
private theorem box36653_15_gram111_right_eq : splitChild? row36653Orientation.signs box36653_15_gram111_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram111_right := by decide +kernel

private def box36653_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram111_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_15_gram112_run0 : Option (Grid 11) := box36653_15_gram112_run0Rows.map Grid.ofRows
private theorem box36653_15_gram112_run0_eq : (box36653_15_gram111_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_15_gram112_run0 := by decide +kernel

private theorem box36653_15_gram112_run : box36653_15_gram111_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_15_gram112_run0 :=
  box36653_15_gram112_run0_eq

def box36653_15_gram112 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_15_gram112_checked : box36653_15_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram111_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram112_run (by decide +kernel)

private def box36653_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram111_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_15_gram113_run0 : Option (Grid 11) := box36653_15_gram113_run0Rows.map Grid.ofRows
private theorem box36653_15_gram113_run0_eq : (box36653_15_gram111_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_15_gram113_run0 := by decide +kernel

private theorem box36653_15_gram113_run : box36653_15_gram111_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_15_gram113_run0 :=
  box36653_15_gram113_run0_eq

def box36653_15_gram113 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_15_gram113_checked : box36653_15_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram111_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram113_run (by decide +kernel)

def box36653_15_gram111 : Tree 11 := .split 4 0xa052a285a0838250 5 8 (-127423732327198) box36653_15_gram112 box36653_15_gram113
private theorem box36653_15_gram111_checked : box36653_15_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram110_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram111_run box36653_15_gram111_left_eq box36653_15_gram111_right_eq box36653_15_gram112_checked box36653_15_gram113_checked

private def box36653_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram110_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_15_gram114_run0 : Option (Grid 11) := box36653_15_gram114_run0Rows.map Grid.ofRows
private theorem box36653_15_gram114_run0_eq : (box36653_15_gram110_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_15_gram114_run0 := by decide +kernel

private theorem box36653_15_gram114_run : box36653_15_gram110_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_15_gram114_run0 :=
  box36653_15_gram114_run0_eq

private def box36653_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram114_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram114_left : Option (Grid 11) := box36653_15_gram114_leftRows.map Grid.ofRows
private theorem box36653_15_gram114_left_eq : splitChild? row36653Orientation.signs box36653_15_gram114_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram114_left := by decide +kernel

private def box36653_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram114_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram114_right : Option (Grid 11) := box36653_15_gram114_rightRows.map Grid.ofRows
private theorem box36653_15_gram114_right_eq : splitChild? row36653Orientation.signs box36653_15_gram114_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram114_right := by decide +kernel

private def box36653_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram114_left.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_15_gram115_run0 : Option (Grid 11) := box36653_15_gram115_run0Rows.map Grid.ofRows
private theorem box36653_15_gram115_run0_eq : (box36653_15_gram114_left.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150)) = box36653_15_gram115_run0 := by decide +kernel

private def box36653_15_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram115_run0.bind (run row36653Orientation.signs 2 0xa083a350))).map Grid.toRows)
private def box36653_15_gram115_run8 : Option (Grid 11) := box36653_15_gram115_run8Rows.map Grid.ofRows
private theorem box36653_15_gram115_run8_eq : (box36653_15_gram115_run0.bind (run row36653Orientation.signs 2 0xa083a350)) = box36653_15_gram115_run8 := by decide +kernel

private theorem box36653_15_gram115_run : box36653_15_gram114_left.bind (run row36653Orientation.signs 10 0xa083a350a085a05253805310a285318082508150) = box36653_15_gram115_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a350a085a05253805310a285318082508150 box36653_15_gram115_run0_eq (box36653_15_gram115_run8_eq)

def box36653_15_gram115 : Tree 11 := .close 10 0xa083a350a085a05253805310a285318082508150
private theorem box36653_15_gram115_checked : box36653_15_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram114_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram115_run (by decide +kernel)

private def box36653_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram114_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_15_gram116_run0 : Option (Grid 11) := box36653_15_gram116_run0Rows.map Grid.ofRows
private theorem box36653_15_gram116_run0_eq : (box36653_15_gram114_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_15_gram116_run0 := by decide +kernel

private theorem box36653_15_gram116_run : box36653_15_gram114_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_15_gram116_run0 :=
  box36653_15_gram116_run0_eq

def box36653_15_gram116 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_15_gram116_checked : box36653_15_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram114_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram116_run (by decide +kernel)

def box36653_15_gram114 : Tree 11 := .split 3 0x531031808150 5 8 (-127423732327198) box36653_15_gram115 box36653_15_gram116
private theorem box36653_15_gram114_checked : box36653_15_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram110_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram114_run box36653_15_gram114_left_eq box36653_15_gram114_right_eq box36653_15_gram115_checked box36653_15_gram116_checked

def box36653_15_gram110 : Tree 11 := .split 0 0x0 0 8 (127423732327198) box36653_15_gram111 box36653_15_gram114
private theorem box36653_15_gram110_checked : box36653_15_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram109_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram110_run box36653_15_gram110_left_eq box36653_15_gram110_right_eq box36653_15_gram111_checked box36653_15_gram114_checked

private def box36653_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram109_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram117_run0 : Option (Grid 11) := box36653_15_gram117_run0Rows.map Grid.ofRows
private theorem box36653_15_gram117_run0_eq : (box36653_15_gram109_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram117_run0 := by decide +kernel

private theorem box36653_15_gram117_run : box36653_15_gram109_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram117_run0 :=
  box36653_15_gram117_run0_eq

private def box36653_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram117_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram117_left : Option (Grid 11) := box36653_15_gram117_leftRows.map Grid.ofRows
private theorem box36653_15_gram117_left_eq : splitChild? row36653Orientation.signs box36653_15_gram117_run0 0 0 0 8 (127423732327198) false = box36653_15_gram117_left := by decide +kernel

private def box36653_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram117_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram117_right : Option (Grid 11) := box36653_15_gram117_rightRows.map Grid.ofRows
private theorem box36653_15_gram117_right_eq : splitChild? row36653Orientation.signs box36653_15_gram117_run0 0 0 0 8 (127423732327198) true = box36653_15_gram117_right := by decide +kernel

private def box36653_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram117_left.bind (run row36653Orientation.signs 5 0x5310a083318081508210))).map Grid.toRows)
private def box36653_15_gram118_run0 : Option (Grid 11) := box36653_15_gram118_run0Rows.map Grid.ofRows
private theorem box36653_15_gram118_run0_eq : (box36653_15_gram117_left.bind (run row36653Orientation.signs 5 0x5310a083318081508210)) = box36653_15_gram118_run0 := by decide +kernel

private theorem box36653_15_gram118_run : box36653_15_gram117_left.bind (run row36653Orientation.signs 5 0x5310a083318081508210) = box36653_15_gram118_run0 :=
  box36653_15_gram118_run0_eq

private def box36653_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram118_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram118_left : Option (Grid 11) := box36653_15_gram118_leftRows.map Grid.ofRows
private theorem box36653_15_gram118_left_eq : splitChild? row36653Orientation.signs box36653_15_gram118_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram118_left := by decide +kernel

private def box36653_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram118_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram118_right : Option (Grid 11) := box36653_15_gram118_rightRows.map Grid.ofRows
private theorem box36653_15_gram118_right_eq : splitChild? row36653Orientation.signs box36653_15_gram118_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram118_right := by decide +kernel

private def box36653_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram118_left.bind (run row36653Orientation.signs 5 0xa285a085a0528210a285))).map Grid.toRows)
private def box36653_15_gram119_run0 : Option (Grid 11) := box36653_15_gram119_run0Rows.map Grid.ofRows
private theorem box36653_15_gram119_run0_eq : (box36653_15_gram118_left.bind (run row36653Orientation.signs 5 0xa285a085a0528210a285)) = box36653_15_gram119_run0 := by decide +kernel

private theorem box36653_15_gram119_run : box36653_15_gram118_left.bind (run row36653Orientation.signs 5 0xa285a085a0528210a285) = box36653_15_gram119_run0 :=
  box36653_15_gram119_run0_eq

private def box36653_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram119_run0 0 0 0 5 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram119_left : Option (Grid 11) := box36653_15_gram119_leftRows.map Grid.ofRows
private theorem box36653_15_gram119_left_eq : splitChild? row36653Orientation.signs box36653_15_gram119_run0 0 0 0 5 (90587810997658) false = box36653_15_gram119_left := by decide +kernel

private def box36653_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram119_run0 0 0 0 5 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram119_right : Option (Grid 11) := box36653_15_gram119_rightRows.map Grid.ofRows
private theorem box36653_15_gram119_right_eq : splitChild? row36653Orientation.signs box36653_15_gram119_run0 0 0 0 5 (90587810997658) true = box36653_15_gram119_right := by decide +kernel

private def box36653_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram119_left.bind (run row36653Orientation.signs 7 0xa085a083a321a180318081502150))).map Grid.toRows)
private def box36653_15_gram120_run0 : Option (Grid 11) := box36653_15_gram120_run0Rows.map Grid.ofRows
private theorem box36653_15_gram120_run0_eq : (box36653_15_gram119_left.bind (run row36653Orientation.signs 7 0xa085a083a321a180318081502150)) = box36653_15_gram120_run0 := by decide +kernel

private theorem box36653_15_gram120_run : box36653_15_gram119_left.bind (run row36653Orientation.signs 7 0xa085a083a321a180318081502150) = box36653_15_gram120_run0 :=
  box36653_15_gram120_run0_eq

def box36653_15_gram120 : Tree 11 := .close 7 0xa085a083a321a180318081502150
private theorem box36653_15_gram120_checked : box36653_15_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram119_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram120_run (by decide +kernel)

private def box36653_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram119_right.bind (run row36653Orientation.signs 7 0xa085a083a321a180318081502150))).map Grid.toRows)
private def box36653_15_gram121_run0 : Option (Grid 11) := box36653_15_gram121_run0Rows.map Grid.ofRows
private theorem box36653_15_gram121_run0_eq : (box36653_15_gram119_right.bind (run row36653Orientation.signs 7 0xa085a083a321a180318081502150)) = box36653_15_gram121_run0 := by decide +kernel

private theorem box36653_15_gram121_run : box36653_15_gram119_right.bind (run row36653Orientation.signs 7 0xa085a083a321a180318081502150) = box36653_15_gram121_run0 :=
  box36653_15_gram121_run0_eq

def box36653_15_gram121 : Tree 11 := .close 7 0xa085a083a321a180318081502150
private theorem box36653_15_gram121_checked : box36653_15_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram119_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram121_run (by decide +kernel)

def box36653_15_gram119 : Tree 11 := .split 5 0xa285a085a0528210a285 0 5 (90587810997658) box36653_15_gram120 box36653_15_gram121
private theorem box36653_15_gram119_checked : box36653_15_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram118_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram119_run box36653_15_gram119_left_eq box36653_15_gram119_right_eq box36653_15_gram120_checked box36653_15_gram121_checked

private def box36653_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram118_right.bind (run row36653Orientation.signs 6 0xa083a350a085a052a2855380))).map Grid.toRows)
private def box36653_15_gram122_run0 : Option (Grid 11) := box36653_15_gram122_run0Rows.map Grid.ofRows
private theorem box36653_15_gram122_run0_eq : (box36653_15_gram118_right.bind (run row36653Orientation.signs 6 0xa083a350a085a052a2855380)) = box36653_15_gram122_run0 := by decide +kernel

private theorem box36653_15_gram122_run : box36653_15_gram118_right.bind (run row36653Orientation.signs 6 0xa083a350a085a052a2855380) = box36653_15_gram122_run0 :=
  box36653_15_gram122_run0_eq

def box36653_15_gram122 : Tree 11 := .close 6 0xa083a350a085a052a2855380
private theorem box36653_15_gram122_checked : box36653_15_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram118_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram122_run (by decide +kernel)

def box36653_15_gram118 : Tree 11 := .split 5 0x5310a083318081508210 5 8 (-127423732327198) box36653_15_gram119 box36653_15_gram122
private theorem box36653_15_gram118_checked : box36653_15_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram117_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram118_run box36653_15_gram118_left_eq box36653_15_gram118_right_eq box36653_15_gram119_checked box36653_15_gram122_checked

private def box36653_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram117_right.bind (run row36653Orientation.signs 1 0x8210))).map Grid.toRows)
private def box36653_15_gram123_run0 : Option (Grid 11) := box36653_15_gram123_run0Rows.map Grid.ofRows
private theorem box36653_15_gram123_run0_eq : (box36653_15_gram117_right.bind (run row36653Orientation.signs 1 0x8210)) = box36653_15_gram123_run0 := by decide +kernel

private theorem box36653_15_gram123_run : box36653_15_gram117_right.bind (run row36653Orientation.signs 1 0x8210) = box36653_15_gram123_run0 :=
  box36653_15_gram123_run0_eq

private def box36653_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram123_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram123_left : Option (Grid 11) := box36653_15_gram123_leftRows.map Grid.ofRows
private theorem box36653_15_gram123_left_eq : splitChild? row36653Orientation.signs box36653_15_gram123_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram123_left := by decide +kernel

private def box36653_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram123_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram123_right : Option (Grid 11) := box36653_15_gram123_rightRows.map Grid.ofRows
private theorem box36653_15_gram123_right_eq : splitChild? row36653Orientation.signs box36653_15_gram123_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram123_right := by decide +kernel

private def box36653_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram123_left.bind (run row36653Orientation.signs 6 0x60525310a285658231808150))).map Grid.toRows)
private def box36653_15_gram124_run0 : Option (Grid 11) := box36653_15_gram124_run0Rows.map Grid.ofRows
private theorem box36653_15_gram124_run0_eq : (box36653_15_gram123_left.bind (run row36653Orientation.signs 6 0x60525310a285658231808150)) = box36653_15_gram124_run0 := by decide +kernel

private theorem box36653_15_gram124_run : box36653_15_gram123_left.bind (run row36653Orientation.signs 6 0x60525310a285658231808150) = box36653_15_gram124_run0 :=
  box36653_15_gram124_run0_eq

private def box36653_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram124_run0 0 0 0 5 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram124_left : Option (Grid 11) := box36653_15_gram124_leftRows.map Grid.ofRows
private theorem box36653_15_gram124_left_eq : splitChild? row36653Orientation.signs box36653_15_gram124_run0 0 0 0 5 (90587810997658) false = box36653_15_gram124_left := by decide +kernel

private def box36653_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram124_run0 0 0 0 5 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram124_right : Option (Grid 11) := box36653_15_gram124_rightRows.map Grid.ofRows
private theorem box36653_15_gram124_right_eq : splitChild? row36653Orientation.signs box36653_15_gram124_run0 0 0 0 5 (90587810997658) true = box36653_15_gram124_right := by decide +kernel

private def box36653_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram124_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052538053605310))).map Grid.toRows)
private def box36653_15_gram125_run0 : Option (Grid 11) := box36653_15_gram125_run0Rows.map Grid.ofRows
private theorem box36653_15_gram125_run0_eq : (box36653_15_gram124_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052538053605310)) = box36653_15_gram125_run0 := by decide +kernel

private theorem box36653_15_gram125_run : box36653_15_gram124_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052538053605310) = box36653_15_gram125_run0 :=
  box36653_15_gram125_run0_eq

def box36653_15_gram125 : Tree 11 := .close 8 0x80a5a083a350a085a052538053605310
private theorem box36653_15_gram125_checked : box36653_15_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram124_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram125_run (by decide +kernel)

private def box36653_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram124_right.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a351a3213150a12053a8a083a321a120a083a34232604286a152a05260525380536064a8a685a28565824380821042104085605240516580318081502150))).map Grid.toRows)
private def box36653_15_gram126_run0 : Option (Grid 11) := box36653_15_gram126_run0Rows.map Grid.ofRows
private theorem box36653_15_gram126_run0_eq : (box36653_15_gram124_right.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a351a3213150a12053a8a083a321a120a083a34232604286a152a05260525380536064a8a685a28565824380821042104085605240516580318081502150)) = box36653_15_gram126_run0 := by decide +kernel

private def box36653_15_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram126_run0.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a351a3213150a12053a8a083a321a120a083a34232604286a152a05260525380536064a8a685a285658243808210))).map Grid.toRows)
private def box36653_15_gram126_run8 : Option (Grid 11) := box36653_15_gram126_run8Rows.map Grid.ofRows
private theorem box36653_15_gram126_run8_eq : (box36653_15_gram126_run0.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a351a3213150a12053a8a083a321a120a083a34232604286a152a05260525380536064a8a685a285658243808210)) = box36653_15_gram126_run8 := by decide +kernel

private def box36653_15_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram126_run8.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a351a3213150a12053a8a083a321a120a083a34232604286a152a0526052))).map Grid.toRows)
private def box36653_15_gram126_run16 : Option (Grid 11) := box36653_15_gram126_run16Rows.map Grid.ofRows
private theorem box36653_15_gram126_run16_eq : (box36653_15_gram126_run8.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a351a3213150a12053a8a083a321a120a083a34232604286a152a0526052)) = box36653_15_gram126_run16 := by decide +kernel

private def box36653_15_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram126_run16.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a351a3213150a12053a8a083a321))).map Grid.toRows)
private def box36653_15_gram126_run24 : Option (Grid 11) := box36653_15_gram126_run24Rows.map Grid.ofRows
private theorem box36653_15_gram126_run24_eq : (box36653_15_gram126_run16.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a351a3213150a12053a8a083a321)) = box36653_15_gram126_run24 := by decide +kernel

private def box36653_15_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram126_run24.bind (run row36653Orientation.signs 3 0x50a880a5a085))).map Grid.toRows)
private def box36653_15_gram126_run32 : Option (Grid 11) := box36653_15_gram126_run32Rows.map Grid.ofRows
private theorem box36653_15_gram126_run32_eq : (box36653_15_gram126_run24.bind (run row36653Orientation.signs 3 0x50a880a5a085)) = box36653_15_gram126_run32 := by decide +kernel

private theorem box36653_15_gram126_run : box36653_15_gram124_right.bind (run row36653Orientation.signs 35 0x50a880a5a085a083a351a3213150a12053a8a083a321a120a083a34232604286a152a05260525380536064a8a685a28565824380821042104085605240516580318081502150) = box36653_15_gram126_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x50a880a5a085a083a351a3213150a12053a8a083a321a120a083a34232604286a152a05260525380536064a8a685a28565824380821042104085605240516580318081502150 box36653_15_gram126_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x50a880a5a085a083a351a3213150a12053a8a083a321a120a083a34232604286a152a05260525380536064a8a685a285658243808210 box36653_15_gram126_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x50a880a5a085a083a351a3213150a12053a8a083a321a120a083a34232604286a152a0526052 box36653_15_gram126_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x50a880a5a085a083a351a3213150a12053a8a083a321 box36653_15_gram126_run24_eq (box36653_15_gram126_run32_eq))))

def box36653_15_gram126 : Tree 11 := .close 35 0x50a880a5a085a083a351a3213150a12053a8a083a321a120a083a34232604286a152a05260525380536064a8a685a28565824380821042104085605240516580318081502150
private theorem box36653_15_gram126_checked : box36653_15_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram124_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram126_run (by decide +kernel)

def box36653_15_gram124 : Tree 11 := .split 6 0x60525310a285658231808150 0 5 (90587810997658) box36653_15_gram125 box36653_15_gram126
private theorem box36653_15_gram124_checked : box36653_15_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram123_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram124_run box36653_15_gram124_left_eq box36653_15_gram124_right_eq box36653_15_gram125_checked box36653_15_gram126_checked

private def box36653_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram123_right.bind (run row36653Orientation.signs 8 0xa083a350a085a052a28582108150215050835380531053a831808150))).map Grid.toRows)
private def box36653_15_gram127_run0 : Option (Grid 11) := box36653_15_gram127_run0Rows.map Grid.ofRows
private theorem box36653_15_gram127_run0_eq : (box36653_15_gram123_right.bind (run row36653Orientation.signs 8 0xa083a350a085a052a28582108150215050835380531053a831808150)) = box36653_15_gram127_run0 := by decide +kernel

private def box36653_15_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram127_run0.bind (run row36653Orientation.signs 6 0xa083a350a085a052a2858210))).map Grid.toRows)
private def box36653_15_gram127_run8 : Option (Grid 11) := box36653_15_gram127_run8Rows.map Grid.ofRows
private theorem box36653_15_gram127_run8_eq : (box36653_15_gram127_run0.bind (run row36653Orientation.signs 6 0xa083a350a085a052a2858210)) = box36653_15_gram127_run8 := by decide +kernel

private theorem box36653_15_gram127_run : box36653_15_gram123_right.bind (run row36653Orientation.signs 14 0xa083a350a085a052a28582108150215050835380531053a831808150) = box36653_15_gram127_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa083a350a085a052a28582108150215050835380531053a831808150 box36653_15_gram127_run0_eq (box36653_15_gram127_run8_eq)

def box36653_15_gram127 : Tree 11 := .close 14 0xa083a350a085a052a28582108150215050835380531053a831808150
private theorem box36653_15_gram127_checked : box36653_15_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram123_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram127_run (by decide +kernel)

def box36653_15_gram123 : Tree 11 := .split 1 0x8210 5 8 (-127423732327198) box36653_15_gram124 box36653_15_gram127
private theorem box36653_15_gram123_checked : box36653_15_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram117_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram123_run box36653_15_gram123_left_eq box36653_15_gram123_right_eq box36653_15_gram124_checked box36653_15_gram127_checked

def box36653_15_gram117 : Tree 11 := .split 1 0x2150 0 8 (127423732327198) box36653_15_gram118 box36653_15_gram123
private theorem box36653_15_gram117_checked : box36653_15_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram109_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram117_run box36653_15_gram117_left_eq box36653_15_gram117_right_eq box36653_15_gram118_checked box36653_15_gram123_checked

def box36653_15_gram109 : Tree 11 := .split 1 0x53a8 0 5 (78309170554478) box36653_15_gram110 box36653_15_gram117
private theorem box36653_15_gram109_checked : box36653_15_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram109_run box36653_15_gram109_left_eq box36653_15_gram109_right_eq box36653_15_gram110_checked box36653_15_gram117_checked

def box36653_15_gram93 : Tree 11 := .split 0 0x0 5 8 (-151981013213558) box36653_15_gram94 box36653_15_gram109
private theorem box36653_15_gram93_checked : box36653_15_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram92_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram93_run box36653_15_gram93_left_eq box36653_15_gram93_right_eq box36653_15_gram94_checked box36653_15_gram109_checked

private def box36653_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram92_right.bind (run row36653Orientation.signs 4 0x6083408381308210))).map Grid.toRows)
private def box36653_15_gram128_run0 : Option (Grid 11) := box36653_15_gram128_run0Rows.map Grid.ofRows
private theorem box36653_15_gram128_run0_eq : (box36653_15_gram92_right.bind (run row36653Orientation.signs 4 0x6083408381308210)) = box36653_15_gram128_run0 := by decide +kernel

private theorem box36653_15_gram128_run : box36653_15_gram92_right.bind (run row36653Orientation.signs 4 0x6083408381308210) = box36653_15_gram128_run0 :=
  box36653_15_gram128_run0_eq

private def box36653_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram128_run0 0 0 5 8 (-151981013213558) false).map Grid.toRows)
private def box36653_15_gram128_left : Option (Grid 11) := box36653_15_gram128_leftRows.map Grid.ofRows
private theorem box36653_15_gram128_left_eq : splitChild? row36653Orientation.signs box36653_15_gram128_run0 0 0 5 8 (-151981013213558) false = box36653_15_gram128_left := by decide +kernel

private def box36653_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram128_run0 0 0 5 8 (-151981013213558) true).map Grid.toRows)
private def box36653_15_gram128_right : Option (Grid 11) := box36653_15_gram128_rightRows.map Grid.ofRows
private theorem box36653_15_gram128_right_eq : splitChild? row36653Orientation.signs box36653_15_gram128_run0 0 0 5 8 (-151981013213558) true = box36653_15_gram128_right := by decide +kernel

private def box36653_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram128_left.bind (run row36653Orientation.signs 8 0xa285a15443803180326054a882a581a5a68540856580))).map Grid.toRows)
private def box36653_15_gram129_run0 : Option (Grid 11) := box36653_15_gram129_run0Rows.map Grid.ofRows
private theorem box36653_15_gram129_run0_eq : (box36653_15_gram128_left.bind (run row36653Orientation.signs 8 0xa285a15443803180326054a882a581a5a68540856580)) = box36653_15_gram129_run0 := by decide +kernel

private def box36653_15_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram129_run0.bind (run row36653Orientation.signs 3 0xa285a1544380))).map Grid.toRows)
private def box36653_15_gram129_run8 : Option (Grid 11) := box36653_15_gram129_run8Rows.map Grid.ofRows
private theorem box36653_15_gram129_run8_eq : (box36653_15_gram129_run0.bind (run row36653Orientation.signs 3 0xa285a1544380)) = box36653_15_gram129_run8 := by decide +kernel

private theorem box36653_15_gram129_run : box36653_15_gram128_left.bind (run row36653Orientation.signs 11 0xa285a15443803180326054a882a581a5a68540856580) = box36653_15_gram129_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa285a15443803180326054a882a581a5a68540856580 box36653_15_gram129_run0_eq (box36653_15_gram129_run8_eq)

private def box36653_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram129_run8 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram129_left : Option (Grid 11) := box36653_15_gram129_leftRows.map Grid.ofRows
private theorem box36653_15_gram129_left_eq : splitChild? row36653Orientation.signs box36653_15_gram129_run8 0 0 0 5 (78309170554478) false = box36653_15_gram129_left := by decide +kernel

private def box36653_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram129_run8 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram129_right : Option (Grid 11) := box36653_15_gram129_rightRows.map Grid.ofRows
private theorem box36653_15_gram129_right_eq : splitChild? row36653Orientation.signs box36653_15_gram129_run8 0 0 0 5 (78309170554478) true = box36653_15_gram129_right := by decide +kernel

private def box36653_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram129_left.bind (run row36653Orientation.signs 8 0x53a8a342a28582104210a054a05221505310))).map Grid.toRows)
private def box36653_15_gram130_run0 : Option (Grid 11) := box36653_15_gram130_run0Rows.map Grid.ofRows
private theorem box36653_15_gram130_run0_eq : (box36653_15_gram129_left.bind (run row36653Orientation.signs 8 0x53a8a342a28582104210a054a05221505310)) = box36653_15_gram130_run0 := by decide +kernel

private def box36653_15_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram130_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_15_gram130_run8 : Option (Grid 11) := box36653_15_gram130_run8Rows.map Grid.ofRows
private theorem box36653_15_gram130_run8_eq : (box36653_15_gram130_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_15_gram130_run8 := by decide +kernel

private theorem box36653_15_gram130_run : box36653_15_gram129_left.bind (run row36653Orientation.signs 9 0x53a8a342a28582104210a054a05221505310) = box36653_15_gram130_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a342a28582104210a054a05221505310 box36653_15_gram130_run0_eq (box36653_15_gram130_run8_eq)

private def box36653_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram130_run8 0 0 0 8 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram130_left : Option (Grid 11) := box36653_15_gram130_leftRows.map Grid.ofRows
private theorem box36653_15_gram130_left_eq : splitChild? row36653Orientation.signs box36653_15_gram130_run8 0 0 0 8 (176538294099918) false = box36653_15_gram130_left := by decide +kernel

private def box36653_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram130_run8 0 0 0 8 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram130_right : Option (Grid 11) := box36653_15_gram130_rightRows.map Grid.ofRows
private theorem box36653_15_gram130_right_eq : splitChild? row36653Orientation.signs box36653_15_gram130_run8 0 0 0 8 (176538294099918) true = box36653_15_gram130_right := by decide +kernel

private def box36653_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram130_left.bind (run row36653Orientation.signs 8 0xa45354a05360a4504350541053a860a840a5a083a3424380))).map Grid.toRows)
private def box36653_15_gram131_run0 : Option (Grid 11) := box36653_15_gram131_run0Rows.map Grid.ofRows
private theorem box36653_15_gram131_run0_eq : (box36653_15_gram130_left.bind (run row36653Orientation.signs 8 0xa45354a05360a4504350541053a860a840a5a083a3424380)) = box36653_15_gram131_run0 := by decide +kernel

private def box36653_15_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram131_run0.bind (run row36653Orientation.signs 4 0xa45354a05360a450))).map Grid.toRows)
private def box36653_15_gram131_run8 : Option (Grid 11) := box36653_15_gram131_run8Rows.map Grid.ofRows
private theorem box36653_15_gram131_run8_eq : (box36653_15_gram131_run0.bind (run row36653Orientation.signs 4 0xa45354a05360a450)) = box36653_15_gram131_run8 := by decide +kernel

private theorem box36653_15_gram131_run : box36653_15_gram130_left.bind (run row36653Orientation.signs 12 0xa45354a05360a4504350541053a860a840a5a083a3424380) = box36653_15_gram131_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa45354a05360a4504350541053a860a840a5a083a3424380 box36653_15_gram131_run0_eq (box36653_15_gram131_run8_eq)

def box36653_15_gram131 : Tree 11 := .close 12 0xa45354a05360a4504350541053a860a840a5a083a3424380
private theorem box36653_15_gram131_checked : box36653_15_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram130_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram131_run (by decide +kernel)

private def box36653_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram130_right.bind (run row36653Orientation.signs 8 0x6350653053a8a354a342548153814381318081508130))).map Grid.toRows)
private def box36653_15_gram132_run0 : Option (Grid 11) := box36653_15_gram132_run0Rows.map Grid.ofRows
private theorem box36653_15_gram132_run0_eq : (box36653_15_gram130_right.bind (run row36653Orientation.signs 8 0x6350653053a8a354a342548153814381318081508130)) = box36653_15_gram132_run0 := by decide +kernel

private def box36653_15_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram132_run0.bind (run row36653Orientation.signs 3 0x6350653053a8))).map Grid.toRows)
private def box36653_15_gram132_run8 : Option (Grid 11) := box36653_15_gram132_run8Rows.map Grid.ofRows
private theorem box36653_15_gram132_run8_eq : (box36653_15_gram132_run0.bind (run row36653Orientation.signs 3 0x6350653053a8)) = box36653_15_gram132_run8 := by decide +kernel

private theorem box36653_15_gram132_run : box36653_15_gram130_right.bind (run row36653Orientation.signs 11 0x6350653053a8a354a342548153814381318081508130) = box36653_15_gram132_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x6350653053a8a354a342548153814381318081508130 box36653_15_gram132_run0_eq (box36653_15_gram132_run8_eq)

def box36653_15_gram132 : Tree 11 := .close 11 0x6350653053a8a354a342548153814381318081508130
private theorem box36653_15_gram132_checked : box36653_15_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram130_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram132_run (by decide +kernel)

def box36653_15_gram130 : Tree 11 := .split 9 0x53a8a342a28582104210a054a05221505310 0 8 (176538294099918) box36653_15_gram131 box36653_15_gram132
private theorem box36653_15_gram130_checked : box36653_15_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram129_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram130_run box36653_15_gram130_left_eq box36653_15_gram130_right_eq box36653_15_gram131_checked box36653_15_gram132_checked

private def box36653_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram129_right.bind (run row36653Orientation.signs 8 0x813081a531a5a163a653615253603160a65063506150653053a8a083a360a154a054a083a361536031605410a086a68540856152605265802150))).map Grid.toRows)
private def box36653_15_gram133_run0 : Option (Grid 11) := box36653_15_gram133_run0Rows.map Grid.ofRows
private theorem box36653_15_gram133_run0_eq : (box36653_15_gram129_right.bind (run row36653Orientation.signs 8 0x813081a531a5a163a653615253603160a65063506150653053a8a083a360a154a054a083a361536031605410a086a68540856152605265802150)) = box36653_15_gram133_run0 := by decide +kernel

private def box36653_15_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram133_run0.bind (run row36653Orientation.signs 8 0x813081a531a5a163a653615253603160a65063506150653053a8a083a360a154a054a083a36153603160))).map Grid.toRows)
private def box36653_15_gram133_run8 : Option (Grid 11) := box36653_15_gram133_run8Rows.map Grid.ofRows
private theorem box36653_15_gram133_run8_eq : (box36653_15_gram133_run0.bind (run row36653Orientation.signs 8 0x813081a531a5a163a653615253603160a65063506150653053a8a083a360a154a054a083a36153603160)) = box36653_15_gram133_run8 := by decide +kernel

private def box36653_15_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram133_run8.bind (run row36653Orientation.signs 8 0x813081a531a5a163a653615253603160a65063506150653053a8))).map Grid.toRows)
private def box36653_15_gram133_run16 : Option (Grid 11) := box36653_15_gram133_run16Rows.map Grid.ofRows
private theorem box36653_15_gram133_run16_eq : (box36653_15_gram133_run8.bind (run row36653Orientation.signs 8 0x813081a531a5a163a653615253603160a65063506150653053a8)) = box36653_15_gram133_run16 := by decide +kernel

private def box36653_15_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram133_run16.bind (run row36653Orientation.signs 5 0x813081a531a5a163a653))).map Grid.toRows)
private def box36653_15_gram133_run24 : Option (Grid 11) := box36653_15_gram133_run24Rows.map Grid.ofRows
private theorem box36653_15_gram133_run24_eq : (box36653_15_gram133_run16.bind (run row36653Orientation.signs 5 0x813081a531a5a163a653)) = box36653_15_gram133_run24 := by decide +kernel

private theorem box36653_15_gram133_run : box36653_15_gram129_right.bind (run row36653Orientation.signs 29 0x813081a531a5a163a653615253603160a65063506150653053a8a083a360a154a054a083a361536031605410a086a68540856152605265802150) = box36653_15_gram133_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x813081a531a5a163a653615253603160a65063506150653053a8a083a360a154a054a083a361536031605410a086a68540856152605265802150 box36653_15_gram133_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x813081a531a5a163a653615253603160a65063506150653053a8a083a360a154a054a083a36153603160 box36653_15_gram133_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x813081a531a5a163a653615253603160a65063506150653053a8 box36653_15_gram133_run16_eq (box36653_15_gram133_run24_eq)))

def box36653_15_gram133 : Tree 11 := .close 29 0x813081a531a5a163a653615253603160a65063506150653053a8a083a360a154a054a083a361536031605410a086a68540856152605265802150
private theorem box36653_15_gram133_checked : box36653_15_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram129_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram133_run (by decide +kernel)

def box36653_15_gram129 : Tree 11 := .split 11 0xa285a15443803180326054a882a581a5a68540856580 0 5 (78309170554478) box36653_15_gram130 box36653_15_gram133
private theorem box36653_15_gram129_checked : box36653_15_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram128_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram129_run box36653_15_gram129_left_eq box36653_15_gram129_right_eq box36653_15_gram130_checked box36653_15_gram133_checked

private theorem box36653_15_gram134_run : box36653_15_gram128_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram128_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram128_right

private def box36653_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram128_right 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram134_left : Option (Grid 11) := box36653_15_gram134_leftRows.map Grid.ofRows
private theorem box36653_15_gram134_left_eq : splitChild? row36653Orientation.signs box36653_15_gram128_right 0 0 0 5 (78309170554478) false = box36653_15_gram134_left := by decide +kernel

private def box36653_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram128_right 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram134_right : Option (Grid 11) := box36653_15_gram134_rightRows.map Grid.ofRows
private theorem box36653_15_gram134_right_eq : splitChild? row36653Orientation.signs box36653_15_gram128_right 0 0 0 5 (78309170554478) true = box36653_15_gram134_right := by decide +kernel

private def box36653_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram134_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram135_run0 : Option (Grid 11) := box36653_15_gram135_run0Rows.map Grid.ofRows
private theorem box36653_15_gram135_run0_eq : (box36653_15_gram134_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram135_run0 := by decide +kernel

private theorem box36653_15_gram135_run : box36653_15_gram134_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram135_run0 :=
  box36653_15_gram135_run0_eq

private def box36653_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram135_run0 0 0 0 8 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram135_left : Option (Grid 11) := box36653_15_gram135_leftRows.map Grid.ofRows
private theorem box36653_15_gram135_left_eq : splitChild? row36653Orientation.signs box36653_15_gram135_run0 0 0 0 8 (176538294099918) false = box36653_15_gram135_left := by decide +kernel

private def box36653_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram135_run0 0 0 0 8 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram135_right : Option (Grid 11) := box36653_15_gram135_rightRows.map Grid.ofRows
private theorem box36653_15_gram135_right_eq : splitChild? row36653Orientation.signs box36653_15_gram135_run0 0 0 0 8 (176538294099918) true = box36653_15_gram135_right := by decide +kernel

private def box36653_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram135_left.bind (run row36653Orientation.signs 8 0x5360531042103210408365824380318081508210))).map Grid.toRows)
private def box36653_15_gram136_run0 : Option (Grid 11) := box36653_15_gram136_run0Rows.map Grid.ofRows
private theorem box36653_15_gram136_run0_eq : (box36653_15_gram135_left.bind (run row36653Orientation.signs 8 0x5360531042103210408365824380318081508210)) = box36653_15_gram136_run0 := by decide +kernel

private def box36653_15_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram136_run0.bind (run row36653Orientation.signs 2 0x53605310))).map Grid.toRows)
private def box36653_15_gram136_run8 : Option (Grid 11) := box36653_15_gram136_run8Rows.map Grid.ofRows
private theorem box36653_15_gram136_run8_eq : (box36653_15_gram136_run0.bind (run row36653Orientation.signs 2 0x53605310)) = box36653_15_gram136_run8 := by decide +kernel

private theorem box36653_15_gram136_run : box36653_15_gram135_left.bind (run row36653Orientation.signs 10 0x5360531042103210408365824380318081508210) = box36653_15_gram136_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5360531042103210408365824380318081508210 box36653_15_gram136_run0_eq (box36653_15_gram136_run8_eq)

private def box36653_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram136_run8 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram136_left : Option (Grid 11) := box36653_15_gram136_leftRows.map Grid.ofRows
private theorem box36653_15_gram136_left_eq : splitChild? row36653Orientation.signs box36653_15_gram136_run8 0 0 5 8 (-127423732327198) false = box36653_15_gram136_left := by decide +kernel

private def box36653_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram136_run8 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram136_right : Option (Grid 11) := box36653_15_gram136_rightRows.map Grid.ofRows
private theorem box36653_15_gram136_right_eq : splitChild? row36653Orientation.signs box36653_15_gram136_run8 0 0 5 8 (-127423732327198) true = box36653_15_gram136_right := by decide +kernel

private def box36653_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram136_left.bind (run row36653Orientation.signs 8 0x653053a8a386a68560536350653053a860a8a083a052a342438042103210a685a285408565805380318082508150))).map Grid.toRows)
private def box36653_15_gram137_run0 : Option (Grid 11) := box36653_15_gram137_run0Rows.map Grid.ofRows
private theorem box36653_15_gram137_run0_eq : (box36653_15_gram136_left.bind (run row36653Orientation.signs 8 0x653053a8a386a68560536350653053a860a8a083a052a342438042103210a685a285408565805380318082508150)) = box36653_15_gram137_run0 := by decide +kernel

private def box36653_15_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram137_run0.bind (run row36653Orientation.signs 8 0x653053a8a386a68560536350653053a860a8a083a052a342438042103210))).map Grid.toRows)
private def box36653_15_gram137_run8 : Option (Grid 11) := box36653_15_gram137_run8Rows.map Grid.ofRows
private theorem box36653_15_gram137_run8_eq : (box36653_15_gram137_run0.bind (run row36653Orientation.signs 8 0x653053a8a386a68560536350653053a860a8a083a052a342438042103210)) = box36653_15_gram137_run8 := by decide +kernel

private def box36653_15_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram137_run8.bind (run row36653Orientation.signs 7 0x653053a8a386a685605363506530))).map Grid.toRows)
private def box36653_15_gram137_run16 : Option (Grid 11) := box36653_15_gram137_run16Rows.map Grid.ofRows
private theorem box36653_15_gram137_run16_eq : (box36653_15_gram137_run8.bind (run row36653Orientation.signs 7 0x653053a8a386a685605363506530)) = box36653_15_gram137_run16 := by decide +kernel

private theorem box36653_15_gram137_run : box36653_15_gram136_left.bind (run row36653Orientation.signs 23 0x653053a8a386a68560536350653053a860a8a083a052a342438042103210a685a285408565805380318082508150) = box36653_15_gram137_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x653053a8a386a68560536350653053a860a8a083a052a342438042103210a685a285408565805380318082508150 box36653_15_gram137_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x653053a8a386a68560536350653053a860a8a083a052a342438042103210 box36653_15_gram137_run8_eq (box36653_15_gram137_run16_eq))

def box36653_15_gram137 : Tree 11 := .close 23 0x653053a8a386a68560536350653053a860a8a083a052a342438042103210a685a285408565805380318082508150
private theorem box36653_15_gram137_checked : box36653_15_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram136_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram137_run (by decide +kernel)

private def box36653_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram136_right.bind (run row36653Orientation.signs 8 0x835053a85083a34253a8a28553808250))).map Grid.toRows)
private def box36653_15_gram138_run0 : Option (Grid 11) := box36653_15_gram138_run0Rows.map Grid.ofRows
private theorem box36653_15_gram138_run0_eq : (box36653_15_gram136_right.bind (run row36653Orientation.signs 8 0x835053a85083a34253a8a28553808250)) = box36653_15_gram138_run0 := by decide +kernel

private theorem box36653_15_gram138_run : box36653_15_gram136_right.bind (run row36653Orientation.signs 8 0x835053a85083a34253a8a28553808250) = box36653_15_gram138_run0 :=
  box36653_15_gram138_run0_eq

def box36653_15_gram138 : Tree 11 := .close 8 0x835053a85083a34253a8a28553808250
private theorem box36653_15_gram138_checked : box36653_15_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram136_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram138_run (by decide +kernel)

def box36653_15_gram136 : Tree 11 := .split 10 0x5360531042103210408365824380318081508210 5 8 (-127423732327198) box36653_15_gram137 box36653_15_gram138
private theorem box36653_15_gram136_checked : box36653_15_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram135_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram136_run box36653_15_gram136_left_eq box36653_15_gram136_right_eq box36653_15_gram137_checked box36653_15_gram138_checked

private def box36653_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram135_right.bind (run row36653Orientation.signs 8 0x6350653053a8a3424380536042103210a2856083408343803180815081308210))).map Grid.toRows)
private def box36653_15_gram139_run0 : Option (Grid 11) := box36653_15_gram139_run0Rows.map Grid.ofRows
private theorem box36653_15_gram139_run0_eq : (box36653_15_gram135_right.bind (run row36653Orientation.signs 8 0x6350653053a8a3424380536042103210a2856083408343803180815081308210)) = box36653_15_gram139_run0 := by decide +kernel

private def box36653_15_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram139_run0.bind (run row36653Orientation.signs 8 0x6350653053a8a3424380536042103210))).map Grid.toRows)
private def box36653_15_gram139_run8 : Option (Grid 11) := box36653_15_gram139_run8Rows.map Grid.ofRows
private theorem box36653_15_gram139_run8_eq : (box36653_15_gram139_run0.bind (run row36653Orientation.signs 8 0x6350653053a8a3424380536042103210)) = box36653_15_gram139_run8 := by decide +kernel

private theorem box36653_15_gram139_run : box36653_15_gram135_right.bind (run row36653Orientation.signs 16 0x6350653053a8a3424380536042103210a2856083408343803180815081308210) = box36653_15_gram139_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x6350653053a8a3424380536042103210a2856083408343803180815081308210 box36653_15_gram139_run0_eq (box36653_15_gram139_run8_eq)

def box36653_15_gram139 : Tree 11 := .close 16 0x6350653053a8a3424380536042103210a2856083408343803180815081308210
private theorem box36653_15_gram139_checked : box36653_15_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram135_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram139_run (by decide +kernel)

def box36653_15_gram135 : Tree 11 := .split 1 0x2150 0 8 (176538294099918) box36653_15_gram136 box36653_15_gram139
private theorem box36653_15_gram135_checked : box36653_15_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram134_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram135_run box36653_15_gram135_left_eq box36653_15_gram135_right_eq box36653_15_gram136_checked box36653_15_gram139_checked

private def box36653_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram134_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram140_run0 : Option (Grid 11) := box36653_15_gram140_run0Rows.map Grid.ofRows
private theorem box36653_15_gram140_run0_eq : (box36653_15_gram134_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram140_run0 := by decide +kernel

private theorem box36653_15_gram140_run : box36653_15_gram134_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram140_run0 :=
  box36653_15_gram140_run0_eq

private def box36653_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram140_run0 0 0 0 8 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram140_left : Option (Grid 11) := box36653_15_gram140_leftRows.map Grid.ofRows
private theorem box36653_15_gram140_left_eq : splitChild? row36653Orientation.signs box36653_15_gram140_run0 0 0 0 8 (176538294099918) false = box36653_15_gram140_left := by decide +kernel

private def box36653_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram140_run0 0 0 0 8 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram140_right : Option (Grid 11) := box36653_15_gram140_rightRows.map Grid.ofRows
private theorem box36653_15_gram140_right_eq : splitChild? row36653Orientation.signs box36653_15_gram140_run0 0 0 0 8 (176538294099918) true = box36653_15_gram140_right := by decide +kernel

private def box36653_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram140_left.bind (run row36653Orientation.signs 8 0x4380421032604083438053605310318081508210))).map Grid.toRows)
private def box36653_15_gram141_run0 : Option (Grid 11) := box36653_15_gram141_run0Rows.map Grid.ofRows
private theorem box36653_15_gram141_run0_eq : (box36653_15_gram140_left.bind (run row36653Orientation.signs 8 0x4380421032604083438053605310318081508210)) = box36653_15_gram141_run0 := by decide +kernel

private def box36653_15_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram141_run0.bind (run row36653Orientation.signs 2 0x43804210))).map Grid.toRows)
private def box36653_15_gram141_run8 : Option (Grid 11) := box36653_15_gram141_run8Rows.map Grid.ofRows
private theorem box36653_15_gram141_run8_eq : (box36653_15_gram141_run0.bind (run row36653Orientation.signs 2 0x43804210)) = box36653_15_gram141_run8 := by decide +kernel

private theorem box36653_15_gram141_run : box36653_15_gram140_left.bind (run row36653Orientation.signs 10 0x4380421032604083438053605310318081508210) = box36653_15_gram141_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4380421032604083438053605310318081508210 box36653_15_gram141_run0_eq (box36653_15_gram141_run8_eq)

private def box36653_15_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram141_run8 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram141_left : Option (Grid 11) := box36653_15_gram141_leftRows.map Grid.ofRows
private theorem box36653_15_gram141_left_eq : splitChild? row36653Orientation.signs box36653_15_gram141_run8 0 0 5 8 (-127423732327198) false = box36653_15_gram141_left := by decide +kernel

private def box36653_15_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram141_run8 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram141_right : Option (Grid 11) := box36653_15_gram141_rightRows.map Grid.ofRows
private theorem box36653_15_gram141_right_eq : splitChild? row36653Orientation.signs box36653_15_gram141_run8 0 0 5 8 (-127423732327198) true = box36653_15_gram141_right := by decide +kernel

private def box36653_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram141_left.bind (run row36653Orientation.signs 8 0x60536532325153606350315053a8a3424380536032604210a285408560526580))).map Grid.toRows)
private def box36653_15_gram142_run0 : Option (Grid 11) := box36653_15_gram142_run0Rows.map Grid.ofRows
private theorem box36653_15_gram142_run0_eq : (box36653_15_gram141_left.bind (run row36653Orientation.signs 8 0x60536532325153606350315053a8a3424380536032604210a285408560526580)) = box36653_15_gram142_run0 := by decide +kernel

private def box36653_15_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram142_run0.bind (run row36653Orientation.signs 8 0x60536532325153606350315053a8a342))).map Grid.toRows)
private def box36653_15_gram142_run8 : Option (Grid 11) := box36653_15_gram142_run8Rows.map Grid.ofRows
private theorem box36653_15_gram142_run8_eq : (box36653_15_gram142_run0.bind (run row36653Orientation.signs 8 0x60536532325153606350315053a8a342)) = box36653_15_gram142_run8 := by decide +kernel

private theorem box36653_15_gram142_run : box36653_15_gram141_left.bind (run row36653Orientation.signs 16 0x60536532325153606350315053a8a3424380536032604210a285408560526580) = box36653_15_gram142_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x60536532325153606350315053a8a3424380536032604210a285408560526580 box36653_15_gram142_run0_eq (box36653_15_gram142_run8_eq)

def box36653_15_gram142 : Tree 11 := .close 16 0x60536532325153606350315053a8a3424380536032604210a285408560526580
private theorem box36653_15_gram142_checked : box36653_15_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram141_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram142_run (by decide +kernel)

private def box36653_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram141_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_15_gram143_run0 : Option (Grid 11) := box36653_15_gram143_run0Rows.map Grid.ofRows
private theorem box36653_15_gram143_run0_eq : (box36653_15_gram141_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_15_gram143_run0 := by decide +kernel

private theorem box36653_15_gram143_run : box36653_15_gram141_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_15_gram143_run0 :=
  box36653_15_gram143_run0_eq

private def box36653_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram143_run0 0 0 0 5 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram143_left : Option (Grid 11) := box36653_15_gram143_leftRows.map Grid.ofRows
private theorem box36653_15_gram143_left_eq : splitChild? row36653Orientation.signs box36653_15_gram143_run0 0 0 0 5 (90587810997658) false = box36653_15_gram143_left := by decide +kernel

private def box36653_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram143_run0 0 0 0 5 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram143_right : Option (Grid 11) := box36653_15_gram143_rightRows.map Grid.ofRows
private theorem box36653_15_gram143_right_eq : splitChild? row36653Orientation.signs box36653_15_gram143_run0 0 0 0 5 (90587810997658) true = box36653_15_gram143_right := by decide +kernel

private def box36653_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram143_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150))).map Grid.toRows)
private def box36653_15_gram144_run0 : Option (Grid 11) := box36653_15_gram144_run0Rows.map Grid.ofRows
private theorem box36653_15_gram144_run0_eq : (box36653_15_gram143_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150)) = box36653_15_gram144_run0 := by decide +kernel

private theorem box36653_15_gram144_run : box36653_15_gram143_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150) = box36653_15_gram144_run0 :=
  box36653_15_gram144_run0_eq

def box36653_15_gram144 : Tree 11 := .close 8 0x853053a8a34242315380318081502150
private theorem box36653_15_gram144_checked : box36653_15_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram143_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram144_run (by decide +kernel)

private def box36653_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram143_right.bind (run row36653Orientation.signs 8 0x53a8a354a342543142315360315053a86052a342438042866582821040515380318081502150))).map Grid.toRows)
private def box36653_15_gram145_run0 : Option (Grid 11) := box36653_15_gram145_run0Rows.map Grid.ofRows
private theorem box36653_15_gram145_run0_eq : (box36653_15_gram143_right.bind (run row36653Orientation.signs 8 0x53a8a354a342543142315360315053a86052a342438042866582821040515380318081502150)) = box36653_15_gram145_run0 := by decide +kernel

private def box36653_15_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram145_run0.bind (run row36653Orientation.signs 8 0x53a8a354a342543142315360315053a86052a3424380))).map Grid.toRows)
private def box36653_15_gram145_run8 : Option (Grid 11) := box36653_15_gram145_run8Rows.map Grid.ofRows
private theorem box36653_15_gram145_run8_eq : (box36653_15_gram145_run0.bind (run row36653Orientation.signs 8 0x53a8a354a342543142315360315053a86052a3424380)) = box36653_15_gram145_run8 := by decide +kernel

private def box36653_15_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram145_run8.bind (run row36653Orientation.signs 3 0x53a8a354a342))).map Grid.toRows)
private def box36653_15_gram145_run16 : Option (Grid 11) := box36653_15_gram145_run16Rows.map Grid.ofRows
private theorem box36653_15_gram145_run16_eq : (box36653_15_gram145_run8.bind (run row36653Orientation.signs 3 0x53a8a354a342)) = box36653_15_gram145_run16 := by decide +kernel

private theorem box36653_15_gram145_run : box36653_15_gram143_right.bind (run row36653Orientation.signs 19 0x53a8a354a342543142315360315053a86052a342438042866582821040515380318081502150) = box36653_15_gram145_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x53a8a354a342543142315360315053a86052a342438042866582821040515380318081502150 box36653_15_gram145_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x53a8a354a342543142315360315053a86052a3424380 box36653_15_gram145_run8_eq (box36653_15_gram145_run16_eq))

def box36653_15_gram145 : Tree 11 := .close 19 0x53a8a354a342543142315360315053a86052a342438042866582821040515380318081502150
private theorem box36653_15_gram145_checked : box36653_15_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram143_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram145_run (by decide +kernel)

def box36653_15_gram143 : Tree 11 := .split 1 0xa285 0 5 (90587810997658) box36653_15_gram144 box36653_15_gram145
private theorem box36653_15_gram143_checked : box36653_15_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram141_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram143_run box36653_15_gram143_left_eq box36653_15_gram143_right_eq box36653_15_gram144_checked box36653_15_gram145_checked

def box36653_15_gram141 : Tree 11 := .split 10 0x4380421032604083438053605310318081508210 5 8 (-127423732327198) box36653_15_gram142 box36653_15_gram143
private theorem box36653_15_gram141_checked : box36653_15_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram140_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram141_run box36653_15_gram141_left_eq box36653_15_gram141_right_eq box36653_15_gram142_checked box36653_15_gram143_checked

private def box36653_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram140_right.bind (run row36653Orientation.signs 8 0x532053a8a35454313250312053a832a8a342438053604210a2854085605265808210))).map Grid.toRows)
private def box36653_15_gram146_run0 : Option (Grid 11) := box36653_15_gram146_run0Rows.map Grid.ofRows
private theorem box36653_15_gram146_run0_eq : (box36653_15_gram140_right.bind (run row36653Orientation.signs 8 0x532053a8a35454313250312053a832a8a342438053604210a2854085605265808210)) = box36653_15_gram146_run0 := by decide +kernel

private def box36653_15_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram146_run0.bind (run row36653Orientation.signs 8 0x532053a8a35454313250312053a832a8a342))).map Grid.toRows)
private def box36653_15_gram146_run8 : Option (Grid 11) := box36653_15_gram146_run8Rows.map Grid.ofRows
private theorem box36653_15_gram146_run8_eq : (box36653_15_gram146_run0.bind (run row36653Orientation.signs 8 0x532053a8a35454313250312053a832a8a342)) = box36653_15_gram146_run8 := by decide +kernel

private def box36653_15_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram146_run8.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_15_gram146_run16 : Option (Grid 11) := box36653_15_gram146_run16Rows.map Grid.ofRows
private theorem box36653_15_gram146_run16_eq : (box36653_15_gram146_run8.bind (run row36653Orientation.signs 1 0x5320)) = box36653_15_gram146_run16 := by decide +kernel

private theorem box36653_15_gram146_run : box36653_15_gram140_right.bind (run row36653Orientation.signs 17 0x532053a8a35454313250312053a832a8a342438053604210a2854085605265808210) = box36653_15_gram146_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x532053a8a35454313250312053a832a8a342438053604210a2854085605265808210 box36653_15_gram146_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x532053a8a35454313250312053a832a8a342 box36653_15_gram146_run8_eq (box36653_15_gram146_run16_eq))

def box36653_15_gram146 : Tree 11 := .close 17 0x532053a8a35454313250312053a832a8a342438053604210a2854085605265808210
private theorem box36653_15_gram146_checked : box36653_15_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram140_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram146_run (by decide +kernel)

def box36653_15_gram140 : Tree 11 := .split 1 0x2150 0 8 (176538294099918) box36653_15_gram141 box36653_15_gram146
private theorem box36653_15_gram140_checked : box36653_15_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram134_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram140_run box36653_15_gram140_left_eq box36653_15_gram140_right_eq box36653_15_gram141_checked box36653_15_gram146_checked

def box36653_15_gram134 : Tree 11 := .split 0 0x0 0 5 (78309170554478) box36653_15_gram135 box36653_15_gram140
private theorem box36653_15_gram134_checked : box36653_15_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram128_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram134_run box36653_15_gram134_left_eq box36653_15_gram134_right_eq box36653_15_gram135_checked box36653_15_gram140_checked

def box36653_15_gram128 : Tree 11 := .split 4 0x6083408381308210 5 8 (-151981013213558) box36653_15_gram129 box36653_15_gram134
private theorem box36653_15_gram128_checked : box36653_15_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram92_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram128_run box36653_15_gram128_left_eq box36653_15_gram128_right_eq box36653_15_gram129_checked box36653_15_gram134_checked

def box36653_15_gram92 : Tree 11 := .split 1 0x2150 0 8 (151981013213558) box36653_15_gram93 box36653_15_gram128
private theorem box36653_15_gram92_checked : box36653_15_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram80_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram92_run box36653_15_gram92_left_eq box36653_15_gram92_right_eq box36653_15_gram93_checked box36653_15_gram128_checked

def box36653_15_gram80 : Tree 11 := .split 0 0x0 0 5 (53751889668118) box36653_15_gram81 box36653_15_gram92
theorem box36653_15_gram80_checked : box36653_15_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram79_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram80_run box36653_15_gram80_left_eq box36653_15_gram80_right_eq box36653_15_gram81_checked box36653_15_gram92_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
