module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box15.Bounds

/-! # Gram checks for row 12269 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12269_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram0_right.bind (run row12269Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12269_15_gram82_run0 : Option (Grid 12) := box12269_15_gram82_run0Rows.map Grid.ofRows
private theorem box12269_15_gram82_run0_eq : (box12269_15_gram0_right.bind (run row12269Orientation.signs 1 0x8673)) = box12269_15_gram82_run0 := by decide +kernel

private theorem box12269_15_gram82_run : box12269_15_gram0_right.bind (run row12269Orientation.signs 1 0x8673) = box12269_15_gram82_run0 :=
  box12269_15_gram82_run0_eq

private def box12269_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram82_run0 0 0 2 3 (93259581761167) false).map Grid.toRows)
private def box12269_15_gram82_left : Option (Grid 12) := box12269_15_gram82_leftRows.map Grid.ofRows
private theorem box12269_15_gram82_left_eq : splitChild? row12269Orientation.signs box12269_15_gram82_run0 0 0 2 3 (93259581761167) false = box12269_15_gram82_left := by decide +kernel

private def box12269_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram82_run0 0 0 2 3 (93259581761167) true).map Grid.toRows)
private def box12269_15_gram82_right : Option (Grid 12) := box12269_15_gram82_rightRows.map Grid.ofRows
private theorem box12269_15_gram82_right_eq : splitChild? row12269Orientation.signs box12269_15_gram82_run0 0 0 2 3 (93259581761167) true = box12269_15_gram82_right := by decide +kernel

private theorem box12269_15_gram83_run : box12269_15_gram82_left.bind (run row12269Orientation.signs 0 0x0) = box12269_15_gram82_left :=
  run_from_zero row12269Orientation.signs 0 box12269_15_gram82_left

private def box12269_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram82_left 0 0 2 8 (-93259581437970) false).map Grid.toRows)
private def box12269_15_gram83_left : Option (Grid 12) := box12269_15_gram83_leftRows.map Grid.ofRows
private theorem box12269_15_gram83_left_eq : splitChild? row12269Orientation.signs box12269_15_gram82_left 0 0 2 8 (-93259581437970) false = box12269_15_gram83_left := by decide +kernel

private def box12269_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram82_left 0 0 2 8 (-93259581437970) true).map Grid.toRows)
private def box12269_15_gram83_right : Option (Grid 12) := box12269_15_gram83_rightRows.map Grid.ofRows
private theorem box12269_15_gram83_right_eq : splitChild? row12269Orientation.signs box12269_15_gram82_left 0 0 2 8 (-93259581437970) true = box12269_15_gram83_right := by decide +kernel

private def box12269_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram83_left.bind (run row12269Orientation.signs 32 0x327672b1b1828130816280628632b132613260322130612032b8b386b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582))).map Grid.toRows)
private def box12269_15_gram84_run0 : Option (Grid 12) := box12269_15_gram84_run0Rows.map Grid.ofRows
private theorem box12269_15_gram84_run0_eq : (box12269_15_gram83_left.bind (run row12269Orientation.signs 32 0x327672b1b1828130816280628632b132613260322130612032b8b386b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582)) = box12269_15_gram84_run0 := by decide +kernel

private def box12269_15_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram84_run0.bind (run row12269Orientation.signs 8 0x327672b1b1828130816280628632b132))).map Grid.toRows)
private def box12269_15_gram84_run32 : Option (Grid 12) := box12269_15_gram84_run32Rows.map Grid.ofRows
private theorem box12269_15_gram84_run32_eq : (box12269_15_gram84_run0.bind (run row12269Orientation.signs 8 0x327672b1b1828130816280628632b132)) = box12269_15_gram84_run32 := by decide +kernel

private theorem box12269_15_gram84_run : box12269_15_gram83_left.bind (run row12269Orientation.signs 40 0x327672b1b1828130816280628632b132613260322130612032b8b386b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582) = box12269_15_gram84_run32 :=
  run_from_eq row12269Orientation.signs 32 8 0x327672b1b1828130816280628632b132613260322130612032b8b386b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582 box12269_15_gram84_run0_eq (box12269_15_gram84_run32_eq)

def box12269_15_gram84 : Tree 12 := .close 40 0x327672b1b1828130816280628632b132613260322130612032b8b386b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582
private theorem box12269_15_gram84_checked : box12269_15_gram84.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram83_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram84_run (by decide +kernel)

private theorem box12269_15_gram85_run : box12269_15_gram83_right.bind (run row12269Orientation.signs 0 0x0) = box12269_15_gram83_right :=
  run_from_zero row12269Orientation.signs 0 box12269_15_gram83_right

private def box12269_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram83_right 0 0 3 6 (164743236225479) false).map Grid.toRows)
private def box12269_15_gram85_left : Option (Grid 12) := box12269_15_gram85_leftRows.map Grid.ofRows
private theorem box12269_15_gram85_left_eq : splitChild? row12269Orientation.signs box12269_15_gram83_right 0 0 3 6 (164743236225479) false = box12269_15_gram85_left := by decide +kernel

private def box12269_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram83_right 0 0 3 6 (164743236225479) true).map Grid.toRows)
private def box12269_15_gram85_right : Option (Grid 12) := box12269_15_gram85_rightRows.map Grid.ofRows
private theorem box12269_15_gram85_right_eq : splitChild? row12269Orientation.signs box12269_15_gram83_right 0 0 3 6 (164743236225479) true = box12269_15_gram85_right := by decide +kernel

private def box12269_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram85_left.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_15_gram86_run0 : Option (Grid 12) := box12269_15_gram86_run0Rows.map Grid.ofRows
private theorem box12269_15_gram86_run0_eq : (box12269_15_gram85_left.bind (run row12269Orientation.signs 1 0x6130)) = box12269_15_gram86_run0 := by decide +kernel

private theorem box12269_15_gram86_run : box12269_15_gram85_left.bind (run row12269Orientation.signs 1 0x6130) = box12269_15_gram86_run0 :=
  box12269_15_gram86_run0_eq

private def box12269_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram86_run0 0 0 2 3 (61567976857384) false).map Grid.toRows)
private def box12269_15_gram86_left : Option (Grid 12) := box12269_15_gram86_leftRows.map Grid.ofRows
private theorem box12269_15_gram86_left_eq : splitChild? row12269Orientation.signs box12269_15_gram86_run0 0 0 2 3 (61567976857384) false = box12269_15_gram86_left := by decide +kernel

private def box12269_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram86_run0 0 0 2 3 (61567976857384) true).map Grid.toRows)
private def box12269_15_gram86_right : Option (Grid 12) := box12269_15_gram86_rightRows.map Grid.ofRows
private theorem box12269_15_gram86_right_eq : splitChild? row12269Orientation.signs box12269_15_gram86_run0 0 0 2 3 (61567976857384) true = box12269_15_gram86_right := by decide +kernel

private def box12269_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram86_left.bind (run row12269Orientation.signs 17 0x312032b8b398b2859362823121839263817293628732928687638620726360322130))).map Grid.toRows)
private def box12269_15_gram87_run0 : Option (Grid 12) := box12269_15_gram87_run0Rows.map Grid.ofRows
private theorem box12269_15_gram87_run0_eq : (box12269_15_gram86_left.bind (run row12269Orientation.signs 17 0x312032b8b398b2859362823121839263817293628732928687638620726360322130)) = box12269_15_gram87_run0 := by decide +kernel

private theorem box12269_15_gram87_run : box12269_15_gram86_left.bind (run row12269Orientation.signs 17 0x312032b8b398b2859362823121839263817293628732928687638620726360322130) = box12269_15_gram87_run0 :=
  box12269_15_gram87_run0_eq

def box12269_15_gram87 : Tree 12 := .close 17 0x312032b8b398b2859362823121839263817293628732928687638620726360322130
private theorem box12269_15_gram87_checked : box12269_15_gram87.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram86_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram87_run (by decide +kernel)

private def box12269_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram86_right.bind (run row12269Orientation.signs 6 0x726381628632613260322130))).map Grid.toRows)
private def box12269_15_gram88_run0 : Option (Grid 12) := box12269_15_gram88_run0Rows.map Grid.ofRows
private theorem box12269_15_gram88_run0_eq : (box12269_15_gram86_right.bind (run row12269Orientation.signs 6 0x726381628632613260322130)) = box12269_15_gram88_run0 := by decide +kernel

private theorem box12269_15_gram88_run : box12269_15_gram86_right.bind (run row12269Orientation.signs 6 0x726381628632613260322130) = box12269_15_gram88_run0 :=
  box12269_15_gram88_run0_eq

private def box12269_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram88_run0 0 0 2 8 (-70104749407445) false).map Grid.toRows)
private def box12269_15_gram88_left : Option (Grid 12) := box12269_15_gram88_leftRows.map Grid.ofRows
private theorem box12269_15_gram88_left_eq : splitChild? row12269Orientation.signs box12269_15_gram88_run0 0 0 2 8 (-70104749407445) false = box12269_15_gram88_left := by decide +kernel

private def box12269_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram88_run0 0 0 2 8 (-70104749407445) true).map Grid.toRows)
private def box12269_15_gram88_right : Option (Grid 12) := box12269_15_gram88_rightRows.map Grid.ofRows
private theorem box12269_15_gram88_right_eq : splitChild? row12269Orientation.signs box12269_15_gram88_run0 0 0 2 8 (-70104749407445) true = box12269_15_gram88_right := by decide +kernel

private def box12269_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram88_left.bind (run row12269Orientation.signs 7 0x71b2b18281328130b28580628632))).map Grid.toRows)
private def box12269_15_gram89_run0 : Option (Grid 12) := box12269_15_gram89_run0Rows.map Grid.ofRows
private theorem box12269_15_gram89_run0_eq : (box12269_15_gram88_left.bind (run row12269Orientation.signs 7 0x71b2b18281328130b28580628632)) = box12269_15_gram89_run0 := by decide +kernel

private theorem box12269_15_gram89_run : box12269_15_gram88_left.bind (run row12269Orientation.signs 7 0x71b2b18281328130b28580628632) = box12269_15_gram89_run0 :=
  box12269_15_gram89_run0_eq

def box12269_15_gram89 : Tree 12 := .close 7 0x71b2b18281328130b28580628632
private theorem box12269_15_gram89_checked : box12269_15_gram89.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram89_run (by decide +kernel)

private def box12269_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram88_right.bind (run row12269Orientation.signs 1 0x8132))).map Grid.toRows)
private def box12269_15_gram90_run0 : Option (Grid 12) := box12269_15_gram90_run0Rows.map Grid.ofRows
private theorem box12269_15_gram90_run0_eq : (box12269_15_gram88_right.bind (run row12269Orientation.signs 1 0x8132)) = box12269_15_gram90_run0 := by decide +kernel

private theorem box12269_15_gram90_run : box12269_15_gram88_right.bind (run row12269Orientation.signs 1 0x8132) = box12269_15_gram90_run0 :=
  box12269_15_gram90_run0_eq

def box12269_15_gram90 : Tree 12 := .close 1 0x8132
private theorem box12269_15_gram90_checked : box12269_15_gram90.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram90_run (by decide +kernel)

def box12269_15_gram88 : Tree 12 := .split 6 0x726381628632613260322130 2 8 (-70104749407445) box12269_15_gram89 box12269_15_gram90
private theorem box12269_15_gram88_checked : box12269_15_gram88.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram86_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram88_run box12269_15_gram88_left_eq box12269_15_gram88_right_eq box12269_15_gram89_checked box12269_15_gram90_checked

def box12269_15_gram86 : Tree 12 := .split 1 0x6130 2 3 (61567976857384) box12269_15_gram87 box12269_15_gram88
private theorem box12269_15_gram86_checked : box12269_15_gram86.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram85_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram86_run box12269_15_gram86_left_eq box12269_15_gram86_right_eq box12269_15_gram87_checked box12269_15_gram88_checked

private def box12269_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram85_right.bind (run row12269Orientation.signs 1 0x9063))).map Grid.toRows)
private def box12269_15_gram91_run0 : Option (Grid 12) := box12269_15_gram91_run0Rows.map Grid.ofRows
private theorem box12269_15_gram91_run0_eq : (box12269_15_gram85_right.bind (run row12269Orientation.signs 1 0x9063)) = box12269_15_gram91_run0 := by decide +kernel

private theorem box12269_15_gram91_run : box12269_15_gram85_right.bind (run row12269Orientation.signs 1 0x9063) = box12269_15_gram91_run0 :=
  box12269_15_gram91_run0_eq

def box12269_15_gram91 : Tree 12 := .close 1 0x9063
private theorem box12269_15_gram91_checked : box12269_15_gram91.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram85_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram91_run (by decide +kernel)

def box12269_15_gram85 : Tree 12 := .split 0 0x0 3 6 (164743236225479) box12269_15_gram86 box12269_15_gram91
private theorem box12269_15_gram85_checked : box12269_15_gram85.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram83_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram85_run box12269_15_gram85_left_eq box12269_15_gram85_right_eq box12269_15_gram86_checked box12269_15_gram91_checked

def box12269_15_gram83 : Tree 12 := .split 0 0x0 2 8 (-93259581437970) box12269_15_gram84 box12269_15_gram85
private theorem box12269_15_gram83_checked : box12269_15_gram83.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram82_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram83_run box12269_15_gram83_left_eq box12269_15_gram83_right_eq box12269_15_gram84_checked box12269_15_gram85_checked

private def box12269_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram82_right.bind (run row12269Orientation.signs 15 0x613221303210b39821303210213032109362213061203210213032102130))).map Grid.toRows)
private def box12269_15_gram92_run0 : Option (Grid 12) := box12269_15_gram92_run0Rows.map Grid.ofRows
private theorem box12269_15_gram92_run0_eq : (box12269_15_gram82_right.bind (run row12269Orientation.signs 15 0x613221303210b39821303210213032109362213061203210213032102130)) = box12269_15_gram92_run0 := by decide +kernel

private theorem box12269_15_gram92_run : box12269_15_gram82_right.bind (run row12269Orientation.signs 15 0x613221303210b39821303210213032109362213061203210213032102130) = box12269_15_gram92_run0 :=
  box12269_15_gram92_run0_eq

private def box12269_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram92_run0 0 0 2 8 (-86437704260538) false).map Grid.toRows)
private def box12269_15_gram92_left : Option (Grid 12) := box12269_15_gram92_leftRows.map Grid.ofRows
private theorem box12269_15_gram92_left_eq : splitChild? row12269Orientation.signs box12269_15_gram92_run0 0 0 2 8 (-86437704260538) false = box12269_15_gram92_left := by decide +kernel

private def box12269_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram92_run0 0 0 2 8 (-86437704260538) true).map Grid.toRows)
private def box12269_15_gram92_right : Option (Grid 12) := box12269_15_gram92_rightRows.map Grid.ofRows
private theorem box12269_15_gram92_right_eq : splitChild? row12269Orientation.signs box12269_15_gram92_run0 0 0 2 8 (-86437704260538) true = box12269_15_gram92_right := by decide +kernel

private def box12269_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram92_left.bind (run row12269Orientation.signs 18 0x71b2b1828162713272b1726182b5b28572636382b1828162863282b5b285b18382318120))).map Grid.toRows)
private def box12269_15_gram93_run0 : Option (Grid 12) := box12269_15_gram93_run0Rows.map Grid.ofRows
private theorem box12269_15_gram93_run0_eq : (box12269_15_gram92_left.bind (run row12269Orientation.signs 18 0x71b2b1828162713272b1726182b5b28572636382b1828162863282b5b285b18382318120)) = box12269_15_gram93_run0 := by decide +kernel

private theorem box12269_15_gram93_run : box12269_15_gram92_left.bind (run row12269Orientation.signs 18 0x71b2b1828162713272b1726182b5b28572636382b1828162863282b5b285b18382318120) = box12269_15_gram93_run0 :=
  box12269_15_gram93_run0_eq

def box12269_15_gram93 : Tree 12 := .close 18 0x71b2b1828162713272b1726182b5b28572636382b1828162863282b5b285b18382318120
private theorem box12269_15_gram93_checked : box12269_15_gram93.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram92_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram93_run (by decide +kernel)

private def box12269_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram92_right.bind (run row12269Orientation.signs 12 0x813282313210218381628632823181628632823181628632))).map Grid.toRows)
private def box12269_15_gram94_run0 : Option (Grid 12) := box12269_15_gram94_run0Rows.map Grid.ofRows
private theorem box12269_15_gram94_run0_eq : (box12269_15_gram92_right.bind (run row12269Orientation.signs 12 0x813282313210218381628632823181628632823181628632)) = box12269_15_gram94_run0 := by decide +kernel

private theorem box12269_15_gram94_run : box12269_15_gram92_right.bind (run row12269Orientation.signs 12 0x813282313210218381628632823181628632823181628632) = box12269_15_gram94_run0 :=
  box12269_15_gram94_run0_eq

def box12269_15_gram94 : Tree 12 := .close 12 0x813282313210218381628632823181628632823181628632
private theorem box12269_15_gram94_checked : box12269_15_gram94.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram92_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram94_run (by decide +kernel)

def box12269_15_gram92 : Tree 12 := .split 15 0x613221303210b39821303210213032109362213061203210213032102130 2 8 (-86437704260538) box12269_15_gram93 box12269_15_gram94
private theorem box12269_15_gram92_checked : box12269_15_gram92.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram82_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram92_run box12269_15_gram92_left_eq box12269_15_gram92_right_eq box12269_15_gram93_checked box12269_15_gram94_checked

def box12269_15_gram82 : Tree 12 := .split 1 0x8673 2 3 (93259581761167) box12269_15_gram83 box12269_15_gram92
theorem box12269_15_gram82_checked : box12269_15_gram82.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram82_run box12269_15_gram82_left_eq box12269_15_gram82_right_eq box12269_15_gram83_checked box12269_15_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
