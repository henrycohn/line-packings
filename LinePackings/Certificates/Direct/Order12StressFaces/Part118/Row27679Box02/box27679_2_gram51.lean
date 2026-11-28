module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.Bounds

/-! # Gram checks for row 27679 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram50_left.bind (run row27679Orientation.signs 3 0x549364315431))).map Grid.toRows)
private def box27679_2_gram51_run0 : Option (Grid 12) := box27679_2_gram51_run0Rows.map Grid.ofRows
private theorem box27679_2_gram51_run0_eq : (box27679_2_gram50_left.bind (run row27679Orientation.signs 3 0x549364315431)) = box27679_2_gram51_run0 := by decide +kernel

private theorem box27679_2_gram51_run : box27679_2_gram50_left.bind (run row27679Orientation.signs 3 0x549364315431) = box27679_2_gram51_run0 :=
  box27679_2_gram51_run0_eq

private def box27679_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram51_run0 0 0 1 7 (-58660024781110) false).map Grid.toRows)
private def box27679_2_gram51_left : Option (Grid 12) := box27679_2_gram51_leftRows.map Grid.ofRows
private theorem box27679_2_gram51_left_eq : splitChild? row27679Orientation.signs box27679_2_gram51_run0 0 0 1 7 (-58660024781110) false = box27679_2_gram51_left := by decide +kernel

private def box27679_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram51_run0 0 0 1 7 (-58660024781110) true).map Grid.toRows)
private def box27679_2_gram51_right : Option (Grid 12) := box27679_2_gram51_rightRows.map Grid.ofRows
private theorem box27679_2_gram51_right_eq : splitChild? row27679Orientation.signs box27679_2_gram51_run0 0 0 1 7 (-58660024781110) true = box27679_2_gram51_right := by decide +kernel

private theorem box27679_2_gram52_run : box27679_2_gram51_left.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram51_left :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram51_left

private def box27679_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram51_left 0 0 3 4 (82913654785435) false).map Grid.toRows)
private def box27679_2_gram52_left : Option (Grid 12) := box27679_2_gram52_leftRows.map Grid.ofRows
private theorem box27679_2_gram52_left_eq : splitChild? row27679Orientation.signs box27679_2_gram51_left 0 0 3 4 (82913654785435) false = box27679_2_gram52_left := by decide +kernel

private def box27679_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram51_left 0 0 3 4 (82913654785435) true).map Grid.toRows)
private def box27679_2_gram52_right : Option (Grid 12) := box27679_2_gram52_rightRows.map Grid.ofRows
private theorem box27679_2_gram52_right_eq : splitChild? row27679Orientation.signs box27679_2_gram51_left 0 0 3 4 (82913654785435) true = box27679_2_gram52_right := by decide +kernel

private def box27679_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram52_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431))).map Grid.toRows)
private def box27679_2_gram53_run0 : Option (Grid 12) := box27679_2_gram53_run0Rows.map Grid.ofRows
private theorem box27679_2_gram53_run0_eq : (box27679_2_gram52_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431)) = box27679_2_gram53_run0 := by decide +kernel

private theorem box27679_2_gram53_run : box27679_2_gram52_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431) = box27679_2_gram53_run0 :=
  box27679_2_gram53_run0_eq

def box27679_2_gram53 : Tree 12 := .close 7 0x319663b46194b384b64391436431
private theorem box27679_2_gram53_checked : box27679_2_gram53.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram52_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram53_run (by decide +kernel)

private def box27679_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram52_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_2_gram54_run0 : Option (Grid 12) := box27679_2_gram54_run0Rows.map Grid.ofRows
private theorem box27679_2_gram54_run0_eq : (box27679_2_gram52_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_2_gram54_run0 := by decide +kernel

private theorem box27679_2_gram54_run : box27679_2_gram52_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_2_gram54_run0 :=
  box27679_2_gram54_run0_eq

private def box27679_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram54_run0 0 0 1 7 (-80113272209722) false).map Grid.toRows)
private def box27679_2_gram54_left : Option (Grid 12) := box27679_2_gram54_leftRows.map Grid.ofRows
private theorem box27679_2_gram54_left_eq : splitChild? row27679Orientation.signs box27679_2_gram54_run0 0 0 1 7 (-80113272209722) false = box27679_2_gram54_left := by decide +kernel

private def box27679_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram54_run0 0 0 1 7 (-80113272209722) true).map Grid.toRows)
private def box27679_2_gram54_right : Option (Grid 12) := box27679_2_gram54_rightRows.map Grid.ofRows
private theorem box27679_2_gram54_right_eq : splitChild? row27679Orientation.signs box27679_2_gram54_run0 0 0 1 7 (-80113272209722) true = box27679_2_gram54_right := by decide +kernel

private def box27679_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram54_left.bind (run row27679Orientation.signs 2 0x82717541))).map Grid.toRows)
private def box27679_2_gram55_run0 : Option (Grid 12) := box27679_2_gram55_run0Rows.map Grid.ofRows
private theorem box27679_2_gram55_run0_eq : (box27679_2_gram54_left.bind (run row27679Orientation.signs 2 0x82717541)) = box27679_2_gram55_run0 := by decide +kernel

private theorem box27679_2_gram55_run : box27679_2_gram54_left.bind (run row27679Orientation.signs 2 0x82717541) = box27679_2_gram55_run0 :=
  box27679_2_gram55_run0_eq

private def box27679_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram55_run0 0 0 3 4 (103244077464414) false).map Grid.toRows)
private def box27679_2_gram55_left : Option (Grid 12) := box27679_2_gram55_leftRows.map Grid.ofRows
private theorem box27679_2_gram55_left_eq : splitChild? row27679Orientation.signs box27679_2_gram55_run0 0 0 3 4 (103244077464414) false = box27679_2_gram55_left := by decide +kernel

private def box27679_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram55_run0 0 0 3 4 (103244077464414) true).map Grid.toRows)
private def box27679_2_gram55_right : Option (Grid 12) := box27679_2_gram55_rightRows.map Grid.ofRows
private theorem box27679_2_gram55_right_eq : splitChild? row27679Orientation.signs box27679_2_gram55_run0 0 0 3 4 (103244077464414) true = box27679_2_gram55_right := by decide +kernel

private def box27679_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram55_left.bind (run row27679Orientation.signs 12 0x54838543548185a7a8212130a17575633271754173415431))).map Grid.toRows)
private def box27679_2_gram56_run0 : Option (Grid 12) := box27679_2_gram56_run0Rows.map Grid.ofRows
private theorem box27679_2_gram56_run0_eq : (box27679_2_gram55_left.bind (run row27679Orientation.signs 12 0x54838543548185a7a8212130a17575633271754173415431)) = box27679_2_gram56_run0 := by decide +kernel

private theorem box27679_2_gram56_run : box27679_2_gram55_left.bind (run row27679Orientation.signs 12 0x54838543548185a7a8212130a17575633271754173415431) = box27679_2_gram56_run0 :=
  box27679_2_gram56_run0_eq

def box27679_2_gram56 : Tree 12 := .close 12 0x54838543548185a7a8212130a17575633271754173415431
private theorem box27679_2_gram56_checked : box27679_2_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram55_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram56_run (by decide +kernel)

private def box27679_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram55_right.bind (run row27679Orientation.signs 32 0xa175a17475837581a471a45185a7a187a175a854a453854375815481847185ba75baa8b7a387b543b7815481a8b785a7a897b384b18481939843b781847198418541a397b1848193984397419840b1939143804373414031))).map Grid.toRows)
private def box27679_2_gram57_run0 : Option (Grid 12) := box27679_2_gram57_run0Rows.map Grid.ofRows
private theorem box27679_2_gram57_run0_eq : (box27679_2_gram55_right.bind (run row27679Orientation.signs 32 0xa175a17475837581a471a45185a7a187a175a854a453854375815481847185ba75baa8b7a387b543b7815481a8b785a7a897b384b18481939843b781847198418541a397b1848193984397419840b1939143804373414031)) = box27679_2_gram57_run0 := by decide +kernel

private def box27679_2_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram57_run0.bind (run row27679Orientation.signs 12 0xa175a17475837581a471a45185a7a187a175a854a4538543))).map Grid.toRows)
private def box27679_2_gram57_run32 : Option (Grid 12) := box27679_2_gram57_run32Rows.map Grid.ofRows
private theorem box27679_2_gram57_run32_eq : (box27679_2_gram57_run0.bind (run row27679Orientation.signs 12 0xa175a17475837581a471a45185a7a187a175a854a4538543)) = box27679_2_gram57_run32 := by decide +kernel

private theorem box27679_2_gram57_run : box27679_2_gram55_right.bind (run row27679Orientation.signs 44 0xa175a17475837581a471a45185a7a187a175a854a453854375815481847185ba75baa8b7a387b543b7815481a8b785a7a897b384b18481939843b781847198418541a397b1848193984397419840b1939143804373414031) = box27679_2_gram57_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0xa175a17475837581a471a45185a7a187a175a854a453854375815481847185ba75baa8b7a387b543b7815481a8b785a7a897b384b18481939843b781847198418541a397b1848193984397419840b1939143804373414031 box27679_2_gram57_run0_eq (box27679_2_gram57_run32_eq)

def box27679_2_gram57 : Tree 12 := .close 44 0xa175a17475837581a471a45185a7a187a175a854a453854375815481847185ba75baa8b7a387b543b7815481a8b785a7a897b384b18481939843b781847198418541a397b1848193984397419840b1939143804373414031
private theorem box27679_2_gram57_checked : box27679_2_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram55_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram57_run (by decide +kernel)

def box27679_2_gram55 : Tree 12 := .split 2 0x82717541 3 4 (103244077464414) box27679_2_gram56 box27679_2_gram57
private theorem box27679_2_gram55_checked : box27679_2_gram55.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram54_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram55_run box27679_2_gram55_left_eq box27679_2_gram55_right_eq box27679_2_gram56_checked box27679_2_gram57_checked

private theorem box27679_2_gram58_run : box27679_2_gram54_right.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram54_right :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram54_right

private def box27679_2_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram54_right 0 0 3 4 (103244077464414) false).map Grid.toRows)
private def box27679_2_gram58_left : Option (Grid 12) := box27679_2_gram58_leftRows.map Grid.ofRows
private theorem box27679_2_gram58_left_eq : splitChild? row27679Orientation.signs box27679_2_gram54_right 0 0 3 4 (103244077464414) false = box27679_2_gram58_left := by decide +kernel

private def box27679_2_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram54_right 0 0 3 4 (103244077464414) true).map Grid.toRows)
private def box27679_2_gram58_right : Option (Grid 12) := box27679_2_gram58_rightRows.map Grid.ofRows
private theorem box27679_2_gram58_right_eq : splitChild? row27679Orientation.signs box27679_2_gram54_right 0 0 3 4 (103244077464414) true = box27679_2_gram58_right := by decide +kernel

private def box27679_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram58_left.bind (run row27679Orientation.signs 24 0x54838543548185baa863a653864386b963b9a3b8a897a3979843b643b54397419840b384b36491438043734164315431))).map Grid.toRows)
private def box27679_2_gram59_run0 : Option (Grid 12) := box27679_2_gram59_run0Rows.map Grid.ofRows
private theorem box27679_2_gram59_run0_eq : (box27679_2_gram58_left.bind (run row27679Orientation.signs 24 0x54838543548185baa863a653864386b963b9a3b8a897a3979843b643b54397419840b384b36491438043734164315431)) = box27679_2_gram59_run0 := by decide +kernel

private theorem box27679_2_gram59_run : box27679_2_gram58_left.bind (run row27679Orientation.signs 24 0x54838543548185baa863a653864386b963b9a3b8a897a3979843b643b54397419840b384b36491438043734164315431) = box27679_2_gram59_run0 :=
  box27679_2_gram59_run0_eq

def box27679_2_gram59 : Tree 12 := .close 24 0x54838543548185baa863a653864386b963b9a3b8a897a3979843b643b54397419840b384b36491438043734164315431
private theorem box27679_2_gram59_checked : box27679_2_gram59.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram58_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram59_run (by decide +kernel)

private def box27679_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram58_right.bind (run row27679Orientation.signs 32 0x972092a692a3a6537031a940a487a387a08773855384a3547054845385437581548185bab58475a15481a451a05185baa387a187b5845481a871854185baa1b8a8b7b184b78181939843b543547197419840b384b184b19375639143904380435043734170414031))).map Grid.toRows)
private def box27679_2_gram60_run0 : Option (Grid 12) := box27679_2_gram60_run0Rows.map Grid.ofRows
private theorem box27679_2_gram60_run0_eq : (box27679_2_gram58_right.bind (run row27679Orientation.signs 32 0x972092a692a3a6537031a940a487a387a08773855384a3547054845385437581548185bab58475a15481a451a05185baa387a187b5845481a871854185baa1b8a8b7b184b78181939843b543547197419840b384b184b19375639143904380435043734170414031)) = box27679_2_gram60_run0 := by decide +kernel

private def box27679_2_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram60_run0.bind (run row27679Orientation.signs 20 0x972092a692a3a6537031a940a487a387a08773855384a3547054845385437581548185bab58475a1))).map Grid.toRows)
private def box27679_2_gram60_run32 : Option (Grid 12) := box27679_2_gram60_run32Rows.map Grid.ofRows
private theorem box27679_2_gram60_run32_eq : (box27679_2_gram60_run0.bind (run row27679Orientation.signs 20 0x972092a692a3a6537031a940a487a387a08773855384a3547054845385437581548185bab58475a1)) = box27679_2_gram60_run32 := by decide +kernel

private theorem box27679_2_gram60_run : box27679_2_gram58_right.bind (run row27679Orientation.signs 52 0x972092a692a3a6537031a940a487a387a08773855384a3547054845385437581548185bab58475a15481a451a05185baa387a187b5845481a871854185baa1b8a8b7b184b78181939843b543547197419840b384b184b19375639143904380435043734170414031) = box27679_2_gram60_run32 :=
  run_from_eq row27679Orientation.signs 32 20 0x972092a692a3a6537031a940a487a387a08773855384a3547054845385437581548185bab58475a15481a451a05185baa387a187b5845481a871854185baa1b8a8b7b184b78181939843b543547197419840b384b184b19375639143904380435043734170414031 box27679_2_gram60_run0_eq (box27679_2_gram60_run32_eq)

def box27679_2_gram60 : Tree 12 := .close 52 0x972092a692a3a6537031a940a487a387a08773855384a3547054845385437581548185bab58475a15481a451a05185baa387a187b5845481a871854185baa1b8a8b7b184b78181939843b543547197419840b384b184b19375639143904380435043734170414031
private theorem box27679_2_gram60_checked : box27679_2_gram60.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram58_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram60_run (by decide +kernel)

def box27679_2_gram58 : Tree 12 := .split 0 0x0 3 4 (103244077464414) box27679_2_gram59 box27679_2_gram60
private theorem box27679_2_gram58_checked : box27679_2_gram58.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram54_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram58_run box27679_2_gram58_left_eq box27679_2_gram58_right_eq box27679_2_gram59_checked box27679_2_gram60_checked

def box27679_2_gram54 : Tree 12 := .split 1 0xb384 1 7 (-80113272209722) box27679_2_gram55 box27679_2_gram58
private theorem box27679_2_gram54_checked : box27679_2_gram54.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram52_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram54_run box27679_2_gram54_left_eq box27679_2_gram54_right_eq box27679_2_gram55_checked box27679_2_gram58_checked

def box27679_2_gram52 : Tree 12 := .split 0 0x0 3 4 (82913654785435) box27679_2_gram53 box27679_2_gram54
private theorem box27679_2_gram52_checked : box27679_2_gram52.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram51_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram52_run box27679_2_gram52_left_eq box27679_2_gram52_right_eq box27679_2_gram53_checked box27679_2_gram54_checked

private theorem box27679_2_gram61_run : box27679_2_gram51_right.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram51_right :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram51_right

private def box27679_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram51_right 0 0 3 4 (82913654785435) false).map Grid.toRows)
private def box27679_2_gram61_left : Option (Grid 12) := box27679_2_gram61_leftRows.map Grid.ofRows
private theorem box27679_2_gram61_left_eq : splitChild? row27679Orientation.signs box27679_2_gram51_right 0 0 3 4 (82913654785435) false = box27679_2_gram61_left := by decide +kernel

private def box27679_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram51_right 0 0 3 4 (82913654785435) true).map Grid.toRows)
private def box27679_2_gram61_right : Option (Grid 12) := box27679_2_gram61_rightRows.map Grid.ofRows
private theorem box27679_2_gram61_right_eq : splitChild? row27679Orientation.signs box27679_2_gram51_right 0 0 3 4 (82913654785435) true = box27679_2_gram61_right := by decide +kernel

private def box27679_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram61_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431))).map Grid.toRows)
private def box27679_2_gram62_run0 : Option (Grid 12) := box27679_2_gram62_run0Rows.map Grid.ofRows
private theorem box27679_2_gram62_run0_eq : (box27679_2_gram61_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431)) = box27679_2_gram62_run0 := by decide +kernel

private theorem box27679_2_gram62_run : box27679_2_gram61_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431) = box27679_2_gram62_run0 :=
  box27679_2_gram62_run0_eq

def box27679_2_gram62 : Tree 12 := .close 7 0x319663b46194b384b64391436431
private theorem box27679_2_gram62_checked : box27679_2_gram62.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram61_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram62_run (by decide +kernel)

private def box27679_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram61_right.bind (run row27679Orientation.signs 2 0xb3844031))).map Grid.toRows)
private def box27679_2_gram63_run0 : Option (Grid 12) := box27679_2_gram63_run0Rows.map Grid.ofRows
private theorem box27679_2_gram63_run0_eq : (box27679_2_gram61_right.bind (run row27679Orientation.signs 2 0xb3844031)) = box27679_2_gram63_run0 := by decide +kernel

private theorem box27679_2_gram63_run : box27679_2_gram61_right.bind (run row27679Orientation.signs 2 0xb3844031) = box27679_2_gram63_run0 :=
  box27679_2_gram63_run0_eq

private def box27679_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram63_run0 0 0 1 7 (-37206777352498) false).map Grid.toRows)
private def box27679_2_gram63_left : Option (Grid 12) := box27679_2_gram63_leftRows.map Grid.ofRows
private theorem box27679_2_gram63_left_eq : splitChild? row27679Orientation.signs box27679_2_gram63_run0 0 0 1 7 (-37206777352498) false = box27679_2_gram63_left := by decide +kernel

private def box27679_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram63_run0 0 0 1 7 (-37206777352498) true).map Grid.toRows)
private def box27679_2_gram63_right : Option (Grid 12) := box27679_2_gram63_rightRows.map Grid.ofRows
private theorem box27679_2_gram63_right_eq : splitChild? row27679Orientation.signs box27679_2_gram63_run0 0 0 1 7 (-37206777352498) true = box27679_2_gram63_right := by decide +kernel

private def box27679_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram63_left.bind (run row27679Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27679_2_gram64_run0 : Option (Grid 12) := box27679_2_gram64_run0Rows.map Grid.ofRows
private theorem box27679_2_gram64_run0_eq : (box27679_2_gram63_left.bind (run row27679Orientation.signs 1 0x8271)) = box27679_2_gram64_run0 := by decide +kernel

private theorem box27679_2_gram64_run : box27679_2_gram63_left.bind (run row27679Orientation.signs 1 0x8271) = box27679_2_gram64_run0 :=
  box27679_2_gram64_run0_eq

private def box27679_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram64_run0 0 0 3 4 (103244077464414) false).map Grid.toRows)
private def box27679_2_gram64_left : Option (Grid 12) := box27679_2_gram64_leftRows.map Grid.ofRows
private theorem box27679_2_gram64_left_eq : splitChild? row27679Orientation.signs box27679_2_gram64_run0 0 0 3 4 (103244077464414) false = box27679_2_gram64_left := by decide +kernel

private def box27679_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram64_run0 0 0 3 4 (103244077464414) true).map Grid.toRows)
private def box27679_2_gram64_right : Option (Grid 12) := box27679_2_gram64_rightRows.map Grid.ofRows
private theorem box27679_2_gram64_right_eq : splitChild? row27679Orientation.signs box27679_2_gram64_run0 0 0 3 4 (103244077464414) true = box27679_2_gram64_right := by decide +kernel

private def box27679_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram64_left.bind (run row27679Orientation.signs 30 0x6072768170816081805185ba86b9a8b7619464b381939843b643b5435043b7819840b740b194b384b084b36464935493b193b0839143804370416431))).map Grid.toRows)
private def box27679_2_gram65_run0 : Option (Grid 12) := box27679_2_gram65_run0Rows.map Grid.ofRows
private theorem box27679_2_gram65_run0_eq : (box27679_2_gram64_left.bind (run row27679Orientation.signs 30 0x6072768170816081805185ba86b9a8b7619464b381939843b643b5435043b7819840b740b194b384b084b36464935493b193b0839143804370416431)) = box27679_2_gram65_run0 := by decide +kernel

private theorem box27679_2_gram65_run : box27679_2_gram64_left.bind (run row27679Orientation.signs 30 0x6072768170816081805185ba86b9a8b7619464b381939843b643b5435043b7819840b740b194b384b084b36464935493b193b0839143804370416431) = box27679_2_gram65_run0 :=
  box27679_2_gram65_run0_eq

def box27679_2_gram65 : Tree 12 := .close 30 0x6072768170816081805185ba86b9a8b7619464b381939843b643b5435043b7819840b740b194b384b084b36464935493b193b0839143804370416431
private theorem box27679_2_gram65_checked : box27679_2_gram65.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram64_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram65_run (by decide +kernel)

private def box27679_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram64_right.bind (run row27679Orientation.signs 32 0xb781b76176216180218082707620861086b9b1758175b5847054985360727062b781768175815481708150818051754185ba86b9a8b7b1849843b643b5435043b78154818471854185baa8b7b384b18481939843b7818471b18481939843b5436043957197419840b3846493b1936193914380434031))).map Grid.toRows)
private def box27679_2_gram66_run0 : Option (Grid 12) := box27679_2_gram66_run0Rows.map Grid.ofRows
private theorem box27679_2_gram66_run0_eq : (box27679_2_gram64_right.bind (run row27679Orientation.signs 32 0xb781b76176216180218082707620861086b9b1758175b5847054985360727062b781768175815481708150818051754185ba86b9a8b7b1849843b643b5435043b78154818471854185baa8b7b384b18481939843b7818471b18481939843b5436043957197419840b3846493b1936193914380434031)) = box27679_2_gram66_run0 := by decide +kernel

private def box27679_2_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram66_run0.bind (run row27679Orientation.signs 27 0xb781b76176216180218082707620861086b9b1758175b5847054985360727062b781768175815481708150818051754185ba86b9a8b7))).map Grid.toRows)
private def box27679_2_gram66_run32 : Option (Grid 12) := box27679_2_gram66_run32Rows.map Grid.ofRows
private theorem box27679_2_gram66_run32_eq : (box27679_2_gram66_run0.bind (run row27679Orientation.signs 27 0xb781b76176216180218082707620861086b9b1758175b5847054985360727062b781768175815481708150818051754185ba86b9a8b7)) = box27679_2_gram66_run32 := by decide +kernel

private theorem box27679_2_gram66_run : box27679_2_gram64_right.bind (run row27679Orientation.signs 59 0xb781b76176216180218082707620861086b9b1758175b5847054985360727062b781768175815481708150818051754185ba86b9a8b7b1849843b643b5435043b78154818471854185baa8b7b384b18481939843b7818471b18481939843b5436043957197419840b3846493b1936193914380434031) = box27679_2_gram66_run32 :=
  run_from_eq row27679Orientation.signs 32 27 0xb781b76176216180218082707620861086b9b1758175b5847054985360727062b781768175815481708150818051754185ba86b9a8b7b1849843b643b5435043b78154818471854185baa8b7b384b18481939843b7818471b18481939843b5436043957197419840b3846493b1936193914380434031 box27679_2_gram66_run0_eq (box27679_2_gram66_run32_eq)

def box27679_2_gram66 : Tree 12 := .close 59 0xb781b76176216180218082707620861086b9b1758175b5847054985360727062b781768175815481708150818051754185ba86b9a8b7b1849843b643b5435043b78154818471854185baa8b7b384b18481939843b7818471b18481939843b5436043957197419840b3846493b1936193914380434031
private theorem box27679_2_gram66_checked : box27679_2_gram66.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram64_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram66_run (by decide +kernel)

def box27679_2_gram64 : Tree 12 := .split 1 0x8271 3 4 (103244077464414) box27679_2_gram65 box27679_2_gram66
private theorem box27679_2_gram64_checked : box27679_2_gram64.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram63_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram64_run box27679_2_gram64_left_eq box27679_2_gram64_right_eq box27679_2_gram65_checked box27679_2_gram66_checked

private def box27679_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram63_right.bind (run row27679Orientation.signs 22 0x80318175758185718051754185ba5084b543548185baa8b7b543b781b740b140b384b084b174b08380438471))).map Grid.toRows)
private def box27679_2_gram67_run0 : Option (Grid 12) := box27679_2_gram67_run0Rows.map Grid.ofRows
private theorem box27679_2_gram67_run0_eq : (box27679_2_gram63_right.bind (run row27679Orientation.signs 22 0x80318175758185718051754185ba5084b543548185baa8b7b543b781b740b140b384b084b174b08380438471)) = box27679_2_gram67_run0 := by decide +kernel

private theorem box27679_2_gram67_run : box27679_2_gram63_right.bind (run row27679Orientation.signs 22 0x80318175758185718051754185ba5084b543548185baa8b7b543b781b740b140b384b084b174b08380438471) = box27679_2_gram67_run0 :=
  box27679_2_gram67_run0_eq

def box27679_2_gram67 : Tree 12 := .close 22 0x80318175758185718051754185ba5084b543548185baa8b7b543b781b740b140b384b084b174b08380438471
private theorem box27679_2_gram67_checked : box27679_2_gram67.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram63_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram67_run (by decide +kernel)

def box27679_2_gram63 : Tree 12 := .split 2 0xb3844031 1 7 (-37206777352498) box27679_2_gram64 box27679_2_gram67
private theorem box27679_2_gram63_checked : box27679_2_gram63.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram61_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram63_run box27679_2_gram63_left_eq box27679_2_gram63_right_eq box27679_2_gram64_checked box27679_2_gram67_checked

def box27679_2_gram61 : Tree 12 := .split 0 0x0 3 4 (82913654785435) box27679_2_gram62 box27679_2_gram63
private theorem box27679_2_gram61_checked : box27679_2_gram61.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram51_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram61_run box27679_2_gram61_left_eq box27679_2_gram61_right_eq box27679_2_gram62_checked box27679_2_gram63_checked

def box27679_2_gram51 : Tree 12 := .split 3 0x549364315431 1 7 (-58660024781110) box27679_2_gram52 box27679_2_gram61
theorem box27679_2_gram51_checked : box27679_2_gram51.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram50_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram51_run box27679_2_gram51_left_eq box27679_2_gram51_right_eq box27679_2_gram52_checked box27679_2_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
