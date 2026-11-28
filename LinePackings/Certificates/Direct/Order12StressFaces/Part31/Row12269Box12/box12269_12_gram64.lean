module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box12.Bounds

/-! # Gram checks for row 12269 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12269_12_gram64_run : box12269_12_gram0_right.bind (run row12269Orientation.signs 0 0x0) = box12269_12_gram0_right :=
  run_from_zero row12269Orientation.signs 0 box12269_12_gram0_right

private def box12269_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram0_right 0 0 2 3 (90789704913072) false).map Grid.toRows)
private def box12269_12_gram64_left : Option (Grid 12) := box12269_12_gram64_leftRows.map Grid.ofRows
private theorem box12269_12_gram64_left_eq : splitChild? row12269Orientation.signs box12269_12_gram0_right 0 0 2 3 (90789704913072) false = box12269_12_gram64_left := by decide +kernel

private def box12269_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram0_right 0 0 2 3 (90789704913072) true).map Grid.toRows)
private def box12269_12_gram64_right : Option (Grid 12) := box12269_12_gram64_rightRows.map Grid.ofRows
private theorem box12269_12_gram64_right_eq : splitChild? row12269Orientation.signs box12269_12_gram0_right 0 0 2 3 (90789704913072) true = box12269_12_gram64_right := by decide +kernel

private def box12269_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram64_left.bind (run row12269Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12269_12_gram65_run0 : Option (Grid 12) := box12269_12_gram65_run0Rows.map Grid.ofRows
private theorem box12269_12_gram65_run0_eq : (box12269_12_gram64_left.bind (run row12269Orientation.signs 1 0x6032)) = box12269_12_gram65_run0 := by decide +kernel

private theorem box12269_12_gram65_run : box12269_12_gram64_left.bind (run row12269Orientation.signs 1 0x6032) = box12269_12_gram65_run0 :=
  box12269_12_gram65_run0_eq

private def box12269_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram65_run0 0 0 2 8 (-90789704607015) false).map Grid.toRows)
private def box12269_12_gram65_left : Option (Grid 12) := box12269_12_gram65_leftRows.map Grid.ofRows
private theorem box12269_12_gram65_left_eq : splitChild? row12269Orientation.signs box12269_12_gram65_run0 0 0 2 8 (-90789704607015) false = box12269_12_gram65_left := by decide +kernel

private def box12269_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram65_run0 0 0 2 8 (-90789704607015) true).map Grid.toRows)
private def box12269_12_gram65_right : Option (Grid 12) := box12269_12_gram65_rightRows.map Grid.ofRows
private theorem box12269_12_gram65_right_eq : splitChild? row12269Orientation.signs box12269_12_gram65_run0 0 0 2 8 (-90789704607015) true = box12269_12_gram65_right := by decide +kernel

private def box12269_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram65_left.bind (run row12269Orientation.signs 32 0x327672b1b1828130816280628632b132613260322130612032b8b38682b5b285b682863232b8b386b682863232b8b38682b5b285b682863232b8b38682b5b285b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682b652863282b5b2856582863282b5b285))).map Grid.toRows)
private def box12269_12_gram66_run0 : Option (Grid 12) := box12269_12_gram66_run0Rows.map Grid.ofRows
private theorem box12269_12_gram66_run0_eq : (box12269_12_gram65_left.bind (run row12269Orientation.signs 32 0x327672b1b1828130816280628632b132613260322130612032b8b38682b5b285b682863232b8b386b682863232b8b38682b5b285b682863232b8b38682b5b285b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682b652863282b5b2856582863282b5b285)) = box12269_12_gram66_run0 := by decide +kernel

private def box12269_12_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram66_run0.bind (run row12269Orientation.signs 27 0x327672b1b1828130816280628632b132613260322130612032b8b38682b5b285b682863232b8b386b682863232b8b38682b5b285b682))).map Grid.toRows)
private def box12269_12_gram66_run32 : Option (Grid 12) := box12269_12_gram66_run32Rows.map Grid.ofRows
private theorem box12269_12_gram66_run32_eq : (box12269_12_gram66_run0.bind (run row12269Orientation.signs 27 0x327672b1b1828130816280628632b132613260322130612032b8b38682b5b285b682863232b8b386b682863232b8b38682b5b285b682)) = box12269_12_gram66_run32 := by decide +kernel

private theorem box12269_12_gram66_run : box12269_12_gram65_left.bind (run row12269Orientation.signs 59 0x327672b1b1828130816280628632b132613260322130612032b8b38682b5b285b682863232b8b386b682863232b8b38682b5b285b682863232b8b38682b5b285b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682b652863282b5b2856582863282b5b285) = box12269_12_gram66_run32 :=
  run_from_eq row12269Orientation.signs 32 27 0x327672b1b1828130816280628632b132613260322130612032b8b38682b5b285b682863232b8b386b682863232b8b38682b5b285b682863232b8b38682b5b285b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682b652863282b5b2856582863282b5b285 box12269_12_gram66_run0_eq (box12269_12_gram66_run32_eq)

def box12269_12_gram66 : Tree 12 := .close 59 0x327672b1b1828130816280628632b132613260322130612032b8b38682b5b285b682863232b8b386b682863232b8b38682b5b285b682863232b8b38682b5b285b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682b652863282b5b2856582863282b5b285
private theorem box12269_12_gram66_checked : box12269_12_gram66.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram66_run (by decide +kernel)

private def box12269_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram65_right.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_12_gram67_run0 : Option (Grid 12) := box12269_12_gram67_run0Rows.map Grid.ofRows
private theorem box12269_12_gram67_run0_eq : (box12269_12_gram65_right.bind (run row12269Orientation.signs 1 0xb285)) = box12269_12_gram67_run0 := by decide +kernel

private theorem box12269_12_gram67_run : box12269_12_gram65_right.bind (run row12269Orientation.signs 1 0xb285) = box12269_12_gram67_run0 :=
  box12269_12_gram67_run0_eq

private def box12269_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram67_run0 0 0 3 6 (163089952817594) false).map Grid.toRows)
private def box12269_12_gram67_left : Option (Grid 12) := box12269_12_gram67_leftRows.map Grid.ofRows
private theorem box12269_12_gram67_left_eq : splitChild? row12269Orientation.signs box12269_12_gram67_run0 0 0 3 6 (163089952817594) false = box12269_12_gram67_left := by decide +kernel

private def box12269_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram67_run0 0 0 3 6 (163089952817594) true).map Grid.toRows)
private def box12269_12_gram67_right : Option (Grid 12) := box12269_12_gram67_rightRows.map Grid.ofRows
private theorem box12269_12_gram67_right_eq : splitChild? row12269Orientation.signs box12269_12_gram67_run0 0 0 3 6 (163089952817594) true = box12269_12_gram67_right := by decide +kernel

private def box12269_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram67_left.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_12_gram68_run0 : Option (Grid 12) := box12269_12_gram68_run0Rows.map Grid.ofRows
private theorem box12269_12_gram68_run0_eq : (box12269_12_gram67_left.bind (run row12269Orientation.signs 1 0x6130)) = box12269_12_gram68_run0 := by decide +kernel

private theorem box12269_12_gram68_run : box12269_12_gram67_left.bind (run row12269Orientation.signs 1 0x6130) = box12269_12_gram68_run0 :=
  box12269_12_gram68_run0_eq

private def box12269_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram68_run0 0 0 2 3 (58688933198765) false).map Grid.toRows)
private def box12269_12_gram68_left : Option (Grid 12) := box12269_12_gram68_leftRows.map Grid.ofRows
private theorem box12269_12_gram68_left_eq : splitChild? row12269Orientation.signs box12269_12_gram68_run0 0 0 2 3 (58688933198765) false = box12269_12_gram68_left := by decide +kernel

private def box12269_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram68_run0 0 0 2 3 (58688933198765) true).map Grid.toRows)
private def box12269_12_gram68_right : Option (Grid 12) := box12269_12_gram68_rightRows.map Grid.ofRows
private theorem box12269_12_gram68_right_eq : splitChild? row12269Orientation.signs box12269_12_gram68_run0 0 0 2 3 (58688933198765) true = box12269_12_gram68_right := by decide +kernel

private def box12269_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram68_left.bind (run row12269Orientation.signs 17 0xb285b283b39293828231213032109286218392638163936261308620863260322130))).map Grid.toRows)
private def box12269_12_gram69_run0 : Option (Grid 12) := box12269_12_gram69_run0Rows.map Grid.ofRows
private theorem box12269_12_gram69_run0_eq : (box12269_12_gram68_left.bind (run row12269Orientation.signs 17 0xb285b283b39293828231213032109286218392638163936261308620863260322130)) = box12269_12_gram69_run0 := by decide +kernel

private theorem box12269_12_gram69_run : box12269_12_gram68_left.bind (run row12269Orientation.signs 17 0xb285b283b39293828231213032109286218392638163936261308620863260322130) = box12269_12_gram69_run0 :=
  box12269_12_gram69_run0_eq

def box12269_12_gram69 : Tree 12 := .close 17 0xb285b283b39293828231213032109286218392638163936261308620863260322130
private theorem box12269_12_gram69_checked : box12269_12_gram69.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram69_run (by decide +kernel)

private def box12269_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram68_right.bind (run row12269Orientation.signs 10 0x3210218381628673872172638162863261322130))).map Grid.toRows)
private def box12269_12_gram70_run0 : Option (Grid 12) := box12269_12_gram70_run0Rows.map Grid.ofRows
private theorem box12269_12_gram70_run0_eq : (box12269_12_gram68_right.bind (run row12269Orientation.signs 10 0x3210218381628673872172638162863261322130)) = box12269_12_gram70_run0 := by decide +kernel

private theorem box12269_12_gram70_run : box12269_12_gram68_right.bind (run row12269Orientation.signs 10 0x3210218381628673872172638162863261322130) = box12269_12_gram70_run0 :=
  box12269_12_gram70_run0_eq

def box12269_12_gram70 : Tree 12 := .close 10 0x3210218381628673872172638162863261322130
private theorem box12269_12_gram70_checked : box12269_12_gram70.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram70_run (by decide +kernel)

def box12269_12_gram68 : Tree 12 := .split 1 0x6130 2 3 (58688933198765) box12269_12_gram69 box12269_12_gram70
private theorem box12269_12_gram68_checked : box12269_12_gram68.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram68_run box12269_12_gram68_left_eq box12269_12_gram68_right_eq box12269_12_gram69_checked box12269_12_gram70_checked

private def box12269_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram67_right.bind (run row12269Orientation.signs 8 0x62808260863086206083806260328630))).map Grid.toRows)
private def box12269_12_gram71_run0 : Option (Grid 12) := box12269_12_gram71_run0Rows.map Grid.ofRows
private theorem box12269_12_gram71_run0_eq : (box12269_12_gram67_right.bind (run row12269Orientation.signs 8 0x62808260863086206083806260328630)) = box12269_12_gram71_run0 := by decide +kernel

private theorem box12269_12_gram71_run : box12269_12_gram67_right.bind (run row12269Orientation.signs 8 0x62808260863086206083806260328630) = box12269_12_gram71_run0 :=
  box12269_12_gram71_run0_eq

def box12269_12_gram71 : Tree 12 := .close 8 0x62808260863086206083806260328630
private theorem box12269_12_gram71_checked : box12269_12_gram71.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram71_run (by decide +kernel)

def box12269_12_gram67 : Tree 12 := .split 1 0xb285 3 6 (163089952817594) box12269_12_gram68 box12269_12_gram71
private theorem box12269_12_gram67_checked : box12269_12_gram67.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram65_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram67_run box12269_12_gram67_left_eq box12269_12_gram67_right_eq box12269_12_gram68_checked box12269_12_gram71_checked

def box12269_12_gram65 : Tree 12 := .split 1 0x6032 2 8 (-90789704607015) box12269_12_gram66 box12269_12_gram67
private theorem box12269_12_gram65_checked : box12269_12_gram65.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram64_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram65_run box12269_12_gram65_left_eq box12269_12_gram65_right_eq box12269_12_gram66_checked box12269_12_gram67_checked

private def box12269_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram64_right.bind (run row12269Orientation.signs 18 0x6132703272612130b3989362713272616132321021303210213061203210213032102130))).map Grid.toRows)
private def box12269_12_gram72_run0 : Option (Grid 12) := box12269_12_gram72_run0Rows.map Grid.ofRows
private theorem box12269_12_gram72_run0_eq : (box12269_12_gram64_right.bind (run row12269Orientation.signs 18 0x6132703272612130b3989362713272616132321021303210213061203210213032102130)) = box12269_12_gram72_run0 := by decide +kernel

private theorem box12269_12_gram72_run : box12269_12_gram64_right.bind (run row12269Orientation.signs 18 0x6132703272612130b3989362713272616132321021303210213061203210213032102130) = box12269_12_gram72_run0 :=
  box12269_12_gram72_run0_eq

private def box12269_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram72_run0 0 0 2 8 (-85606539237541) false).map Grid.toRows)
private def box12269_12_gram72_left : Option (Grid 12) := box12269_12_gram72_leftRows.map Grid.ofRows
private theorem box12269_12_gram72_left_eq : splitChild? row12269Orientation.signs box12269_12_gram72_run0 0 0 2 8 (-85606539237541) false = box12269_12_gram72_left := by decide +kernel

private def box12269_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram72_run0 0 0 2 8 (-85606539237541) true).map Grid.toRows)
private def box12269_12_gram72_right : Option (Grid 12) := box12269_12_gram72_rightRows.map Grid.ofRows
private theorem box12269_12_gram72_right_eq : splitChild? row12269Orientation.signs box12269_12_gram72_run0 0 0 2 8 (-85606539237541) true = box12269_12_gram72_right := by decide +kernel

private def box12269_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram72_left.bind (run row12269Orientation.signs 10 0x217371b2b1828162863282b5b285b18382318120))).map Grid.toRows)
private def box12269_12_gram73_run0 : Option (Grid 12) := box12269_12_gram73_run0Rows.map Grid.ofRows
private theorem box12269_12_gram73_run0_eq : (box12269_12_gram72_left.bind (run row12269Orientation.signs 10 0x217371b2b1828162863282b5b285b18382318120)) = box12269_12_gram73_run0 := by decide +kernel

private theorem box12269_12_gram73_run : box12269_12_gram72_left.bind (run row12269Orientation.signs 10 0x217371b2b1828162863282b5b285b18382318120) = box12269_12_gram73_run0 :=
  box12269_12_gram73_run0_eq

def box12269_12_gram73 : Tree 12 := .close 10 0x217371b2b1828162863282b5b285b18382318120
private theorem box12269_12_gram73_checked : box12269_12_gram73.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram73_run (by decide +kernel)

private def box12269_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram72_right.bind (run row12269Orientation.signs 13 0x217371b2b18281627261b285b183867382737132872181708730))).map Grid.toRows)
private def box12269_12_gram74_run0 : Option (Grid 12) := box12269_12_gram74_run0Rows.map Grid.ofRows
private theorem box12269_12_gram74_run0_eq : (box12269_12_gram72_right.bind (run row12269Orientation.signs 13 0x217371b2b18281627261b285b183867382737132872181708730)) = box12269_12_gram74_run0 := by decide +kernel

private theorem box12269_12_gram74_run : box12269_12_gram72_right.bind (run row12269Orientation.signs 13 0x217371b2b18281627261b285b183867382737132872181708730) = box12269_12_gram74_run0 :=
  box12269_12_gram74_run0_eq

def box12269_12_gram74 : Tree 12 := .close 13 0x217371b2b18281627261b285b183867382737132872181708730
private theorem box12269_12_gram74_checked : box12269_12_gram74.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram74_run (by decide +kernel)

def box12269_12_gram72 : Tree 12 := .split 18 0x6132703272612130b3989362713272616132321021303210213061203210213032102130 2 8 (-85606539237541) box12269_12_gram73 box12269_12_gram74
private theorem box12269_12_gram72_checked : box12269_12_gram72.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram64_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram72_run box12269_12_gram72_left_eq box12269_12_gram72_right_eq box12269_12_gram73_checked box12269_12_gram74_checked

def box12269_12_gram64 : Tree 12 := .split 0 0x0 2 3 (90789704913072) box12269_12_gram65 box12269_12_gram72
theorem box12269_12_gram64_checked : box12269_12_gram64.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram64_run box12269_12_gram64_left_eq box12269_12_gram64_right_eq box12269_12_gram65_checked box12269_12_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
