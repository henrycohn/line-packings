module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

/-! # Gram checks for row 11663 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_15_gram63_run : box11663_15_gram62_left.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram62_left :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram62_left

private def box11663_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram62_left 0 0 8 11 (-72610256770087) false).map Grid.toRows)
private def box11663_15_gram63_left : Option (Grid 12) := box11663_15_gram63_leftRows.map Grid.ofRows
private theorem box11663_15_gram63_left_eq : splitChild? row11663Orientation.signs box11663_15_gram62_left 0 0 8 11 (-72610256770087) false = box11663_15_gram63_left := by decide +kernel

private def box11663_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram62_left 0 0 8 11 (-72610256770087) true).map Grid.toRows)
private def box11663_15_gram63_right : Option (Grid 12) := box11663_15_gram63_rightRows.map Grid.ofRows
private theorem box11663_15_gram63_right_eq : splitChild? row11663Orientation.signs box11663_15_gram62_left 0 0 8 11 (-72610256770087) true = box11663_15_gram63_right := by decide +kernel

private def box11663_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram63_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_15_gram64_run0 : Option (Grid 12) := box11663_15_gram64_run0Rows.map Grid.ofRows
private theorem box11663_15_gram64_run0_eq : (box11663_15_gram63_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_15_gram64_run0 := by decide +kernel

private theorem box11663_15_gram64_run : box11663_15_gram63_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_15_gram64_run0 :=
  box11663_15_gram64_run0_eq

private def box11663_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram64_run0 0 0 0 11 (108850583747741) false).map Grid.toRows)
private def box11663_15_gram64_left : Option (Grid 12) := box11663_15_gram64_leftRows.map Grid.ofRows
private theorem box11663_15_gram64_left_eq : splitChild? row11663Orientation.signs box11663_15_gram64_run0 0 0 0 11 (108850583747741) false = box11663_15_gram64_left := by decide +kernel

private def box11663_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram64_run0 0 0 0 11 (108850583747741) true).map Grid.toRows)
private def box11663_15_gram64_right : Option (Grid 12) := box11663_15_gram64_rightRows.map Grid.ofRows
private theorem box11663_15_gram64_right_eq : splitChild? row11663Orientation.signs box11663_15_gram64_run0 0 0 0 11 (108850583747741) true = box11663_15_gram64_right := by decide +kernel

private def box11663_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram64_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_15_gram65_run0 : Option (Grid 12) := box11663_15_gram65_run0Rows.map Grid.ofRows
private theorem box11663_15_gram65_run0_eq : (box11663_15_gram64_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_15_gram65_run0 := by decide +kernel

private theorem box11663_15_gram65_run : box11663_15_gram64_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_15_gram65_run0 :=
  box11663_15_gram65_run0_eq

private def box11663_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram65_run0 0 0 3 11 (52354182665581) false).map Grid.toRows)
private def box11663_15_gram65_left : Option (Grid 12) := box11663_15_gram65_leftRows.map Grid.ofRows
private theorem box11663_15_gram65_left_eq : splitChild? row11663Orientation.signs box11663_15_gram65_run0 0 0 3 11 (52354182665581) false = box11663_15_gram65_left := by decide +kernel

private def box11663_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram65_run0 0 0 3 11 (52354182665581) true).map Grid.toRows)
private def box11663_15_gram65_right : Option (Grid 12) := box11663_15_gram65_rightRows.map Grid.ofRows
private theorem box11663_15_gram65_right_eq : splitChild? row11663Orientation.signs box11663_15_gram65_run0 0 0 3 11 (52354182665581) true = box11663_15_gram65_right := by decide +kernel

private def box11663_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram65_left.bind (run row11663Orientation.signs 5 0xb26332b0b26332b0b130))).map Grid.toRows)
private def box11663_15_gram66_run0 : Option (Grid 12) := box11663_15_gram66_run0Rows.map Grid.ofRows
private theorem box11663_15_gram66_run0_eq : (box11663_15_gram65_left.bind (run row11663Orientation.signs 5 0xb26332b0b26332b0b130)) = box11663_15_gram66_run0 := by decide +kernel

private theorem box11663_15_gram66_run : box11663_15_gram65_left.bind (run row11663Orientation.signs 5 0xb26332b0b26332b0b130) = box11663_15_gram66_run0 :=
  box11663_15_gram66_run0_eq

private def box11663_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram66_run0 0 0 8 11 (-93977199178330) false).map Grid.toRows)
private def box11663_15_gram66_left : Option (Grid 12) := box11663_15_gram66_leftRows.map Grid.ofRows
private theorem box11663_15_gram66_left_eq : splitChild? row11663Orientation.signs box11663_15_gram66_run0 0 0 8 11 (-93977199178330) false = box11663_15_gram66_left := by decide +kernel

private def box11663_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram66_run0 0 0 8 11 (-93977199178330) true).map Grid.toRows)
private def box11663_15_gram66_right : Option (Grid 12) := box11663_15_gram66_rightRows.map Grid.ofRows
private theorem box11663_15_gram66_right_eq : splitChild? row11663Orientation.signs box11663_15_gram66_run0 0 0 8 11 (-93977199178330) true = box11663_15_gram66_right := by decide +kernel

private def box11663_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram66_left.bind (run row11663Orientation.signs 23 0x93212130321021b992b6b2639132923132b02130639892b69183b26332b093b893b6b26332b0b23096b863b881b3))).map Grid.toRows)
private def box11663_15_gram67_run0 : Option (Grid 12) := box11663_15_gram67_run0Rows.map Grid.ofRows
private theorem box11663_15_gram67_run0_eq : (box11663_15_gram66_left.bind (run row11663Orientation.signs 23 0x93212130321021b992b6b2639132923132b02130639892b69183b26332b093b893b6b26332b0b23096b863b881b3)) = box11663_15_gram67_run0 := by decide +kernel

private theorem box11663_15_gram67_run : box11663_15_gram66_left.bind (run row11663Orientation.signs 23 0x93212130321021b992b6b2639132923132b02130639892b69183b26332b093b893b6b26332b0b23096b863b881b3) = box11663_15_gram67_run0 :=
  box11663_15_gram67_run0_eq

def box11663_15_gram67 : Tree 12 := .close 23 0x93212130321021b992b6b2639132923132b02130639892b69183b26332b093b893b6b26332b0b23096b863b881b3
private theorem box11663_15_gram67_checked : box11663_15_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram66_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram67_run (by decide +kernel)

private def box11663_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram66_right.bind (run row11663Orientation.signs 32 0x63212130321061b921b991b69286b192b132b2302130321082b961b921b961989286b132913261329231213082b921b99286b2639132923132b0b230213082b992b682b6b2639132923132b0b230213021b9b2639132923132b0b23021306398928682b39183b26332b093b893b682b6b26332b0b230613096b863b881b3b263603232b0b230))).map Grid.toRows)
private def box11663_15_gram68_run0 : Option (Grid 12) := box11663_15_gram68_run0Rows.map Grid.ofRows
private theorem box11663_15_gram68_run0_eq : (box11663_15_gram66_right.bind (run row11663Orientation.signs 32 0x63212130321061b921b991b69286b192b132b2302130321082b961b921b961989286b132913261329231213082b921b99286b2639132923132b0b230213082b992b682b6b2639132923132b0b230213021b9b2639132923132b0b23021306398928682b39183b26332b093b893b682b6b26332b0b230613096b863b881b3b263603232b0b230)) = box11663_15_gram68_run0 := by decide +kernel

private def box11663_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram68_run0.bind (run row11663Orientation.signs 32 0x63212130321061b921b991b69286b192b132b2302130321082b961b921b961989286b132913261329231213082b921b99286b2639132923132b0b230213082b992b682b6b263))).map Grid.toRows)
private def box11663_15_gram68_run32 : Option (Grid 12) := box11663_15_gram68_run32Rows.map Grid.ofRows
private theorem box11663_15_gram68_run32_eq : (box11663_15_gram68_run0.bind (run row11663Orientation.signs 32 0x63212130321061b921b991b69286b192b132b2302130321082b961b921b961989286b132913261329231213082b921b99286b2639132923132b0b230213082b992b682b6b263)) = box11663_15_gram68_run32 := by decide +kernel

private def box11663_15_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram68_run32.bind (run row11663Orientation.signs 3 0x632121303210))).map Grid.toRows)
private def box11663_15_gram68_run64 : Option (Grid 12) := box11663_15_gram68_run64Rows.map Grid.ofRows
private theorem box11663_15_gram68_run64_eq : (box11663_15_gram68_run32.bind (run row11663Orientation.signs 3 0x632121303210)) = box11663_15_gram68_run64 := by decide +kernel

private theorem box11663_15_gram68_run : box11663_15_gram66_right.bind (run row11663Orientation.signs 67 0x63212130321061b921b991b69286b192b132b2302130321082b961b921b961989286b132913261329231213082b921b99286b2639132923132b0b230213082b992b682b6b2639132923132b0b230213021b9b2639132923132b0b23021306398928682b39183b26332b093b893b682b6b26332b0b230613096b863b881b3b263603232b0b230) = box11663_15_gram68_run64 :=
  run_from_eq row11663Orientation.signs 32 35 0x63212130321061b921b991b69286b192b132b2302130321082b961b921b961989286b132913261329231213082b921b99286b2639132923132b0b230213082b992b682b6b2639132923132b0b230213021b9b2639132923132b0b23021306398928682b39183b26332b093b893b682b6b26332b0b230613096b863b881b3b263603232b0b230 box11663_15_gram68_run0_eq (run_from_eq row11663Orientation.signs 32 3 0x63212130321061b921b991b69286b192b132b2302130321082b961b921b961989286b132913261329231213082b921b99286b2639132923132b0b230213082b992b682b6b263 box11663_15_gram68_run32_eq (box11663_15_gram68_run64_eq))

def box11663_15_gram68 : Tree 12 := .close 67 0x63212130321061b921b991b69286b192b132b2302130321082b961b921b961989286b132913261329231213082b921b99286b2639132923132b0b230213082b992b682b6b2639132923132b0b230213021b9b2639132923132b0b23021306398928682b39183b26332b093b893b682b6b26332b0b230613096b863b881b3b263603232b0b230
private theorem box11663_15_gram68_checked : box11663_15_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram68_run (by decide +kernel)

def box11663_15_gram66 : Tree 12 := .split 5 0xb26332b0b26332b0b130 8 11 (-93977199178330) box11663_15_gram67 box11663_15_gram68
private theorem box11663_15_gram66_checked : box11663_15_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram66_run box11663_15_gram66_left_eq box11663_15_gram66_right_eq box11663_15_gram67_checked box11663_15_gram68_checked

private def box11663_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram65_right.bind (run row11663Orientation.signs 3 0x81b361b3b130))).map Grid.toRows)
private def box11663_15_gram69_run0 : Option (Grid 12) := box11663_15_gram69_run0Rows.map Grid.ofRows
private theorem box11663_15_gram69_run0_eq : (box11663_15_gram65_right.bind (run row11663Orientation.signs 3 0x81b361b3b130)) = box11663_15_gram69_run0 := by decide +kernel

private theorem box11663_15_gram69_run : box11663_15_gram65_right.bind (run row11663Orientation.signs 3 0x81b361b3b130) = box11663_15_gram69_run0 :=
  box11663_15_gram69_run0_eq

private def box11663_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram69_run0 0 0 8 11 (-93977199178330) false).map Grid.toRows)
private def box11663_15_gram69_left : Option (Grid 12) := box11663_15_gram69_leftRows.map Grid.ofRows
private theorem box11663_15_gram69_left_eq : splitChild? row11663Orientation.signs box11663_15_gram69_run0 0 0 8 11 (-93977199178330) false = box11663_15_gram69_left := by decide +kernel

private def box11663_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram69_run0 0 0 8 11 (-93977199178330) true).map Grid.toRows)
private def box11663_15_gram69_right : Option (Grid 12) := box11663_15_gram69_rightRows.map Grid.ofRows
private theorem box11663_15_gram69_right_eq : splitChild? row11663Orientation.signs box11663_15_gram69_run0 0 0 8 11 (-93977199178330) true = box11663_15_gram69_right := by decide +kernel

private def box11663_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram69_left.bind (run row11663Orientation.signs 12 0xb26332b0b26332b0b26332b0b26332b0b26063b890b860b8))).map Grid.toRows)
private def box11663_15_gram70_run0 : Option (Grid 12) := box11663_15_gram70_run0Rows.map Grid.ofRows
private theorem box11663_15_gram70_run0_eq : (box11663_15_gram69_left.bind (run row11663Orientation.signs 12 0xb26332b0b26332b0b26332b0b26332b0b26063b890b860b8)) = box11663_15_gram70_run0 := by decide +kernel

private theorem box11663_15_gram70_run : box11663_15_gram69_left.bind (run row11663Orientation.signs 12 0xb26332b0b26332b0b26332b0b26332b0b26063b890b860b8) = box11663_15_gram70_run0 :=
  box11663_15_gram70_run0_eq

private def box11663_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram70_run0 0 0 0 11 (92042538097458) false).map Grid.toRows)
private def box11663_15_gram70_left : Option (Grid 12) := box11663_15_gram70_leftRows.map Grid.ofRows
private theorem box11663_15_gram70_left_eq : splitChild? row11663Orientation.signs box11663_15_gram70_run0 0 0 0 11 (92042538097458) false = box11663_15_gram70_left := by decide +kernel

private def box11663_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram70_run0 0 0 0 11 (92042538097458) true).map Grid.toRows)
private def box11663_15_gram70_right : Option (Grid 12) := box11663_15_gram70_rightRows.map Grid.ofRows
private theorem box11663_15_gram70_right_eq : splitChild? row11663Orientation.signs box11663_15_gram70_run0 0 0 0 11 (92042538097458) true = box11663_15_gram70_right := by decide +kernel

private def box11663_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram70_left.bind (run row11663Orientation.signs 10 0x81b991b891b66132619881b332b091b0b1302130))).map Grid.toRows)
private def box11663_15_gram71_run0 : Option (Grid 12) := box11663_15_gram71_run0Rows.map Grid.ofRows
private theorem box11663_15_gram71_run0_eq : (box11663_15_gram70_left.bind (run row11663Orientation.signs 10 0x81b991b891b66132619881b332b091b0b1302130)) = box11663_15_gram71_run0 := by decide +kernel

private theorem box11663_15_gram71_run : box11663_15_gram70_left.bind (run row11663Orientation.signs 10 0x81b991b891b66132619881b332b091b0b1302130) = box11663_15_gram71_run0 :=
  box11663_15_gram71_run0_eq

def box11663_15_gram71 : Tree 12 := .close 10 0x81b991b891b66132619881b332b091b0b1302130
private theorem box11663_15_gram71_checked : box11663_15_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram71_run (by decide +kernel)

private def box11663_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram70_right.bind (run row11663Orientation.signs 12 0x81b991b891b6813061b8619880b681b3603232b091b0b130))).map Grid.toRows)
private def box11663_15_gram72_run0 : Option (Grid 12) := box11663_15_gram72_run0Rows.map Grid.ofRows
private theorem box11663_15_gram72_run0_eq : (box11663_15_gram70_right.bind (run row11663Orientation.signs 12 0x81b991b891b6813061b8619880b681b3603232b091b0b130)) = box11663_15_gram72_run0 := by decide +kernel

private theorem box11663_15_gram72_run : box11663_15_gram70_right.bind (run row11663Orientation.signs 12 0x81b991b891b6813061b8619880b681b3603232b091b0b130) = box11663_15_gram72_run0 :=
  box11663_15_gram72_run0_eq

def box11663_15_gram72 : Tree 12 := .close 12 0x81b991b891b6813061b8619880b681b3603232b091b0b130
private theorem box11663_15_gram72_checked : box11663_15_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram72_run (by decide +kernel)

def box11663_15_gram70 : Tree 12 := .split 12 0xb26332b0b26332b0b26332b0b26332b0b26063b890b860b8 0 11 (92042538097458) box11663_15_gram71 box11663_15_gram72
private theorem box11663_15_gram70_checked : box11663_15_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram70_run box11663_15_gram70_left_eq box11663_15_gram70_right_eq box11663_15_gram71_checked box11663_15_gram72_checked

private def box11663_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram69_right.bind (run row11663Orientation.signs 5 0x918393b696b893b863b8))).map Grid.toRows)
private def box11663_15_gram73_run0 : Option (Grid 12) := box11663_15_gram73_run0Rows.map Grid.ofRows
private theorem box11663_15_gram73_run0_eq : (box11663_15_gram69_right.bind (run row11663Orientation.signs 5 0x918393b696b893b863b8)) = box11663_15_gram73_run0 := by decide +kernel

private theorem box11663_15_gram73_run : box11663_15_gram69_right.bind (run row11663Orientation.signs 5 0x918393b696b893b863b8) = box11663_15_gram73_run0 :=
  box11663_15_gram73_run0_eq

private def box11663_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram73_run0 0 0 0 11 (92042538097458) false).map Grid.toRows)
private def box11663_15_gram73_left : Option (Grid 12) := box11663_15_gram73_leftRows.map Grid.ofRows
private theorem box11663_15_gram73_left_eq : splitChild? row11663Orientation.signs box11663_15_gram73_run0 0 0 0 11 (92042538097458) false = box11663_15_gram73_left := by decide +kernel

private def box11663_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram73_run0 0 0 0 11 (92042538097458) true).map Grid.toRows)
private def box11663_15_gram73_right : Option (Grid 12) := box11663_15_gram73_rightRows.map Grid.ofRows
private theorem box11663_15_gram73_right_eq : splitChild? row11663Orientation.signs box11663_15_gram73_run0 0 0 0 11 (92042538097458) true = box11663_15_gram73_right := by decide +kernel

private def box11663_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram73_left.bind (run row11663Orientation.signs 11 0xb26332b0b26332b0b26332b0619881b3b26332b0b130))).map Grid.toRows)
private def box11663_15_gram74_run0 : Option (Grid 12) := box11663_15_gram74_run0Rows.map Grid.ofRows
private theorem box11663_15_gram74_run0_eq : (box11663_15_gram73_left.bind (run row11663Orientation.signs 11 0xb26332b0b26332b0b26332b0619881b3b26332b0b130)) = box11663_15_gram74_run0 := by decide +kernel

private theorem box11663_15_gram74_run : box11663_15_gram73_left.bind (run row11663Orientation.signs 11 0xb26332b0b26332b0b26332b0619881b3b26332b0b130) = box11663_15_gram74_run0 :=
  box11663_15_gram74_run0_eq

private def box11663_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram74_run0 0 0 3 11 (63593088021571) false).map Grid.toRows)
private def box11663_15_gram74_left : Option (Grid 12) := box11663_15_gram74_leftRows.map Grid.ofRows
private theorem box11663_15_gram74_left_eq : splitChild? row11663Orientation.signs box11663_15_gram74_run0 0 0 3 11 (63593088021571) false = box11663_15_gram74_left := by decide +kernel

private def box11663_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram74_run0 0 0 3 11 (63593088021571) true).map Grid.toRows)
private def box11663_15_gram74_right : Option (Grid 12) := box11663_15_gram74_rightRows.map Grid.ofRows
private theorem box11663_15_gram74_right_eq : splitChild? row11663Orientation.signs box11663_15_gram74_run0 0 0 3 11 (63593088021571) true = box11663_15_gram74_right := by decide +kernel

private def box11663_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram74_left.bind (run row11663Orientation.signs 12 0x9183938181b993b893b691b681b361b3613232b0b1302130))).map Grid.toRows)
private def box11663_15_gram75_run0 : Option (Grid 12) := box11663_15_gram75_run0Rows.map Grid.ofRows
private theorem box11663_15_gram75_run0_eq : (box11663_15_gram74_left.bind (run row11663Orientation.signs 12 0x9183938181b993b893b691b681b361b3613232b0b1302130)) = box11663_15_gram75_run0 := by decide +kernel

private theorem box11663_15_gram75_run : box11663_15_gram74_left.bind (run row11663Orientation.signs 12 0x9183938181b993b893b691b681b361b3613232b0b1302130) = box11663_15_gram75_run0 :=
  box11663_15_gram75_run0_eq

def box11663_15_gram75 : Tree 12 := .close 12 0x9183938181b993b893b691b681b361b3613232b0b1302130
private theorem box11663_15_gram75_checked : box11663_15_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram75_run (by decide +kernel)

private def box11663_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram74_right.bind (run row11663Orientation.signs 8 0x81b991b891b681b9619891b681b361b3))).map Grid.toRows)
private def box11663_15_gram76_run0 : Option (Grid 12) := box11663_15_gram76_run0Rows.map Grid.ofRows
private theorem box11663_15_gram76_run0_eq : (box11663_15_gram74_right.bind (run row11663Orientation.signs 8 0x81b991b891b681b9619891b681b361b3)) = box11663_15_gram76_run0 := by decide +kernel

private theorem box11663_15_gram76_run : box11663_15_gram74_right.bind (run row11663Orientation.signs 8 0x81b991b891b681b9619891b681b361b3) = box11663_15_gram76_run0 :=
  box11663_15_gram76_run0_eq

def box11663_15_gram76 : Tree 12 := .close 8 0x81b991b891b681b9619891b681b361b3
private theorem box11663_15_gram76_checked : box11663_15_gram76.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram74_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram76_run (by decide +kernel)

def box11663_15_gram74 : Tree 12 := .split 11 0xb26332b0b26332b0b26332b0619881b3b26332b0b130 3 11 (63593088021571) box11663_15_gram75 box11663_15_gram76
private theorem box11663_15_gram74_checked : box11663_15_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram73_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram74_run box11663_15_gram74_left_eq box11663_15_gram74_right_eq box11663_15_gram75_checked box11663_15_gram76_checked

private def box11663_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram73_right.bind (run row11663Orientation.signs 18 0x21306198b2639132923132b0213092b6b263913232b0213092b6b26332b0b26332b0b230))).map Grid.toRows)
private def box11663_15_gram77_run0 : Option (Grid 12) := box11663_15_gram77_run0Rows.map Grid.ofRows
private theorem box11663_15_gram77_run0_eq : (box11663_15_gram73_right.bind (run row11663Orientation.signs 18 0x21306198b2639132923132b0213092b6b263913232b0213092b6b26332b0b26332b0b230)) = box11663_15_gram77_run0 := by decide +kernel

private theorem box11663_15_gram77_run : box11663_15_gram73_right.bind (run row11663Orientation.signs 18 0x21306198b2639132923132b0213092b6b263913232b0213092b6b26332b0b26332b0b230) = box11663_15_gram77_run0 :=
  box11663_15_gram77_run0_eq

private def box11663_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram77_run0 0 0 3 11 (63593088021571) false).map Grid.toRows)
private def box11663_15_gram77_left : Option (Grid 12) := box11663_15_gram77_leftRows.map Grid.ofRows
private theorem box11663_15_gram77_left_eq : splitChild? row11663Orientation.signs box11663_15_gram77_run0 0 0 3 11 (63593088021571) false = box11663_15_gram77_left := by decide +kernel

private def box11663_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram77_run0 0 0 3 11 (63593088021571) true).map Grid.toRows)
private def box11663_15_gram77_right : Option (Grid 12) := box11663_15_gram77_rightRows.map Grid.ofRows
private theorem box11663_15_gram77_right_eq : splitChild? row11663Orientation.signs box11663_15_gram77_run0 0 0 3 11 (63593088021571) true = box11663_15_gram77_right := by decide +kernel

private def box11663_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram77_left.bind (run row11663Orientation.signs 19 0x813282613261823132b0213081b961b921b982b691b6b28682b381b361b3613232b0b230b130))).map Grid.toRows)
private def box11663_15_gram78_run0 : Option (Grid 12) := box11663_15_gram78_run0Rows.map Grid.ofRows
private theorem box11663_15_gram78_run0_eq : (box11663_15_gram77_left.bind (run row11663Orientation.signs 19 0x813282613261823132b0213081b961b921b982b691b6b28682b381b361b3613232b0b230b130)) = box11663_15_gram78_run0 := by decide +kernel

private theorem box11663_15_gram78_run : box11663_15_gram77_left.bind (run row11663Orientation.signs 19 0x813282613261823132b0213081b961b921b982b691b6b28682b381b361b3613232b0b230b130) = box11663_15_gram78_run0 :=
  box11663_15_gram78_run0_eq

def box11663_15_gram78 : Tree 12 := .close 19 0x813282613261823132b0213081b961b921b982b691b6b28682b381b361b3613232b0b230b130
private theorem box11663_15_gram78_checked : box11663_15_gram78.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram78_run (by decide +kernel)

private def box11663_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram77_right.bind (run row11663Orientation.signs 26 0x32966392936296329231932132b09130213021b993b893b692b690b660b3b26360329231903132b093b863b8b263913232b0b130))).map Grid.toRows)
private def box11663_15_gram79_run0 : Option (Grid 12) := box11663_15_gram79_run0Rows.map Grid.ofRows
private theorem box11663_15_gram79_run0_eq : (box11663_15_gram77_right.bind (run row11663Orientation.signs 26 0x32966392936296329231932132b09130213021b993b893b692b690b660b3b26360329231903132b093b863b8b263913232b0b130)) = box11663_15_gram79_run0 := by decide +kernel

private theorem box11663_15_gram79_run : box11663_15_gram77_right.bind (run row11663Orientation.signs 26 0x32966392936296329231932132b09130213021b993b893b692b690b660b3b26360329231903132b093b863b8b263913232b0b130) = box11663_15_gram79_run0 :=
  box11663_15_gram79_run0_eq

def box11663_15_gram79 : Tree 12 := .close 26 0x32966392936296329231932132b09130213021b993b893b692b690b660b3b26360329231903132b093b863b8b263913232b0b130
private theorem box11663_15_gram79_checked : box11663_15_gram79.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram79_run (by decide +kernel)

def box11663_15_gram77 : Tree 12 := .split 18 0x21306198b2639132923132b0213092b6b263913232b0213092b6b26332b0b26332b0b230 3 11 (63593088021571) box11663_15_gram78 box11663_15_gram79
private theorem box11663_15_gram77_checked : box11663_15_gram77.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram73_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram77_run box11663_15_gram77_left_eq box11663_15_gram77_right_eq box11663_15_gram78_checked box11663_15_gram79_checked

def box11663_15_gram73 : Tree 12 := .split 5 0x918393b696b893b863b8 0 11 (92042538097458) box11663_15_gram74 box11663_15_gram77
private theorem box11663_15_gram73_checked : box11663_15_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram73_run box11663_15_gram73_left_eq box11663_15_gram73_right_eq box11663_15_gram74_checked box11663_15_gram77_checked

def box11663_15_gram69 : Tree 12 := .split 3 0x81b361b3b130 8 11 (-93977199178330) box11663_15_gram70 box11663_15_gram73
private theorem box11663_15_gram69_checked : box11663_15_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram69_run box11663_15_gram69_left_eq box11663_15_gram69_right_eq box11663_15_gram70_checked box11663_15_gram73_checked

def box11663_15_gram65 : Tree 12 := .split 1 0x90b6 3 11 (52354182665581) box11663_15_gram66 box11663_15_gram69
private theorem box11663_15_gram65_checked : box11663_15_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram65_run box11663_15_gram65_left_eq box11663_15_gram65_right_eq box11663_15_gram66_checked box11663_15_gram69_checked

private theorem box11663_15_gram80_run : box11663_15_gram64_right.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram64_right :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram64_right

private def box11663_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram64_right 0 0 3 11 (52354182665581) false).map Grid.toRows)
private def box11663_15_gram80_left : Option (Grid 12) := box11663_15_gram80_leftRows.map Grid.ofRows
private theorem box11663_15_gram80_left_eq : splitChild? row11663Orientation.signs box11663_15_gram64_right 0 0 3 11 (52354182665581) false = box11663_15_gram80_left := by decide +kernel

private def box11663_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram64_right 0 0 3 11 (52354182665581) true).map Grid.toRows)
private def box11663_15_gram80_right : Option (Grid 12) := box11663_15_gram80_rightRows.map Grid.ofRows
private theorem box11663_15_gram80_right_eq : splitChild? row11663Orientation.signs box11663_15_gram64_right 0 0 3 11 (52354182665581) true = box11663_15_gram80_right := by decide +kernel

private def box11663_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram80_left.bind (run row11663Orientation.signs 14 0x82b632b0b23082b3b26332b0b230b26332b081b3b26332b0b230b130))).map Grid.toRows)
private def box11663_15_gram81_run0 : Option (Grid 12) := box11663_15_gram81_run0Rows.map Grid.ofRows
private theorem box11663_15_gram81_run0_eq : (box11663_15_gram80_left.bind (run row11663Orientation.signs 14 0x82b632b0b23082b3b26332b0b230b26332b081b3b26332b0b230b130)) = box11663_15_gram81_run0 := by decide +kernel

private theorem box11663_15_gram81_run : box11663_15_gram80_left.bind (run row11663Orientation.signs 14 0x82b632b0b23082b3b26332b0b230b26332b081b3b26332b0b230b130) = box11663_15_gram81_run0 :=
  box11663_15_gram81_run0_eq

private def box11663_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram81_run0 0 0 8 11 (-93977199178330) false).map Grid.toRows)
private def box11663_15_gram81_left : Option (Grid 12) := box11663_15_gram81_leftRows.map Grid.ofRows
private theorem box11663_15_gram81_left_eq : splitChild? row11663Orientation.signs box11663_15_gram81_run0 0 0 8 11 (-93977199178330) false = box11663_15_gram81_left := by decide +kernel

private def box11663_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram81_run0 0 0 8 11 (-93977199178330) true).map Grid.toRows)
private def box11663_15_gram81_right : Option (Grid 12) := box11663_15_gram81_rightRows.map Grid.ofRows
private theorem box11663_15_gram81_right_eq : splitChild? row11663Orientation.signs box11663_15_gram81_run0 0 0 8 11 (-93977199178330) true = box11663_15_gram81_right := by decide +kernel

private def box11663_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram81_left.bind (run row11663Orientation.signs 6 0x312032b821b882b6b28682b3))).map Grid.toRows)
private def box11663_15_gram82_run0 : Option (Grid 12) := box11663_15_gram82_run0Rows.map Grid.ofRows
private theorem box11663_15_gram82_run0_eq : (box11663_15_gram81_left.bind (run row11663Orientation.signs 6 0x312032b821b882b6b28682b3)) = box11663_15_gram82_run0 := by decide +kernel

private theorem box11663_15_gram82_run : box11663_15_gram81_left.bind (run row11663Orientation.signs 6 0x312032b821b882b6b28682b3) = box11663_15_gram82_run0 :=
  box11663_15_gram82_run0_eq

def box11663_15_gram82 : Tree 12 := .close 6 0x312032b821b882b6b28682b3
private theorem box11663_15_gram82_checked : box11663_15_gram82.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram81_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram82_run (by decide +kernel)

private def box11663_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram81_right.bind (run row11663Orientation.signs 3 0xb28332b0b230))).map Grid.toRows)
private def box11663_15_gram83_run0 : Option (Grid 12) := box11663_15_gram83_run0Rows.map Grid.ofRows
private theorem box11663_15_gram83_run0_eq : (box11663_15_gram81_right.bind (run row11663Orientation.signs 3 0xb28332b0b230)) = box11663_15_gram83_run0 := by decide +kernel

private theorem box11663_15_gram83_run : box11663_15_gram81_right.bind (run row11663Orientation.signs 3 0xb28332b0b230) = box11663_15_gram83_run0 :=
  box11663_15_gram83_run0_eq

def box11663_15_gram83 : Tree 12 := .close 3 0xb28332b0b230
private theorem box11663_15_gram83_checked : box11663_15_gram83.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram81_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram83_run (by decide +kernel)

def box11663_15_gram81 : Tree 12 := .split 14 0x82b632b0b23082b3b26332b0b230b26332b081b3b26332b0b230b130 8 11 (-93977199178330) box11663_15_gram82 box11663_15_gram83
private theorem box11663_15_gram81_checked : box11663_15_gram81.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram80_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram81_run box11663_15_gram81_left_eq box11663_15_gram81_right_eq box11663_15_gram82_checked box11663_15_gram83_checked

private def box11663_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram80_right.bind (run row11663Orientation.signs 14 0xb26332b0b230b26332b0b230b26332b0b23060b3b26332b0b230b130))).map Grid.toRows)
private def box11663_15_gram84_run0 : Option (Grid 12) := box11663_15_gram84_run0Rows.map Grid.ofRows
private theorem box11663_15_gram84_run0_eq : (box11663_15_gram80_right.bind (run row11663Orientation.signs 14 0xb26332b0b230b26332b0b230b26332b0b23060b3b26332b0b230b130)) = box11663_15_gram84_run0 := by decide +kernel

private theorem box11663_15_gram84_run : box11663_15_gram80_right.bind (run row11663Orientation.signs 14 0xb26332b0b230b26332b0b230b26332b0b23060b3b26332b0b230b130) = box11663_15_gram84_run0 :=
  box11663_15_gram84_run0_eq

private def box11663_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram84_run0 0 0 8 11 (-93977199178330) false).map Grid.toRows)
private def box11663_15_gram84_left : Option (Grid 12) := box11663_15_gram84_leftRows.map Grid.ofRows
private theorem box11663_15_gram84_left_eq : splitChild? row11663Orientation.signs box11663_15_gram84_run0 0 0 8 11 (-93977199178330) false = box11663_15_gram84_left := by decide +kernel

private def box11663_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram84_run0 0 0 8 11 (-93977199178330) true).map Grid.toRows)
private def box11663_15_gram84_right : Option (Grid 12) := box11663_15_gram84_rightRows.map Grid.ofRows
private theorem box11663_15_gram84_right_eq : splitChild? row11663Orientation.signs box11663_15_gram84_run0 0 0 8 11 (-93977199178330) true = box11663_15_gram84_right := by decide +kernel

private def box11663_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram84_left.bind (run row11663Orientation.signs 26 0x92b682b62183b230213032b0b28082b6b23080b691838132603232b08130213096b893b860b882b680b681b3b263603232b0b230))).map Grid.toRows)
private def box11663_15_gram85_run0 : Option (Grid 12) := box11663_15_gram85_run0Rows.map Grid.ofRows
private theorem box11663_15_gram85_run0_eq : (box11663_15_gram84_left.bind (run row11663Orientation.signs 26 0x92b682b62183b230213032b0b28082b6b23080b691838132603232b08130213096b893b860b882b680b681b3b263603232b0b230)) = box11663_15_gram85_run0 := by decide +kernel

private theorem box11663_15_gram85_run : box11663_15_gram84_left.bind (run row11663Orientation.signs 26 0x92b682b62183b230213032b0b28082b6b23080b691838132603232b08130213096b893b860b882b680b681b3b263603232b0b230) = box11663_15_gram85_run0 :=
  box11663_15_gram85_run0_eq

private def box11663_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram85_run0 0 0 0 11 (125658629398024) false).map Grid.toRows)
private def box11663_15_gram85_left : Option (Grid 12) := box11663_15_gram85_leftRows.map Grid.ofRows
private theorem box11663_15_gram85_left_eq : splitChild? row11663Orientation.signs box11663_15_gram85_run0 0 0 0 11 (125658629398024) false = box11663_15_gram85_left := by decide +kernel

private def box11663_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram85_run0 0 0 0 11 (125658629398024) true).map Grid.toRows)
private def box11663_15_gram85_right : Option (Grid 12) := box11663_15_gram85_rightRows.map Grid.ofRows
private theorem box11663_15_gram85_right_eq : splitChild? row11663Orientation.signs box11663_15_gram85_run0 0 0 0 11 (125658629398024) true = box11663_15_gram85_right := by decide +kernel

private def box11663_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram85_left.bind (run row11663Orientation.signs 8 0x81b991b89132813282b032b0b280b130))).map Grid.toRows)
private def box11663_15_gram86_run0 : Option (Grid 12) := box11663_15_gram86_run0Rows.map Grid.ofRows
private theorem box11663_15_gram86_run0_eq : (box11663_15_gram85_left.bind (run row11663Orientation.signs 8 0x81b991b89132813282b032b0b280b130)) = box11663_15_gram86_run0 := by decide +kernel

private theorem box11663_15_gram86_run : box11663_15_gram85_left.bind (run row11663Orientation.signs 8 0x81b991b89132813282b032b0b280b130) = box11663_15_gram86_run0 :=
  box11663_15_gram86_run0_eq

def box11663_15_gram86 : Tree 12 := .close 8 0x81b991b89132813282b032b0b280b130
private theorem box11663_15_gram86_checked : box11663_15_gram86.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram85_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram86_run (by decide +kernel)

private def box11663_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram85_right.bind (run row11663Orientation.signs 11 0x3182813282b032b0b280213021b882b632b0b230b130))).map Grid.toRows)
private def box11663_15_gram87_run0 : Option (Grid 12) := box11663_15_gram87_run0Rows.map Grid.ofRows
private theorem box11663_15_gram87_run0_eq : (box11663_15_gram85_right.bind (run row11663Orientation.signs 11 0x3182813282b032b0b280213021b882b632b0b230b130)) = box11663_15_gram87_run0 := by decide +kernel

private theorem box11663_15_gram87_run : box11663_15_gram85_right.bind (run row11663Orientation.signs 11 0x3182813282b032b0b280213021b882b632b0b230b130) = box11663_15_gram87_run0 :=
  box11663_15_gram87_run0_eq

def box11663_15_gram87 : Tree 12 := .close 11 0x3182813282b032b0b280213021b882b632b0b230b130
private theorem box11663_15_gram87_checked : box11663_15_gram87.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram85_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram87_run (by decide +kernel)

def box11663_15_gram85 : Tree 12 := .split 26 0x92b682b62183b230213032b0b28082b6b23080b691838132603232b08130213096b893b860b882b680b681b3b263603232b0b230 0 11 (125658629398024) box11663_15_gram86 box11663_15_gram87
private theorem box11663_15_gram85_checked : box11663_15_gram85.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram84_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram85_run box11663_15_gram85_left_eq box11663_15_gram85_right_eq box11663_15_gram86_checked box11663_15_gram87_checked

private def box11663_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram84_right.bind (run row11663Orientation.signs 7 0xb26332b093b6b26396b893b863b8))).map Grid.toRows)
private def box11663_15_gram88_run0 : Option (Grid 12) := box11663_15_gram88_run0Rows.map Grid.ofRows
private theorem box11663_15_gram88_run0_eq : (box11663_15_gram84_right.bind (run row11663Orientation.signs 7 0xb26332b093b6b26396b893b863b8)) = box11663_15_gram88_run0 := by decide +kernel

private theorem box11663_15_gram88_run : box11663_15_gram84_right.bind (run row11663Orientation.signs 7 0xb26332b093b6b26396b893b863b8) = box11663_15_gram88_run0 :=
  box11663_15_gram88_run0_eq

private def box11663_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram88_run0 0 0 0 11 (125658629398024) false).map Grid.toRows)
private def box11663_15_gram88_left : Option (Grid 12) := box11663_15_gram88_leftRows.map Grid.ofRows
private theorem box11663_15_gram88_left_eq : splitChild? row11663Orientation.signs box11663_15_gram88_run0 0 0 0 11 (125658629398024) false = box11663_15_gram88_left := by decide +kernel

private def box11663_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram88_run0 0 0 0 11 (125658629398024) true).map Grid.toRows)
private def box11663_15_gram88_right : Option (Grid 12) := box11663_15_gram88_rightRows.map Grid.ofRows
private theorem box11663_15_gram88_right_eq : splitChild? row11663Orientation.signs box11663_15_gram88_run0 0 0 0 11 (125658629398024) true = box11663_15_gram88_right := by decide +kernel

private def box11663_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram88_left.bind (run row11663Orientation.signs 32 0x63212130321061b991b621b696b361329321213061b96198928696b382b3913281329231932132b0213091b892b621b3b2639132813232b0b230813092b682b680b681b3b263603232b0b230b1302130))).map Grid.toRows)
private def box11663_15_gram89_run0 : Option (Grid 12) := box11663_15_gram89_run0Rows.map Grid.ofRows
private theorem box11663_15_gram89_run0_eq : (box11663_15_gram88_left.bind (run row11663Orientation.signs 32 0x63212130321061b991b621b696b361329321213061b96198928696b382b3913281329231932132b0213091b892b621b3b2639132813232b0b230813092b682b680b681b3b263603232b0b230b1302130)) = box11663_15_gram89_run0 := by decide +kernel

private def box11663_15_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram89_run0.bind (run row11663Orientation.signs 8 0x63212130321061b991b621b696b36132))).map Grid.toRows)
private def box11663_15_gram89_run32 : Option (Grid 12) := box11663_15_gram89_run32Rows.map Grid.ofRows
private theorem box11663_15_gram89_run32_eq : (box11663_15_gram89_run0.bind (run row11663Orientation.signs 8 0x63212130321061b991b621b696b36132)) = box11663_15_gram89_run32 := by decide +kernel

private theorem box11663_15_gram89_run : box11663_15_gram88_left.bind (run row11663Orientation.signs 40 0x63212130321061b991b621b696b361329321213061b96198928696b382b3913281329231932132b0213091b892b621b3b2639132813232b0b230813092b682b680b681b3b263603232b0b230b1302130) = box11663_15_gram89_run32 :=
  run_from_eq row11663Orientation.signs 32 8 0x63212130321061b991b621b696b361329321213061b96198928696b382b3913281329231932132b0213091b892b621b3b2639132813232b0b230813092b682b680b681b3b263603232b0b230b1302130 box11663_15_gram89_run0_eq (box11663_15_gram89_run32_eq)

def box11663_15_gram89 : Tree 12 := .close 40 0x63212130321061b991b621b696b361329321213061b96198928696b382b3913281329231932132b0213091b892b621b3b2639132813232b0b230813092b682b680b681b3b263603232b0b230b1302130
private theorem box11663_15_gram89_checked : box11663_15_gram89.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram89_run (by decide +kernel)

private def box11663_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram88_right.bind (run row11663Orientation.signs 10 0x312032b821b882b6b28682b381b332b0b230b130))).map Grid.toRows)
private def box11663_15_gram90_run0 : Option (Grid 12) := box11663_15_gram90_run0Rows.map Grid.ofRows
private theorem box11663_15_gram90_run0_eq : (box11663_15_gram88_right.bind (run row11663Orientation.signs 10 0x312032b821b882b6b28682b381b332b0b230b130)) = box11663_15_gram90_run0 := by decide +kernel

private theorem box11663_15_gram90_run : box11663_15_gram88_right.bind (run row11663Orientation.signs 10 0x312032b821b882b6b28682b381b332b0b230b130) = box11663_15_gram90_run0 :=
  box11663_15_gram90_run0_eq

def box11663_15_gram90 : Tree 12 := .close 10 0x312032b821b882b6b28682b381b332b0b230b130
private theorem box11663_15_gram90_checked : box11663_15_gram90.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram90_run (by decide +kernel)

def box11663_15_gram88 : Tree 12 := .split 7 0xb26332b093b6b26396b893b863b8 0 11 (125658629398024) box11663_15_gram89 box11663_15_gram90
private theorem box11663_15_gram88_checked : box11663_15_gram88.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram84_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram88_run box11663_15_gram88_left_eq box11663_15_gram88_right_eq box11663_15_gram89_checked box11663_15_gram90_checked

def box11663_15_gram84 : Tree 12 := .split 14 0xb26332b0b230b26332b0b230b26332b0b23060b3b26332b0b230b130 8 11 (-93977199178330) box11663_15_gram85 box11663_15_gram88
private theorem box11663_15_gram84_checked : box11663_15_gram84.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram80_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram84_run box11663_15_gram84_left_eq box11663_15_gram84_right_eq box11663_15_gram85_checked box11663_15_gram88_checked

def box11663_15_gram80 : Tree 12 := .split 0 0x0 3 11 (52354182665581) box11663_15_gram81 box11663_15_gram84
private theorem box11663_15_gram80_checked : box11663_15_gram80.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram64_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram80_run box11663_15_gram80_left_eq box11663_15_gram80_right_eq box11663_15_gram81_checked box11663_15_gram84_checked

def box11663_15_gram64 : Tree 12 := .split 1 0x96b8 0 11 (108850583747741) box11663_15_gram65 box11663_15_gram80
private theorem box11663_15_gram64_checked : box11663_15_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram64_run box11663_15_gram64_left_eq box11663_15_gram64_right_eq box11663_15_gram65_checked box11663_15_gram80_checked

private def box11663_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram63_right.bind (run row11663Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box11663_15_gram91_run0 : Option (Grid 12) := box11663_15_gram91_run0Rows.map Grid.ofRows
private theorem box11663_15_gram91_run0_eq : (box11663_15_gram63_right.bind (run row11663Orientation.signs 2 0x86b996b8)) = box11663_15_gram91_run0 := by decide +kernel

private theorem box11663_15_gram91_run : box11663_15_gram63_right.bind (run row11663Orientation.signs 2 0x86b996b8) = box11663_15_gram91_run0 :=
  box11663_15_gram91_run0_eq

def box11663_15_gram91 : Tree 12 := .close 2 0x86b996b8
private theorem box11663_15_gram91_checked : box11663_15_gram91.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram91_run (by decide +kernel)

def box11663_15_gram63 : Tree 12 := .split 0 0x0 8 11 (-72610256770087) box11663_15_gram64 box11663_15_gram91
theorem box11663_15_gram63_checked : box11663_15_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram63_run box11663_15_gram63_left_eq box11663_15_gram63_right_eq box11663_15_gram64_checked box11663_15_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
