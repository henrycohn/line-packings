module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2089_right.bind (run row27686Orientation.signs 5 0x61a543a775a1a471a371))).map Grid.toRows)
private def box27686_27_gram2101_run0 : Option (Grid 12) := box27686_27_gram2101_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2101_run0_eq : (box27686_27_gram2089_right.bind (run row27686Orientation.signs 5 0x61a543a775a1a471a371)) = box27686_27_gram2101_run0 := by decide +kernel

private theorem box27686_27_gram2101_run : box27686_27_gram2089_right.bind (run row27686Orientation.signs 5 0x61a543a775a1a471a371) = box27686_27_gram2101_run0 :=
  box27686_27_gram2101_run0_eq

private def box27686_27_gram2101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2101_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2101_left : Option (Grid 12) := box27686_27_gram2101_leftRows.map Grid.ofRows
private theorem box27686_27_gram2101_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2101_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2101_left := by decide +kernel

private def box27686_27_gram2101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2101_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2101_right : Option (Grid 12) := box27686_27_gram2101_rightRows.map Grid.ofRows
private theorem box27686_27_gram2101_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2101_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2101_right := by decide +kernel

private theorem box27686_27_gram2102_run : box27686_27_gram2101_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2101_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2101_left

private def box27686_27_gram2102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2101_left 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram2102_left : Option (Grid 12) := box27686_27_gram2102_leftRows.map Grid.ofRows
private theorem box27686_27_gram2102_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2101_left 0 0 3 7 (38196065456498) false = box27686_27_gram2102_left := by decide +kernel

private def box27686_27_gram2102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2101_left 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram2102_right : Option (Grid 12) := box27686_27_gram2102_rightRows.map Grid.ofRows
private theorem box27686_27_gram2102_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2101_left 0 0 3 7 (38196065456498) true = box27686_27_gram2102_right := by decide +kernel

private def box27686_27_gram2103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2102_left.bind (run row27686Orientation.signs 7 0x2173321021733210217343717031))).map Grid.toRows)
private def box27686_27_gram2103_run0 : Option (Grid 12) := box27686_27_gram2103_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2103_run0_eq : (box27686_27_gram2102_left.bind (run row27686Orientation.signs 7 0x2173321021733210217343717031)) = box27686_27_gram2103_run0 := by decide +kernel

private theorem box27686_27_gram2103_run : box27686_27_gram2102_left.bind (run row27686Orientation.signs 7 0x2173321021733210217343717031) = box27686_27_gram2103_run0 :=
  box27686_27_gram2103_run0_eq

private def box27686_27_gram2103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2103_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2103_left : Option (Grid 12) := box27686_27_gram2103_leftRows.map Grid.ofRows
private theorem box27686_27_gram2103_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2103_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2103_left := by decide +kernel

private def box27686_27_gram2103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2103_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2103_right : Option (Grid 12) := box27686_27_gram2103_rightRows.map Grid.ofRows
private theorem box27686_27_gram2103_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2103_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2103_right := by decide +kernel

private def box27686_27_gram2104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2103_left.bind (run row27686Orientation.signs 27 0x86219140321061a58573827381732173914353714031a621321043a76175957487a3a273217387a175a154a182a1a471a37176213210))).map Grid.toRows)
private def box27686_27_gram2104_run0 : Option (Grid 12) := box27686_27_gram2104_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2104_run0_eq : (box27686_27_gram2103_left.bind (run row27686Orientation.signs 27 0x86219140321061a58573827381732173914353714031a621321043a76175957487a3a273217387a175a154a182a1a471a37176213210)) = box27686_27_gram2104_run0 := by decide +kernel

private theorem box27686_27_gram2104_run : box27686_27_gram2103_left.bind (run row27686Orientation.signs 27 0x86219140321061a58573827381732173914353714031a621321043a76175957487a3a273217387a175a154a182a1a471a37176213210) = box27686_27_gram2104_run0 :=
  box27686_27_gram2104_run0_eq

private def box27686_27_gram2104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2104_run0 0 0 1 7 (-45009775797126) false).map Grid.toRows)
private def box27686_27_gram2104_left : Option (Grid 12) := box27686_27_gram2104_leftRows.map Grid.ofRows
private theorem box27686_27_gram2104_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2104_run0 0 0 1 7 (-45009775797126) false = box27686_27_gram2104_left := by decide +kernel

private def box27686_27_gram2104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2104_run0 0 0 1 7 (-45009775797126) true).map Grid.toRows)
private def box27686_27_gram2104_right : Option (Grid 12) := box27686_27_gram2104_rightRows.map Grid.ofRows
private theorem box27686_27_gram2104_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2104_run0 0 0 1 7 (-45009775797126) true = box27686_27_gram2104_right := by decide +kernel

private def box27686_27_gram2105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2104_left.bind (run row27686Orientation.signs 32 0x98b6987387a19671973186217621984086b984a798b6617587a382a380a3a27381732173a07398539543914375a1967195715471a37153714371973170317621))).map Grid.toRows)
private def box27686_27_gram2105_run0 : Option (Grid 12) := box27686_27_gram2105_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2105_run0_eq : (box27686_27_gram2104_left.bind (run row27686Orientation.signs 32 0x98b6987387a19671973186217621984086b984a798b6617587a382a380a3a27381732173a07398539543914375a1967195715471a37153714371973170317621)) = box27686_27_gram2105_run0 := by decide +kernel

private theorem box27686_27_gram2105_run : box27686_27_gram2104_left.bind (run row27686Orientation.signs 32 0x98b6987387a19671973186217621984086b984a798b6617587a382a380a3a27381732173a07398539543914375a1967195715471a37153714371973170317621) = box27686_27_gram2105_run0 :=
  box27686_27_gram2105_run0_eq

def box27686_27_gram2105 : Tree 12 := .close 32 0x98b6987387a19671973186217621984086b984a798b6617587a382a380a3a27381732173a07398539543914375a1967195715471a37153714371973170317621
private theorem box27686_27_gram2105_checked : box27686_27_gram2105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2104_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2105_run (by decide +kernel)

private def box27686_27_gram2106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2104_right.bind (run row27686Orientation.signs 24 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904387a1a371437170317621))).map Grid.toRows)
private def box27686_27_gram2106_run0 : Option (Grid 12) := box27686_27_gram2106_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2106_run0_eq : (box27686_27_gram2104_right.bind (run row27686Orientation.signs 24 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904387a1a371437170317621)) = box27686_27_gram2106_run0 := by decide +kernel

private theorem box27686_27_gram2106_run : box27686_27_gram2104_right.bind (run row27686Orientation.signs 24 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904387a1a371437170317621) = box27686_27_gram2106_run0 :=
  box27686_27_gram2106_run0_eq

def box27686_27_gram2106 : Tree 12 := .close 24 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904387a1a371437170317621
private theorem box27686_27_gram2106_checked : box27686_27_gram2106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2104_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2106_run (by decide +kernel)

def box27686_27_gram2104 : Tree 12 := .split 27 0x86219140321061a58573827381732173914353714031a621321043a76175957487a3a273217387a175a154a182a1a471a37176213210 1 7 (-45009775797126) box27686_27_gram2105 box27686_27_gram2106
private theorem box27686_27_gram2104_checked : box27686_27_gram2104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2103_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2104_run box27686_27_gram2104_left_eq box27686_27_gram2104_right_eq box27686_27_gram2105_checked box27686_27_gram2106_checked

private def box27686_27_gram2107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2103_right.bind (run row27686Orientation.signs 32 0x8621914061a590a3857382738173217382a1a621a940321061a590a3a273217387a1a0515031a621a9403210a273817321735073914353714031321043a7957487a32173a07387a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_27_gram2107_run0 : Option (Grid 12) := box27686_27_gram2107_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2107_run0_eq : (box27686_27_gram2103_right.bind (run row27686Orientation.signs 32 0x8621914061a590a3857382738173217382a1a621a940321061a590a3a273217387a1a0515031a621a9403210a273817321735073914353714031321043a7957487a32173a07387a175a154a1a471a3713210)) = box27686_27_gram2107_run0 := by decide +kernel

private def box27686_27_gram2107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2107_run0.bind (run row27686Orientation.signs 9 0x8621914061a590a3857382738173217382a1))).map Grid.toRows)
private def box27686_27_gram2107_run32 : Option (Grid 12) := box27686_27_gram2107_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2107_run32_eq : (box27686_27_gram2107_run0.bind (run row27686Orientation.signs 9 0x8621914061a590a3857382738173217382a1)) = box27686_27_gram2107_run32 := by decide +kernel

private theorem box27686_27_gram2107_run : box27686_27_gram2103_right.bind (run row27686Orientation.signs 41 0x8621914061a590a3857382738173217382a1a621a940321061a590a3a273217387a1a0515031a621a9403210a273817321735073914353714031321043a7957487a32173a07387a175a154a1a471a3713210) = box27686_27_gram2107_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x8621914061a590a3857382738173217382a1a621a940321061a590a3a273217387a1a0515031a621a9403210a273817321735073914353714031321043a7957487a32173a07387a175a154a1a471a3713210 box27686_27_gram2107_run0_eq (box27686_27_gram2107_run32_eq)

private def box27686_27_gram2107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2107_run32 0 0 1 7 (-45009775797126) false).map Grid.toRows)
private def box27686_27_gram2107_left : Option (Grid 12) := box27686_27_gram2107_leftRows.map Grid.ofRows
private theorem box27686_27_gram2107_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2107_run32 0 0 1 7 (-45009775797126) false = box27686_27_gram2107_left := by decide +kernel

private def box27686_27_gram2107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2107_run32 0 0 1 7 (-45009775797126) true).map Grid.toRows)
private def box27686_27_gram2107_right : Option (Grid 12) := box27686_27_gram2107_rightRows.map Grid.ofRows
private theorem box27686_27_gram2107_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2107_run32 0 0 1 7 (-45009775797126) true = box27686_27_gram2107_right := by decide +kernel

private def box27686_27_gram2108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2107_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b66375967186217621984086b984a798b687a380a381732173a073985397539543914396719571a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_27_gram2108_run0 : Option (Grid 12) := box27686_27_gram2108_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2108_run0_eq : (box27686_27_gram2107_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b66375967186217621984086b984a798b687a380a381732173a073985397539543914396719571a4715471a37153714371973170317621)) = box27686_27_gram2108_run0 := by decide +kernel

private theorem box27686_27_gram2108_run : box27686_27_gram2107_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b66375967186217621984086b984a798b687a380a381732173a073985397539543914396719571a4715471a37153714371973170317621) = box27686_27_gram2108_run0 :=
  box27686_27_gram2108_run0_eq

def box27686_27_gram2108 : Tree 12 := .close 31 0x63b996b8b39898b66375967186217621984086b984a798b687a380a381732173a073985397539543914396719571a4715471a37153714371973170317621
private theorem box27686_27_gram2108_checked : box27686_27_gram2108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2107_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2108_run (by decide +kernel)

private def box27686_27_gram2109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2107_right.bind (run row27686Orientation.signs 32 0x716575a36173a3827632637182617621321086b963b996b8b39898b661a56175a273827381732173985395439671547153719731a6218621762132a02130321086b998b6617587a38573a27381732173a07398539543914387a175a154a196719571a471a37153714371973170317621))).map Grid.toRows)
private def box27686_27_gram2109_run0 : Option (Grid 12) := box27686_27_gram2109_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2109_run0_eq : (box27686_27_gram2107_right.bind (run row27686Orientation.signs 32 0x716575a36173a3827632637182617621321086b963b996b8b39898b661a56175a273827381732173985395439671547153719731a6218621762132a02130321086b998b6617587a38573a27381732173a07398539543914387a175a154a196719571a471a37153714371973170317621)) = box27686_27_gram2109_run0 := by decide +kernel

private def box27686_27_gram2109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2109_run0.bind (run row27686Orientation.signs 24 0x716575a36173a3827632637182617621321086b963b996b8b39898b661a56175a2738273817321739853954396715471))).map Grid.toRows)
private def box27686_27_gram2109_run32 : Option (Grid 12) := box27686_27_gram2109_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2109_run32_eq : (box27686_27_gram2109_run0.bind (run row27686Orientation.signs 24 0x716575a36173a3827632637182617621321086b963b996b8b39898b661a56175a2738273817321739853954396715471)) = box27686_27_gram2109_run32 := by decide +kernel

private theorem box27686_27_gram2109_run : box27686_27_gram2107_right.bind (run row27686Orientation.signs 56 0x716575a36173a3827632637182617621321086b963b996b8b39898b661a56175a273827381732173985395439671547153719731a6218621762132a02130321086b998b6617587a38573a27381732173a07398539543914387a175a154a196719571a471a37153714371973170317621) = box27686_27_gram2109_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x716575a36173a3827632637182617621321086b963b996b8b39898b661a56175a273827381732173985395439671547153719731a6218621762132a02130321086b998b6617587a38573a27381732173a07398539543914387a175a154a196719571a471a37153714371973170317621 box27686_27_gram2109_run0_eq (box27686_27_gram2109_run32_eq)

def box27686_27_gram2109 : Tree 12 := .close 56 0x716575a36173a3827632637182617621321086b963b996b8b39898b661a56175a273827381732173985395439671547153719731a6218621762132a02130321086b998b6617587a38573a27381732173a07398539543914387a175a154a196719571a471a37153714371973170317621
private theorem box27686_27_gram2109_checked : box27686_27_gram2109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2107_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2109_run (by decide +kernel)

def box27686_27_gram2107 : Tree 12 := .split 41 0x8621914061a590a3857382738173217382a1a621a940321061a590a3a273217387a1a0515031a621a9403210a273817321735073914353714031321043a7957487a32173a07387a175a154a1a471a3713210 1 7 (-45009775797126) box27686_27_gram2108 box27686_27_gram2109
private theorem box27686_27_gram2107_checked : box27686_27_gram2107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2103_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2107_run box27686_27_gram2107_left_eq box27686_27_gram2107_right_eq box27686_27_gram2108_checked box27686_27_gram2109_checked

def box27686_27_gram2103 : Tree 12 := .split 7 0x2173321021733210217343717031 1 10 (135538463514766) box27686_27_gram2104 box27686_27_gram2107
private theorem box27686_27_gram2103_checked : box27686_27_gram2103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2102_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2103_run box27686_27_gram2103_left_eq box27686_27_gram2103_right_eq box27686_27_gram2104_checked box27686_27_gram2107_checked

private def box27686_27_gram2110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2102_right.bind (run row27686Orientation.signs 3 0x217343717031))).map Grid.toRows)
private def box27686_27_gram2110_run0 : Option (Grid 12) := box27686_27_gram2110_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2110_run0_eq : (box27686_27_gram2102_right.bind (run row27686Orientation.signs 3 0x217343717031)) = box27686_27_gram2110_run0 := by decide +kernel

private theorem box27686_27_gram2110_run : box27686_27_gram2102_right.bind (run row27686Orientation.signs 3 0x217343717031) = box27686_27_gram2110_run0 :=
  box27686_27_gram2110_run0_eq

private def box27686_27_gram2110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2110_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2110_left : Option (Grid 12) := box27686_27_gram2110_leftRows.map Grid.ofRows
private theorem box27686_27_gram2110_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2110_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2110_left := by decide +kernel

private def box27686_27_gram2110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2110_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2110_right : Option (Grid 12) := box27686_27_gram2110_rightRows.map Grid.ofRows
private theorem box27686_27_gram2110_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2110_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2110_right := by decide +kernel

private def box27686_27_gram2111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2110_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635286219840321086b996b884a798b682a390a3a27381732173807387a19671a0519731503186217621a94098409140321084a761a582a3827352738173807350739143904387a153714031a62143a7617587a3a2732173a07375a182a1a471a37176213210))).map Grid.toRows)
private def box27686_27_gram2111_run0 : Option (Grid 12) := box27686_27_gram2111_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2111_run0_eq : (box27686_27_gram2110_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635286219840321086b996b884a798b682a390a3a27381732173807387a19671a0519731503186217621a94098409140321084a761a582a3827352738173807350739143904387a153714031a62143a7617587a3a2732173a07375a182a1a471a37176213210)) = box27686_27_gram2111_run0 := by decide +kernel

private def box27686_27_gram2111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2111_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6635286219840321086b996b884a798b682a390a3a27381732173807387a19671a05197315031))).map Grid.toRows)
private def box27686_27_gram2111_run32 : Option (Grid 12) := box27686_27_gram2111_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2111_run32_eq : (box27686_27_gram2111_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6635286219840321086b996b884a798b682a390a3a27381732173807387a19671a05197315031)) = box27686_27_gram2111_run32 := by decide +kernel

private theorem box27686_27_gram2111_run : box27686_27_gram2110_left.bind (run row27686Orientation.signs 55 0x63b996b8b39898b6635286219840321086b996b884a798b682a390a3a27381732173807387a19671a0519731503186217621a94098409140321084a761a582a3827352738173807350739143904387a153714031a62143a7617587a3a2732173a07375a182a1a471a37176213210) = box27686_27_gram2111_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b6635286219840321086b996b884a798b682a390a3a27381732173807387a19671a0519731503186217621a94098409140321084a761a582a3827352738173807350739143904387a153714031a62143a7617587a3a2732173a07375a182a1a471a37176213210 box27686_27_gram2111_run0_eq (box27686_27_gram2111_run32_eq)

def box27686_27_gram2111 : Tree 12 := .close 55 0x63b996b8b39898b6635286219840321086b996b884a798b682a390a3a27381732173807387a19671a0519731503186217621a94098409140321084a761a582a3827352738173807350739143904387a153714031a62143a7617587a3a2732173a07375a182a1a471a37176213210
private theorem box27686_27_gram2111_checked : box27686_27_gram2111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2110_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2111_run (by decide +kernel)

private def box27686_27_gram2112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2110_right.bind (run row27686Orientation.signs 11 0x914032108273217382a14031617587a3a37176213210))).map Grid.toRows)
private def box27686_27_gram2112_run0 : Option (Grid 12) := box27686_27_gram2112_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2112_run0_eq : (box27686_27_gram2110_right.bind (run row27686Orientation.signs 11 0x914032108273217382a14031617587a3a37176213210)) = box27686_27_gram2112_run0 := by decide +kernel

private theorem box27686_27_gram2112_run : box27686_27_gram2110_right.bind (run row27686Orientation.signs 11 0x914032108273217382a14031617587a3a37176213210) = box27686_27_gram2112_run0 :=
  box27686_27_gram2112_run0_eq

private def box27686_27_gram2112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2112_run0 0 0 1 7 (-45009775797126) false).map Grid.toRows)
private def box27686_27_gram2112_left : Option (Grid 12) := box27686_27_gram2112_leftRows.map Grid.ofRows
private theorem box27686_27_gram2112_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2112_run0 0 0 1 7 (-45009775797126) false = box27686_27_gram2112_left := by decide +kernel

private def box27686_27_gram2112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2112_run0 0 0 1 7 (-45009775797126) true).map Grid.toRows)
private def box27686_27_gram2112_right : Option (Grid 12) := box27686_27_gram2112_rightRows.map Grid.ofRows
private theorem box27686_27_gram2112_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2112_run0 0 0 1 7 (-45009775797126) true = box27686_27_gram2112_right := by decide +kernel

private def box27686_27_gram2113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2112_left.bind (run row27686Orientation.signs 25 0x96b898b6987387a19671867197317621984084a7617587a380a381732173a07380739143904375a1a471a371437170317621))).map Grid.toRows)
private def box27686_27_gram2113_run0 : Option (Grid 12) := box27686_27_gram2113_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2113_run0_eq : (box27686_27_gram2112_left.bind (run row27686Orientation.signs 25 0x96b898b6987387a19671867197317621984084a7617587a380a381732173a07380739143904375a1a471a371437170317621)) = box27686_27_gram2113_run0 := by decide +kernel

private theorem box27686_27_gram2113_run : box27686_27_gram2112_left.bind (run row27686Orientation.signs 25 0x96b898b6987387a19671867197317621984084a7617587a380a381732173a07380739143904375a1a471a371437170317621) = box27686_27_gram2113_run0 :=
  box27686_27_gram2113_run0_eq

def box27686_27_gram2113 : Tree 12 := .close 25 0x96b898b6987387a19671867197317621984084a7617587a380a381732173a07380739143904375a1a471a371437170317621
private theorem box27686_27_gram2113_checked : box27686_27_gram2113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2112_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2113_run (by decide +kernel)

private def box27686_27_gram2114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2112_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b794b193b79286217621b39898b6b29682738173217398539543b16296715471537197318621762192a032a06175a974957487a38573a27381732173a07391439043a07287a175a154a1a37153714371973170317621))).map Grid.toRows)
private def box27686_27_gram2114_run0 : Option (Grid 12) := box27686_27_gram2114_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2114_run0_eq : (box27686_27_gram2112_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b794b193b79286217621b39898b6b29682738173217398539543b16296715471537197318621762192a032a06175a974957487a38573a27381732173a07391439043a07287a175a154a1a37153714371973170317621)) = box27686_27_gram2114_run0 := by decide +kernel

private def box27686_27_gram2114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2114_run0.bind (run row27686Orientation.signs 14 0x81b6b1766175b794b193b79286217621b39898b6b296827381732173))).map Grid.toRows)
private def box27686_27_gram2114_run32 : Option (Grid 12) := box27686_27_gram2114_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2114_run32_eq : (box27686_27_gram2114_run0.bind (run row27686Orientation.signs 14 0x81b6b1766175b794b193b79286217621b39898b6b296827381732173)) = box27686_27_gram2114_run32 := by decide +kernel

private theorem box27686_27_gram2114_run : box27686_27_gram2112_right.bind (run row27686Orientation.signs 46 0x81b6b1766175b794b193b79286217621b39898b6b29682738173217398539543b16296715471537197318621762192a032a06175a974957487a38573a27381732173a07391439043a07287a175a154a1a37153714371973170317621) = box27686_27_gram2114_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x81b6b1766175b794b193b79286217621b39898b6b29682738173217398539543b16296715471537197318621762192a032a06175a974957487a38573a27381732173a07391439043a07287a175a154a1a37153714371973170317621 box27686_27_gram2114_run0_eq (box27686_27_gram2114_run32_eq)

def box27686_27_gram2114 : Tree 12 := .close 46 0x81b6b1766175b794b193b79286217621b39898b6b29682738173217398539543b16296715471537197318621762192a032a06175a974957487a38573a27381732173a07391439043a07287a175a154a1a37153714371973170317621
private theorem box27686_27_gram2114_checked : box27686_27_gram2114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2112_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2114_run (by decide +kernel)

def box27686_27_gram2112 : Tree 12 := .split 11 0x914032108273217382a14031617587a3a37176213210 1 7 (-45009775797126) box27686_27_gram2113 box27686_27_gram2114
private theorem box27686_27_gram2112_checked : box27686_27_gram2112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2110_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2112_run box27686_27_gram2112_left_eq box27686_27_gram2112_right_eq box27686_27_gram2113_checked box27686_27_gram2114_checked

def box27686_27_gram2110 : Tree 12 := .split 3 0x217343717031 1 10 (135538463514766) box27686_27_gram2111 box27686_27_gram2112
private theorem box27686_27_gram2110_checked : box27686_27_gram2110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2102_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2110_run box27686_27_gram2110_left_eq box27686_27_gram2110_right_eq box27686_27_gram2111_checked box27686_27_gram2112_checked

def box27686_27_gram2102 : Tree 12 := .split 0 0x0 3 7 (38196065456498) box27686_27_gram2103 box27686_27_gram2110
private theorem box27686_27_gram2102_checked : box27686_27_gram2102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2101_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2102_run box27686_27_gram2102_left_eq box27686_27_gram2102_right_eq box27686_27_gram2103_checked box27686_27_gram2110_checked

private def box27686_27_gram2115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2101_right.bind (run row27686Orientation.signs 4 0x87a1a47154714371))).map Grid.toRows)
private def box27686_27_gram2115_run0 : Option (Grid 12) := box27686_27_gram2115_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2115_run0_eq : (box27686_27_gram2101_right.bind (run row27686Orientation.signs 4 0x87a1a47154714371)) = box27686_27_gram2115_run0 := by decide +kernel

private theorem box27686_27_gram2115_run : box27686_27_gram2101_right.bind (run row27686Orientation.signs 4 0x87a1a47154714371) = box27686_27_gram2115_run0 :=
  box27686_27_gram2115_run0_eq

private def box27686_27_gram2115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2115_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram2115_left : Option (Grid 12) := box27686_27_gram2115_leftRows.map Grid.ofRows
private theorem box27686_27_gram2115_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2115_run0 0 0 3 7 (38196065456498) false = box27686_27_gram2115_left := by decide +kernel

private def box27686_27_gram2115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2115_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram2115_right : Option (Grid 12) := box27686_27_gram2115_rightRows.map Grid.ofRows
private theorem box27686_27_gram2115_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2115_run0 0 0 3 7 (38196065456498) true = box27686_27_gram2115_right := by decide +kernel

private def box27686_27_gram2116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2115_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283827352739543b371b1766175b7949574b193b162973176219140213032106175b38421739143403176212130321084a743a787a375a3b7832173a3715371))).map Grid.toRows)
private def box27686_27_gram2116_run0 : Option (Grid 12) := box27686_27_gram2116_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2116_run0_eq : (box27686_27_gram2115_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283827352739543b371b1766175b7949574b193b162973176219140213032106175b38421739143403176212130321084a743a787a375a3b7832173a3715371)) = box27686_27_gram2116_run0 := by decide +kernel

private def box27686_27_gram2116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2116_run0.bind (run row27686Orientation.signs 4 0x21b6b265b593b193))).map Grid.toRows)
private def box27686_27_gram2116_run32 : Option (Grid 12) := box27686_27_gram2116_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2116_run32_eq : (box27686_27_gram2116_run0.bind (run row27686Orientation.signs 4 0x21b6b265b593b193)) = box27686_27_gram2116_run32 := by decide +kernel

private theorem box27686_27_gram2116_run : box27686_27_gram2115_left.bind (run row27686Orientation.signs 36 0x21b6b265b593b193b283827352739543b371b1766175b7949574b193b162973176219140213032106175b38421739143403176212130321084a743a787a375a3b7832173a3715371) = box27686_27_gram2116_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x21b6b265b593b193b283827352739543b371b1766175b7949574b193b162973176219140213032106175b38421739143403176212130321084a743a787a375a3b7832173a3715371 box27686_27_gram2116_run0_eq (box27686_27_gram2116_run32_eq)

def box27686_27_gram2116 : Tree 12 := .close 36 0x21b6b265b593b193b283827352739543b371b1766175b7949574b193b162973176219140213032106175b38421739143403176212130321084a743a787a375a3b7832173a3715371
private theorem box27686_27_gram2116_checked : box27686_27_gram2116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2115_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2116_run (by decide +kernel)

private def box27686_27_gram2117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2115_right.bind (run row27686Orientation.signs 24 0x213032106175a27382732173762121303210817321739731423140312130321043a787a321739143a072a37143717031))).map Grid.toRows)
private def box27686_27_gram2117_run0 : Option (Grid 12) := box27686_27_gram2117_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2117_run0_eq : (box27686_27_gram2115_right.bind (run row27686Orientation.signs 24 0x213032106175a27382732173762121303210817321739731423140312130321043a787a321739143a072a37143717031)) = box27686_27_gram2117_run0 := by decide +kernel

private theorem box27686_27_gram2117_run : box27686_27_gram2115_right.bind (run row27686Orientation.signs 24 0x213032106175a27382732173762121303210817321739731423140312130321043a787a321739143a072a37143717031) = box27686_27_gram2117_run0 :=
  box27686_27_gram2117_run0_eq

private def box27686_27_gram2117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2117_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2117_left : Option (Grid 12) := box27686_27_gram2117_leftRows.map Grid.ofRows
private theorem box27686_27_gram2117_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2117_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2117_left := by decide +kernel

private def box27686_27_gram2117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2117_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2117_right : Option (Grid 12) := box27686_27_gram2117_rightRows.map Grid.ofRows
private theorem box27686_27_gram2117_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2117_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2117_right := by decide +kernel

private def box27686_27_gram2118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2117_left.bind (run row27686Orientation.signs 22 0x61a5a62161a5a9749731a621914061a58273975395435341a62161a5957487a3a27375a154a182a1a371a621))).map Grid.toRows)
private def box27686_27_gram2118_run0 : Option (Grid 12) := box27686_27_gram2118_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2118_run0_eq : (box27686_27_gram2117_left.bind (run row27686Orientation.signs 22 0x61a5a62161a5a9749731a621914061a58273975395435341a62161a5957487a3a27375a154a182a1a371a621)) = box27686_27_gram2118_run0 := by decide +kernel

private theorem box27686_27_gram2118_run : box27686_27_gram2117_left.bind (run row27686Orientation.signs 22 0x61a5a62161a5a9749731a621914061a58273975395435341a62161a5957487a3a27375a154a182a1a371a621) = box27686_27_gram2118_run0 :=
  box27686_27_gram2118_run0_eq

private def box27686_27_gram2118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2118_run0 0 0 1 7 (-33823315091178) false).map Grid.toRows)
private def box27686_27_gram2118_left : Option (Grid 12) := box27686_27_gram2118_leftRows.map Grid.ofRows
private theorem box27686_27_gram2118_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2118_run0 0 0 1 7 (-33823315091178) false = box27686_27_gram2118_left := by decide +kernel

private def box27686_27_gram2118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2118_run0 0 0 1 7 (-33823315091178) true).map Grid.toRows)
private def box27686_27_gram2118_right : Option (Grid 12) := box27686_27_gram2118_rightRows.map Grid.ofRows
private theorem box27686_27_gram2118_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2118_run0 0 0 1 7 (-33823315091178) true = box27686_27_gram2118_right := by decide +kernel

private def box27686_27_gram2119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2118_left.bind (run row27686Orientation.signs 28 0x63a996b898b6a97498a2967163719731a6218621762192a0a940617592a382a390a3a27381732173a0739143a07275a1a371437170317621))).map Grid.toRows)
private def box27686_27_gram2119_run0 : Option (Grid 12) := box27686_27_gram2119_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2119_run0_eq : (box27686_27_gram2118_left.bind (run row27686Orientation.signs 28 0x63a996b898b6a97498a2967163719731a6218621762192a0a940617592a382a390a3a27381732173a0739143a07275a1a371437170317621)) = box27686_27_gram2119_run0 := by decide +kernel

private theorem box27686_27_gram2119_run : box27686_27_gram2118_left.bind (run row27686Orientation.signs 28 0x63a996b898b6a97498a2967163719731a6218621762192a0a940617592a382a390a3a27381732173a0739143a07275a1a371437170317621) = box27686_27_gram2119_run0 :=
  box27686_27_gram2119_run0_eq

def box27686_27_gram2119 : Tree 12 := .close 28 0x63a996b898b6a97498a2967163719731a6218621762192a0a940617592a382a390a3a27381732173a0739143a07275a1a371437170317621
private theorem box27686_27_gram2119_checked : box27686_27_gram2119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2118_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2119_run (by decide +kernel)

private def box27686_27_gram2120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2118_right.bind (run row27686Orientation.signs 23 0x763263717631321063b9b37696756175b794b384957421739753954384a275a1b781a47154716371537143717621))).map Grid.toRows)
private def box27686_27_gram2120_run0 : Option (Grid 12) := box27686_27_gram2120_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2120_run0_eq : (box27686_27_gram2118_right.bind (run row27686Orientation.signs 23 0x763263717631321063b9b37696756175b794b384957421739753954384a275a1b781a47154716371537143717621)) = box27686_27_gram2120_run0 := by decide +kernel

private theorem box27686_27_gram2120_run : box27686_27_gram2118_right.bind (run row27686Orientation.signs 23 0x763263717631321063b9b37696756175b794b384957421739753954384a275a1b781a47154716371537143717621) = box27686_27_gram2120_run0 :=
  box27686_27_gram2120_run0_eq

def box27686_27_gram2120 : Tree 12 := .close 23 0x763263717631321063b9b37696756175b794b384957421739753954384a275a1b781a47154716371537143717621
private theorem box27686_27_gram2120_checked : box27686_27_gram2120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2118_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2120_run (by decide +kernel)

def box27686_27_gram2118 : Tree 12 := .split 22 0x61a5a62161a5a9749731a621914061a58273975395435341a62161a5957487a3a27375a154a182a1a371a621 1 7 (-33823315091178) box27686_27_gram2119 box27686_27_gram2120
private theorem box27686_27_gram2118_checked : box27686_27_gram2118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2117_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2118_run box27686_27_gram2118_left_eq box27686_27_gram2118_right_eq box27686_27_gram2119_checked box27686_27_gram2120_checked

private def box27686_27_gram2121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2117_right.bind (run row27686Orientation.signs 32 0xb265b593b2835273b562b281b371b17661a5b794957475a3b1935273b162b7819731a6217621914061a5b38490a3b1938273817397539543914387a153715341a0314031a621a94084a743a761a5b384957487a3a273817384a287a175a154a182a1a471a371a031a621))).map Grid.toRows)
private def box27686_27_gram2121_run0 : Option (Grid 12) := box27686_27_gram2121_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2121_run0_eq : (box27686_27_gram2117_right.bind (run row27686Orientation.signs 32 0xb265b593b2835273b562b281b371b17661a5b794957475a3b1935273b162b7819731a6217621914061a5b38490a3b1938273817397539543914387a153715341a0314031a621a94084a743a761a5b384957487a3a273817384a287a175a154a182a1a471a371a031a621)) = box27686_27_gram2121_run0 := by decide +kernel

private def box27686_27_gram2121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2121_run0.bind (run row27686Orientation.signs 21 0xb265b593b2835273b562b281b371b17661a5b794957475a3b1935273b162b7819731a6217621914061a5))).map Grid.toRows)
private def box27686_27_gram2121_run32 : Option (Grid 12) := box27686_27_gram2121_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2121_run32_eq : (box27686_27_gram2121_run0.bind (run row27686Orientation.signs 21 0xb265b593b2835273b562b281b371b17661a5b794957475a3b1935273b162b7819731a6217621914061a5)) = box27686_27_gram2121_run32 := by decide +kernel

private theorem box27686_27_gram2121_run : box27686_27_gram2117_right.bind (run row27686Orientation.signs 53 0xb265b593b2835273b562b281b371b17661a5b794957475a3b1935273b162b7819731a6217621914061a5b38490a3b1938273817397539543914387a153715341a0314031a621a94084a743a761a5b384957487a3a273817384a287a175a154a182a1a471a371a031a621) = box27686_27_gram2121_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb265b593b2835273b562b281b371b17661a5b794957475a3b1935273b162b7819731a6217621914061a5b38490a3b1938273817397539543914387a153715341a0314031a621a94084a743a761a5b384957487a3a273817384a287a175a154a182a1a471a371a031a621 box27686_27_gram2121_run0_eq (box27686_27_gram2121_run32_eq)

def box27686_27_gram2121 : Tree 12 := .close 53 0xb265b593b2835273b562b281b371b17661a5b794957475a3b1935273b162b7819731a6217621914061a5b38490a3b1938273817397539543914387a153715341a0314031a621a94084a743a761a5b384957487a3a273817384a287a175a154a182a1a471a371a031a621
private theorem box27686_27_gram2121_checked : box27686_27_gram2121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2117_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2121_run (by decide +kernel)

def box27686_27_gram2117 : Tree 12 := .split 24 0x213032106175a27382732173762121303210817321739731423140312130321043a787a321739143a072a37143717031 1 10 (135538463514766) box27686_27_gram2118 box27686_27_gram2121
private theorem box27686_27_gram2117_checked : box27686_27_gram2117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2115_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2117_run box27686_27_gram2117_left_eq box27686_27_gram2117_right_eq box27686_27_gram2118_checked box27686_27_gram2121_checked

def box27686_27_gram2115 : Tree 12 := .split 4 0x87a1a47154714371 3 7 (38196065456498) box27686_27_gram2116 box27686_27_gram2117
private theorem box27686_27_gram2115_checked : box27686_27_gram2115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2101_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2115_run box27686_27_gram2115_left_eq box27686_27_gram2115_right_eq box27686_27_gram2116_checked box27686_27_gram2117_checked

def box27686_27_gram2101 : Tree 12 := .split 5 0x61a543a775a1a471a371 1 7 (-39416545444152) box27686_27_gram2102 box27686_27_gram2115
theorem box27686_27_gram2101_checked : box27686_27_gram2101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2089_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2101_run box27686_27_gram2101_left_eq box27686_27_gram2101_right_eq box27686_27_gram2102_checked box27686_27_gram2115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
