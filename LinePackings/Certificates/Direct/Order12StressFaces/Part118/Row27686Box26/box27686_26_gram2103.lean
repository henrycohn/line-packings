module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram2103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2091_right.bind (run row27686Orientation.signs 12 0x61a5a6537653635252735371321043a7217375a1a471a371))).map Grid.toRows)
private def box27686_26_gram2103_run0 : Option (Grid 12) := box27686_26_gram2103_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2103_run0_eq : (box27686_26_gram2091_right.bind (run row27686Orientation.signs 12 0x61a5a6537653635252735371321043a7217375a1a471a371)) = box27686_26_gram2103_run0 := by decide +kernel

private theorem box27686_26_gram2103_run : box27686_26_gram2091_right.bind (run row27686Orientation.signs 12 0x61a5a6537653635252735371321043a7217375a1a471a371) = box27686_26_gram2103_run0 :=
  box27686_26_gram2103_run0_eq

private def box27686_26_gram2103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2103_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2103_left : Option (Grid 12) := box27686_26_gram2103_leftRows.map Grid.ofRows
private theorem box27686_26_gram2103_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2103_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2103_left := by decide +kernel

private def box27686_26_gram2103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2103_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2103_right : Option (Grid 12) := box27686_26_gram2103_rightRows.map Grid.ofRows
private theorem box27686_26_gram2103_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2103_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2103_right := by decide +kernel

private theorem box27686_26_gram2104_run : box27686_26_gram2103_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2103_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2103_left

private def box27686_26_gram2104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2103_left 0 0 3 7 (49586486333752) false).map Grid.toRows)
private def box27686_26_gram2104_left : Option (Grid 12) := box27686_26_gram2104_leftRows.map Grid.ofRows
private theorem box27686_26_gram2104_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2103_left 0 0 3 7 (49586486333752) false = box27686_26_gram2104_left := by decide +kernel

private def box27686_26_gram2104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2103_left 0 0 3 7 (49586486333752) true).map Grid.toRows)
private def box27686_26_gram2104_right : Option (Grid 12) := box27686_26_gram2104_rightRows.map Grid.ofRows
private theorem box27686_26_gram2104_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2103_left 0 0 3 7 (49586486333752) true = box27686_26_gram2104_right := by decide +kernel

private def box27686_26_gram2105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2104_left.bind (run row27686Orientation.signs 23 0x61a52173a621321021733210a2732173321021733210217397319140321021739143403143a787a3a37143717031))).map Grid.toRows)
private def box27686_26_gram2105_run0 : Option (Grid 12) := box27686_26_gram2105_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2105_run0_eq : (box27686_26_gram2104_left.bind (run row27686Orientation.signs 23 0x61a52173a621321021733210a2732173321021733210217397319140321021739143403143a787a3a37143717031)) = box27686_26_gram2105_run0 := by decide +kernel

private theorem box27686_26_gram2105_run : box27686_26_gram2104_left.bind (run row27686Orientation.signs 23 0x61a52173a621321021733210a2732173321021733210217397319140321021739143403143a787a3a37143717031) = box27686_26_gram2105_run0 :=
  box27686_26_gram2105_run0_eq

private def box27686_26_gram2105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2105_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2105_left : Option (Grid 12) := box27686_26_gram2105_leftRows.map Grid.ofRows
private theorem box27686_26_gram2105_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2105_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2105_left := by decide +kernel

private def box27686_26_gram2105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2105_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2105_right : Option (Grid 12) := box27686_26_gram2105_rightRows.map Grid.ofRows
private theorem box27686_26_gram2105_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2105_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2105_right := by decide +kernel

private def box27686_26_gram2106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2105_left.bind (run row27686Orientation.signs 32 0x86b996b898b696719731862176219840914086b984a798b661a582a382738173217380739143904387a182a1967186714031a621984084a743a7617587a380a3a2738173a073807387a175a1a471a37176213210))).map Grid.toRows)
private def box27686_26_gram2106_run0 : Option (Grid 12) := box27686_26_gram2106_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2106_run0_eq : (box27686_26_gram2105_left.bind (run row27686Orientation.signs 32 0x86b996b898b696719731862176219840914086b984a798b661a582a382738173217380739143904387a182a1967186714031a621984084a743a7617587a380a3a2738173a073807387a175a1a471a37176213210)) = box27686_26_gram2106_run0 := by decide +kernel

private def box27686_26_gram2106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2106_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696719731862176219840914086b9))).map Grid.toRows)
private def box27686_26_gram2106_run32 : Option (Grid 12) := box27686_26_gram2106_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2106_run32_eq : (box27686_26_gram2106_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696719731862176219840914086b9)) = box27686_26_gram2106_run32 := by decide +kernel

private theorem box27686_26_gram2106_run : box27686_26_gram2105_left.bind (run row27686Orientation.signs 42 0x86b996b898b696719731862176219840914086b984a798b661a582a382738173217380739143904387a182a1967186714031a621984084a743a7617587a380a3a2738173a073807387a175a1a471a37176213210) = box27686_26_gram2106_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b696719731862176219840914086b984a798b661a582a382738173217380739143904387a182a1967186714031a621984084a743a7617587a380a3a2738173a073807387a175a1a471a37176213210 box27686_26_gram2106_run0_eq (box27686_26_gram2106_run32_eq)

def box27686_26_gram2106 : Tree 12 := .close 42 0x86b996b898b696719731862176219840914086b984a798b661a582a382738173217380739143904387a182a1967186714031a621984084a743a7617587a380a3a2738173a073807387a175a1a471a37176213210
private theorem box27686_26_gram2106_checked : box27686_26_gram2106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2105_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2106_run (by decide +kernel)

private def box27686_26_gram2107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2105_right.bind (run row27686Orientation.signs 31 0x82738173217332a0a94061a590a38573a27387a1a05132a0a9408173507387a1a05170515031a6215371403143a7957487a3a273507375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram2107_run0 : Option (Grid 12) := box27686_26_gram2107_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2107_run0_eq : (box27686_26_gram2105_right.bind (run row27686Orientation.signs 31 0x82738173217332a0a94061a590a38573a27387a1a05132a0a9408173507387a1a05170515031a6215371403143a7957487a3a273507375a154a1a471a371)) = box27686_26_gram2107_run0 := by decide +kernel

private theorem box27686_26_gram2107_run : box27686_26_gram2105_right.bind (run row27686Orientation.signs 31 0x82738173217332a0a94061a590a38573a27387a1a05132a0a9408173507387a1a05170515031a6215371403143a7957487a3a273507375a154a1a471a371) = box27686_26_gram2107_run0 :=
  box27686_26_gram2107_run0_eq

private def box27686_26_gram2107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2107_run0 0 0 1 7 (-44578356807120) false).map Grid.toRows)
private def box27686_26_gram2107_left : Option (Grid 12) := box27686_26_gram2107_leftRows.map Grid.ofRows
private theorem box27686_26_gram2107_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2107_run0 0 0 1 7 (-44578356807120) false = box27686_26_gram2107_left := by decide +kernel

private def box27686_26_gram2107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2107_run0 0 0 1 7 (-44578356807120) true).map Grid.toRows)
private def box27686_26_gram2107_right : Option (Grid 12) := box27686_26_gram2107_rightRows.map Grid.ofRows
private theorem box27686_26_gram2107_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2107_run0 0 0 1 7 (-44578356807120) true = box27686_26_gram2107_right := by decide +kernel

private def box27686_26_gram2108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2107_left.bind (run row27686Orientation.signs 32 0x409898b698738073967186718471705197317621984086b984a781a798b69675617587a380a32173985397539543914375a19671a4715471a3715371437186217621))).map Grid.toRows)
private def box27686_26_gram2108_run0 : Option (Grid 12) := box27686_26_gram2108_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2108_run0_eq : (box27686_26_gram2107_left.bind (run row27686Orientation.signs 32 0x409898b698738073967186718471705197317621984086b984a781a798b69675617587a380a32173985397539543914375a19671a4715471a3715371437186217621)) = box27686_26_gram2108_run0 := by decide +kernel

private def box27686_26_gram2108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2108_run0.bind (run row27686Orientation.signs 1 0x4098))).map Grid.toRows)
private def box27686_26_gram2108_run32 : Option (Grid 12) := box27686_26_gram2108_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2108_run32_eq : (box27686_26_gram2108_run0.bind (run row27686Orientation.signs 1 0x4098)) = box27686_26_gram2108_run32 := by decide +kernel

private theorem box27686_26_gram2108_run : box27686_26_gram2107_left.bind (run row27686Orientation.signs 33 0x409898b698738073967186718471705197317621984086b984a781a798b69675617587a380a32173985397539543914375a19671a4715471a3715371437186217621) = box27686_26_gram2108_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x409898b698738073967186718471705197317621984086b984a781a798b69675617587a380a32173985397539543914375a19671a4715471a3715371437186217621 box27686_26_gram2108_run0_eq (box27686_26_gram2108_run32_eq)

def box27686_26_gram2108 : Tree 12 := .close 33 0x409898b698738073967186718471705197317621984086b984a781a798b69675617587a380a32173985397539543914375a19671a4715471a3715371437186217621
private theorem box27686_26_gram2108_checked : box27686_26_gram2108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2107_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2108_run (by decide +kernel)

private def box27686_26_gram2109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2107_right.bind (run row27686Orientation.signs 25 0x96b898b69671867197317621984084a7617587a390a380a381732173a07380739143a07287a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_26_gram2109_run0 : Option (Grid 12) := box27686_26_gram2109_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2109_run0_eq : (box27686_26_gram2107_right.bind (run row27686Orientation.signs 25 0x96b898b69671867197317621984084a7617587a390a380a381732173a07380739143a07287a175a1a471a371437170317621)) = box27686_26_gram2109_run0 := by decide +kernel

private theorem box27686_26_gram2109_run : box27686_26_gram2107_right.bind (run row27686Orientation.signs 25 0x96b898b69671867197317621984084a7617587a390a380a381732173a07380739143a07287a175a1a471a371437170317621) = box27686_26_gram2109_run0 :=
  box27686_26_gram2109_run0_eq

def box27686_26_gram2109 : Tree 12 := .close 25 0x96b898b69671867197317621984084a7617587a390a380a381732173a07380739143a07287a175a1a471a371437170317621
private theorem box27686_26_gram2109_checked : box27686_26_gram2109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2107_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2109_run (by decide +kernel)

def box27686_26_gram2107 : Tree 12 := .split 31 0x82738173217332a0a94061a590a38573a27387a1a05132a0a9408173507387a1a05170515031a6215371403143a7957487a3a273507375a154a1a471a371 1 7 (-44578356807120) box27686_26_gram2108 box27686_26_gram2109
private theorem box27686_26_gram2107_checked : box27686_26_gram2107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2105_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2107_run box27686_26_gram2107_left_eq box27686_26_gram2107_right_eq box27686_26_gram2108_checked box27686_26_gram2109_checked

def box27686_26_gram2105 : Tree 12 := .split 23 0x61a52173a621321021733210a2732173321021733210217397319140321021739143403143a787a3a37143717031 1 10 (135206246471571) box27686_26_gram2106 box27686_26_gram2107
private theorem box27686_26_gram2105_checked : box27686_26_gram2105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2104_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2105_run box27686_26_gram2105_left_eq box27686_26_gram2105_right_eq box27686_26_gram2106_checked box27686_26_gram2107_checked

private def box27686_26_gram2110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2104_right.bind (run row27686Orientation.signs 26 0x762161752173762132a06175a27332a0a273762132a0a273217391439731403132a043a7a273a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_26_gram2110_run0 : Option (Grid 12) := box27686_26_gram2110_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2110_run0_eq : (box27686_26_gram2104_right.bind (run row27686Orientation.signs 26 0x762161752173762132a06175a27332a0a273762132a0a273217391439731403132a043a7a273a0739143a072a371537143717031)) = box27686_26_gram2110_run0 := by decide +kernel

private theorem box27686_26_gram2110_run : box27686_26_gram2104_right.bind (run row27686Orientation.signs 26 0x762161752173762132a06175a27332a0a273762132a0a273217391439731403132a043a7a273a0739143a072a371537143717031) = box27686_26_gram2110_run0 :=
  box27686_26_gram2110_run0_eq

private def box27686_26_gram2110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2110_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2110_left : Option (Grid 12) := box27686_26_gram2110_leftRows.map Grid.ofRows
private theorem box27686_26_gram2110_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2110_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2110_left := by decide +kernel

private def box27686_26_gram2110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2110_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2110_right : Option (Grid 12) := box27686_26_gram2110_rightRows.map Grid.ofRows
private theorem box27686_26_gram2110_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2110_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2110_right := by decide +kernel

private def box27686_26_gram2111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2110_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371973186217621984086b996b898b6827381732173807391439043967186717051403132a0984084a743a7617587a380a3a273a0738073507387a175a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram2111_run0 : Option (Grid 12) := box27686_26_gram2111_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2111_run0_eq : (box27686_26_gram2110_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371973186217621984086b996b898b6827381732173807391439043967186717051403132a0984084a743a7617587a380a3a273a0738073507387a175a182a1a471a371)) = box27686_26_gram2111_run0 := by decide +kernel

private def box27686_26_gram2111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2111_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967163719731))).map Grid.toRows)
private def box27686_26_gram2111_run32 : Option (Grid 12) := box27686_26_gram2111_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2111_run32_eq : (box27686_26_gram2111_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967163719731)) = box27686_26_gram2111_run32 := by decide +kernel

private theorem box27686_26_gram2111_run : box27686_26_gram2110_left.bind (run row27686Orientation.signs 39 0x63b996b8b39898b696716371973186217621984086b996b898b6827381732173807391439043967186717051403132a0984084a743a7617587a380a3a273a0738073507387a175a182a1a471a371) = box27686_26_gram2111_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b696716371973186217621984086b996b898b6827381732173807391439043967186717051403132a0984084a743a7617587a380a3a273a0738073507387a175a182a1a471a371 box27686_26_gram2111_run0_eq (box27686_26_gram2111_run32_eq)

def box27686_26_gram2111 : Tree 12 := .close 39 0x63b996b8b39898b696716371973186217621984086b996b898b6827381732173807391439043967186717051403132a0984084a743a7617587a380a3a273a0738073507387a175a182a1a471a371
private theorem box27686_26_gram2111_checked : box27686_26_gram2111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2110_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2111_run (by decide +kernel)

private def box27686_26_gram2112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2110_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba866375a673a653763286b963b996b8b39898b686b996b898b663718621984086b984a798b661a590a382738173217387a19671a6218621762132a0a940984086b998b661a590a3a2738273217380739671a0517051a6218621762132a0a940984084a761a590a3a2738273817321738073507387a182a1a05170519731a62132a0a940a27381732173a073507397539543914387a153717051403132a043a7957487a3a273a073507375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram2112_run0 : Option (Grid 12) := box27686_26_gram2112_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2112_run0_eq : (box27686_26_gram2110_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba866375a673a653763286b963b996b8b39898b686b996b898b663718621984086b984a798b661a590a382738173217387a19671a6218621762132a0a940984086b998b661a590a3a2738273217380739671a0517051a6218621762132a0a940984084a761a590a3a2738273817321738073507387a182a1a05170519731a62132a0a940a27381732173a073507397539543914387a153717051403132a043a7957487a3a273a073507375a154a1a471a371)) = box27686_26_gram2112_run0 := by decide +kernel

private def box27686_26_gram2112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2112_run0.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba866375a673a653763286b963b996b8b39898b686b996b898b663718621984086b984a798b661a590a382738173217387a19671a6218621762132a0a940984086b998b661a590a3a2738273217380739671a0517051a6218621762132a0a940984084a761a590a3a2738273817321738073))).map Grid.toRows)
private def box27686_26_gram2112_run32 : Option (Grid 12) := box27686_26_gram2112_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2112_run32_eq : (box27686_26_gram2112_run0.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba866375a673a653763286b963b996b8b39898b686b996b898b663718621984086b984a798b661a590a382738173217387a19671a6218621762132a0a940984086b998b661a590a3a2738273217380739671a0517051a6218621762132a0a940984084a761a590a3a2738273817321738073)) = box27686_26_gram2112_run32 := by decide +kernel

private def box27686_26_gram2112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2112_run32.bind (run row27686Orientation.signs 29 0x63b996b898b6b3a6ba866375a673a653763286b963b996b8b39898b686b996b898b663718621984086b984a798b661a590a382738173217387a1))).map Grid.toRows)
private def box27686_26_gram2112_run64 : Option (Grid 12) := box27686_26_gram2112_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2112_run64_eq : (box27686_26_gram2112_run32.bind (run row27686Orientation.signs 29 0x63b996b898b6b3a6ba866375a673a653763286b963b996b8b39898b686b996b898b663718621984086b984a798b661a590a382738173217387a1)) = box27686_26_gram2112_run64 := by decide +kernel

private theorem box27686_26_gram2112_run : box27686_26_gram2110_right.bind (run row27686Orientation.signs 93 0x63b996b898b6b3a6ba866375a673a653763286b963b996b8b39898b686b996b898b663718621984086b984a798b661a590a382738173217387a19671a6218621762132a0a940984086b998b661a590a3a2738273217380739671a0517051a6218621762132a0a940984084a761a590a3a2738273817321738073507387a182a1a05170519731a62132a0a940a27381732173a073507397539543914387a153717051403132a043a7957487a3a273a073507375a154a1a471a371) = box27686_26_gram2112_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0x63b996b898b6b3a6ba866375a673a653763286b963b996b8b39898b686b996b898b663718621984086b984a798b661a590a382738173217387a19671a6218621762132a0a940984086b998b661a590a3a2738273217380739671a0517051a6218621762132a0a940984084a761a590a3a2738273817321738073507387a182a1a05170519731a62132a0a940a27381732173a073507397539543914387a153717051403132a043a7957487a3a273a073507375a154a1a471a371 box27686_26_gram2112_run0_eq (run_from_eq row27686Orientation.signs 32 29 0x63b996b898b6b3a6ba866375a673a653763286b963b996b8b39898b686b996b898b663718621984086b984a798b661a590a382738173217387a19671a6218621762132a0a940984086b998b661a590a3a2738273217380739671a0517051a6218621762132a0a940984084a761a590a3a2738273817321738073 box27686_26_gram2112_run32_eq (box27686_26_gram2112_run64_eq))

def box27686_26_gram2112 : Tree 12 := .close 93 0x63b996b898b6b3a6ba866375a673a653763286b963b996b8b39898b686b996b898b663718621984086b984a798b661a590a382738173217387a19671a6218621762132a0a940984086b998b661a590a3a2738273217380739671a0517051a6218621762132a0a940984084a761a590a3a2738273817321738073507387a182a1a05170519731a62132a0a940a27381732173a073507397539543914387a153717051403132a043a7957487a3a273a073507375a154a1a471a371
private theorem box27686_26_gram2112_checked : box27686_26_gram2112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2110_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2112_run (by decide +kernel)

def box27686_26_gram2110 : Tree 12 := .split 26 0x762161752173762132a06175a27332a0a273762132a0a273217391439731403132a043a7a273a0739143a072a371537143717031 1 10 (135206246471571) box27686_26_gram2111 box27686_26_gram2112
private theorem box27686_26_gram2110_checked : box27686_26_gram2110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2104_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2110_run box27686_26_gram2110_left_eq box27686_26_gram2110_right_eq box27686_26_gram2111_checked box27686_26_gram2112_checked

def box27686_26_gram2104 : Tree 12 := .split 0 0x0 3 7 (49586486333752) box27686_26_gram2105 box27686_26_gram2110
private theorem box27686_26_gram2104_checked : box27686_26_gram2104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2103_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2104_run box27686_26_gram2104_left_eq box27686_26_gram2104_right_eq box27686_26_gram2105_checked box27686_26_gram2110_checked

private def box27686_26_gram2113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2103_right.bind (run row27686Orientation.signs 18 0x64a16471a621213032106175a2732173503176212130321021735371213075a154714371))).map Grid.toRows)
private def box27686_26_gram2113_run0 : Option (Grid 12) := box27686_26_gram2113_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2113_run0_eq : (box27686_26_gram2103_right.bind (run row27686Orientation.signs 18 0x64a16471a621213032106175a2732173503176212130321021735371213075a154714371)) = box27686_26_gram2113_run0 := by decide +kernel

private theorem box27686_26_gram2113_run : box27686_26_gram2103_right.bind (run row27686Orientation.signs 18 0x64a16471a621213032106175a2732173503176212130321021735371213075a154714371) = box27686_26_gram2113_run0 :=
  box27686_26_gram2113_run0_eq

private def box27686_26_gram2113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2113_run0 0 0 3 7 (49586486333752) false).map Grid.toRows)
private def box27686_26_gram2113_left : Option (Grid 12) := box27686_26_gram2113_leftRows.map Grid.ofRows
private theorem box27686_26_gram2113_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2113_run0 0 0 3 7 (49586486333752) false = box27686_26_gram2113_left := by decide +kernel

private def box27686_26_gram2113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2113_run0 0 0 3 7 (49586486333752) true).map Grid.toRows)
private def box27686_26_gram2113_right : Option (Grid 12) := box27686_26_gram2113_rightRows.map Grid.ofRows
private theorem box27686_26_gram2113_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2113_run0 0 0 3 7 (49586486333752) true = box27686_26_gram2113_right := by decide +kernel

private def box27686_26_gram2114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2113_left.bind (run row27686Orientation.signs 11 0x97317621213032102173914340312130321043a7a371))).map Grid.toRows)
private def box27686_26_gram2114_run0 : Option (Grid 12) := box27686_26_gram2114_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2114_run0_eq : (box27686_26_gram2113_left.bind (run row27686Orientation.signs 11 0x97317621213032102173914340312130321043a7a371)) = box27686_26_gram2114_run0 := by decide +kernel

private theorem box27686_26_gram2114_run : box27686_26_gram2113_left.bind (run row27686Orientation.signs 11 0x97317621213032102173914340312130321043a7a371) = box27686_26_gram2114_run0 :=
  box27686_26_gram2114_run0_eq

private def box27686_26_gram2114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2114_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2114_left : Option (Grid 12) := box27686_26_gram2114_leftRows.map Grid.ofRows
private theorem box27686_26_gram2114_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2114_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2114_left := by decide +kernel

private def box27686_26_gram2114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2114_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2114_right : Option (Grid 12) := box27686_26_gram2114_rightRows.map Grid.ofRows
private theorem box27686_26_gram2114_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2114_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2114_right := by decide +kernel

private def box27686_26_gram2115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2114_left.bind (run row27686Orientation.signs 16 0xb193b38484a787a182738173b16253416175957487a387a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram2115_run0 : Option (Grid 12) := box27686_26_gram2115_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2115_run0_eq : (box27686_26_gram2114_left.bind (run row27686Orientation.signs 16 0xb193b38484a787a182738173b16253416175957487a387a175a154a1a471a371)) = box27686_26_gram2115_run0 := by decide +kernel

private theorem box27686_26_gram2115_run : box27686_26_gram2114_left.bind (run row27686Orientation.signs 16 0xb193b38484a787a182738173b16253416175957487a387a175a154a1a471a371) = box27686_26_gram2115_run0 :=
  box27686_26_gram2115_run0_eq

private def box27686_26_gram2115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2115_run0 0 0 1 7 (-33314313670592) false).map Grid.toRows)
private def box27686_26_gram2115_left : Option (Grid 12) := box27686_26_gram2115_leftRows.map Grid.ofRows
private theorem box27686_26_gram2115_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2115_run0 0 0 1 7 (-33314313670592) false = box27686_26_gram2115_left := by decide +kernel

private def box27686_26_gram2115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2115_run0 0 0 1 7 (-33314313670592) true).map Grid.toRows)
private def box27686_26_gram2115_right : Option (Grid 12) := box27686_26_gram2115_rightRows.map Grid.ofRows
private theorem box27686_26_gram2115_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2115_run0 0 0 1 7 (-33314313670592) true = box27686_26_gram2115_right := by decide +kernel

private def box27686_26_gram2116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2115_left.bind (run row27686Orientation.signs 21 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07391439043a37143717031))).map Grid.toRows)
private def box27686_26_gram2116_run0 : Option (Grid 12) := box27686_26_gram2116_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2116_run0_eq : (box27686_26_gram2115_left.bind (run row27686Orientation.signs 21 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07391439043a37143717031)) = box27686_26_gram2116_run0 := by decide +kernel

private theorem box27686_26_gram2116_run : box27686_26_gram2115_left.bind (run row27686Orientation.signs 21 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07391439043a37143717031) = box27686_26_gram2116_run0 :=
  box27686_26_gram2116_run0_eq

def box27686_26_gram2116 : Tree 12 := .close 21 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07391439043a37143717031
private theorem box27686_26_gram2116_checked : box27686_26_gram2116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2115_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2116_run (by decide +kernel)

private def box27686_26_gram2117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2115_right.bind (run row27686Orientation.signs 32 0xb06560b4b064b493b083b57380735073b763605287a1b791b781b5716471b3716371537153415031403176212130321063b943a7b176967564756175b794b384957487a384a3b193527381732173507397539543914375a1b781a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_26_gram2117_run0 : Option (Grid 12) := box27686_26_gram2117_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2117_run0_eq : (box27686_26_gram2115_right.bind (run row27686Orientation.signs 32 0xb06560b4b064b493b083b57380735073b763605287a1b791b781b5716471b3716371537153415031403176212130321063b943a7b176967564756175b794b384957487a384a3b193527381732173507397539543914375a1b781a4715471a3715371437170317621)) = box27686_26_gram2117_run0 := by decide +kernel

private def box27686_26_gram2117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2117_run0.bind (run row27686Orientation.signs 20 0xb06560b4b064b493b083b57380735073b763605287a1b791b781b5716471b3716371537153415031))).map Grid.toRows)
private def box27686_26_gram2117_run32 : Option (Grid 12) := box27686_26_gram2117_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2117_run32_eq : (box27686_26_gram2117_run0.bind (run row27686Orientation.signs 20 0xb06560b4b064b493b083b57380735073b763605287a1b791b781b5716471b3716371537153415031)) = box27686_26_gram2117_run32 := by decide +kernel

private theorem box27686_26_gram2117_run : box27686_26_gram2115_right.bind (run row27686Orientation.signs 52 0xb06560b4b064b493b083b57380735073b763605287a1b791b781b5716471b3716371537153415031403176212130321063b943a7b176967564756175b794b384957487a384a3b193527381732173507397539543914375a1b781a4715471a3715371437170317621) = box27686_26_gram2117_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb06560b4b064b493b083b57380735073b763605287a1b791b781b5716471b3716371537153415031403176212130321063b943a7b176967564756175b794b384957487a384a3b193527381732173507397539543914375a1b781a4715471a3715371437170317621 box27686_26_gram2117_run0_eq (box27686_26_gram2117_run32_eq)

def box27686_26_gram2117 : Tree 12 := .close 52 0xb06560b4b064b493b083b57380735073b763605287a1b791b781b5716471b3716371537153415031403176212130321063b943a7b176967564756175b794b384957487a384a3b193527381732173507397539543914375a1b781a4715471a3715371437170317621
private theorem box27686_26_gram2117_checked : box27686_26_gram2117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2115_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2117_run (by decide +kernel)

def box27686_26_gram2115 : Tree 12 := .split 16 0xb193b38484a787a182738173b16253416175957487a387a175a154a1a471a371 1 7 (-33314313670592) box27686_26_gram2116 box27686_26_gram2117
private theorem box27686_26_gram2115_checked : box27686_26_gram2115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2114_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2115_run box27686_26_gram2115_left_eq box27686_26_gram2115_right_eq box27686_26_gram2116_checked box27686_26_gram2117_checked

private def box27686_26_gram2118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2114_right.bind (run row27686Orientation.signs 32 0xa94090a3b193b1626052b7816175b384a94084a7b193527387a1a0515031b794b38481735073914353715341403184a743a7957487a387a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram2118_run0 : Option (Grid 12) := box27686_26_gram2118_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2118_run0_eq : (box27686_26_gram2114_right.bind (run row27686Orientation.signs 32 0xa94090a3b193b1626052b7816175b384a94084a7b193527387a1a0515031b794b38481735073914353715341403184a743a7957487a387a175a154a1a471a371)) = box27686_26_gram2118_run0 := by decide +kernel

private theorem box27686_26_gram2118_run : box27686_26_gram2114_right.bind (run row27686Orientation.signs 32 0xa94090a3b193b1626052b7816175b384a94084a7b193527387a1a0515031b794b38481735073914353715341403184a743a7957487a387a175a154a1a471a371) = box27686_26_gram2118_run0 :=
  box27686_26_gram2118_run0_eq

private def box27686_26_gram2118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2118_run0 0 0 1 7 (-33314313670592) false).map Grid.toRows)
private def box27686_26_gram2118_left : Option (Grid 12) := box27686_26_gram2118_leftRows.map Grid.ofRows
private theorem box27686_26_gram2118_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2118_run0 0 0 1 7 (-33314313670592) false = box27686_26_gram2118_left := by decide +kernel

private def box27686_26_gram2118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2118_run0 0 0 1 7 (-33314313670592) true).map Grid.toRows)
private def box27686_26_gram2118_right : Option (Grid 12) := box27686_26_gram2118_rightRows.map Grid.ofRows
private theorem box27686_26_gram2118_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2118_run0 0 0 1 7 (-33314313670592) true = box27686_26_gram2118_right := by decide +kernel

private def box27686_26_gram2119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2118_left.bind (run row27686Orientation.signs 32 0x21b6b1766175b794b294b194b764b26492a32173762132a0b4906490a940964042a76475b06590a3b083a27342732173a073807350739143a07275a1b571a471a3715371437197317031))).map Grid.toRows)
private def box27686_26_gram2119_run0 : Option (Grid 12) := box27686_26_gram2119_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2119_run0_eq : (box27686_26_gram2118_left.bind (run row27686Orientation.signs 32 0x21b6b1766175b794b294b194b764b26492a32173762132a0b4906490a940964042a76475b06590a3b083a27342732173a073807350739143a07275a1b571a471a3715371437197317031)) = box27686_26_gram2119_run0 := by decide +kernel

private def box27686_26_gram2119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2119_run0.bind (run row27686Orientation.signs 5 0x21b6b1766175b794b294))).map Grid.toRows)
private def box27686_26_gram2119_run32 : Option (Grid 12) := box27686_26_gram2119_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2119_run32_eq : (box27686_26_gram2119_run0.bind (run row27686Orientation.signs 5 0x21b6b1766175b794b294)) = box27686_26_gram2119_run32 := by decide +kernel

private theorem box27686_26_gram2119_run : box27686_26_gram2118_left.bind (run row27686Orientation.signs 37 0x21b6b1766175b794b294b194b764b26492a32173762132a0b4906490a940964042a76475b06590a3b083a27342732173a073807350739143a07275a1b571a471a3715371437197317031) = box27686_26_gram2119_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21b6b1766175b794b294b194b764b26492a32173762132a0b4906490a940964042a76475b06590a3b083a27342732173a073807350739143a07275a1b571a471a3715371437197317031 box27686_26_gram2119_run0_eq (box27686_26_gram2119_run32_eq)

def box27686_26_gram2119 : Tree 12 := .close 37 0x21b6b1766175b794b294b194b764b26492a32173762132a0b4906490a940964042a76475b06590a3b083a27342732173a073807350739143a07275a1b571a471a3715371437197317031
private theorem box27686_26_gram2119_checked : box27686_26_gram2119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2118_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2119_run (by decide +kernel)

private def box27686_26_gram2120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2118_right.bind (run row27686Orientation.signs 18 0xb761b731762121303210b1766175b794b193217397539543914354715371437175417621))).map Grid.toRows)
private def box27686_26_gram2120_run0 : Option (Grid 12) := box27686_26_gram2120_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2120_run0_eq : (box27686_26_gram2118_right.bind (run row27686Orientation.signs 18 0xb761b731762121303210b1766175b794b193217397539543914354715371437175417621)) = box27686_26_gram2120_run0 := by decide +kernel

private theorem box27686_26_gram2120_run : box27686_26_gram2118_right.bind (run row27686Orientation.signs 18 0xb761b731762121303210b1766175b794b193217397539543914354715371437175417621) = box27686_26_gram2120_run0 :=
  box27686_26_gram2120_run0_eq

def box27686_26_gram2120 : Tree 12 := .close 18 0xb761b731762121303210b1766175b794b193217397539543914354715371437175417621
private theorem box27686_26_gram2120_checked : box27686_26_gram2120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2118_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2120_run (by decide +kernel)

def box27686_26_gram2118 : Tree 12 := .split 32 0xa94090a3b193b1626052b7816175b384a94084a7b193527387a1a0515031b794b38481735073914353715341403184a743a7957487a387a175a154a1a471a371 1 7 (-33314313670592) box27686_26_gram2119 box27686_26_gram2120
private theorem box27686_26_gram2118_checked : box27686_26_gram2118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2114_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2118_run box27686_26_gram2118_left_eq box27686_26_gram2118_right_eq box27686_26_gram2119_checked box27686_26_gram2120_checked

def box27686_26_gram2114 : Tree 12 := .split 11 0x97317621213032102173914340312130321043a7a371 1 10 (135206246471571) box27686_26_gram2115 box27686_26_gram2118
private theorem box27686_26_gram2114_checked : box27686_26_gram2114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2113_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2114_run box27686_26_gram2114_left_eq box27686_26_gram2114_right_eq box27686_26_gram2115_checked box27686_26_gram2118_checked

private def box27686_26_gram2121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2113_right.bind (run row27686Orientation.signs 13 0xa94076212173403132a043a7a974a273a073a072a37143717031))).map Grid.toRows)
private def box27686_26_gram2121_run0 : Option (Grid 12) := box27686_26_gram2121_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2121_run0_eq : (box27686_26_gram2113_right.bind (run row27686Orientation.signs 13 0xa94076212173403132a043a7a974a273a073a072a37143717031)) = box27686_26_gram2121_run0 := by decide +kernel

private theorem box27686_26_gram2121_run : box27686_26_gram2113_right.bind (run row27686Orientation.signs 13 0xa94076212173403132a043a7a974a273a073a072a37143717031) = box27686_26_gram2121_run0 :=
  box27686_26_gram2121_run0_eq

private def box27686_26_gram2121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2121_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2121_left : Option (Grid 12) := box27686_26_gram2121_leftRows.map Grid.ofRows
private theorem box27686_26_gram2121_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2121_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2121_left := by decide +kernel

private def box27686_26_gram2121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2121_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2121_right : Option (Grid 12) := box27686_26_gram2121_rightRows.map Grid.ofRows
private theorem box27686_26_gram2121_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2121_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2121_right := by decide +kernel

private def box27686_26_gram2122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2121_left.bind (run row27686Orientation.signs 32 0x536232a063b996b8b39898b686219840964086b996b884a798b66475617590a3817321738073605287a16471a05150318621762132a09840964082a390a3a273827352738173217380735073605264715371534132a0a94084a76475617587a390a3a2735273a073507387a175a154a182a1a371))).map Grid.toRows)
private def box27686_26_gram2122_run0 : Option (Grid 12) := box27686_26_gram2122_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2122_run0_eq : (box27686_26_gram2121_left.bind (run row27686Orientation.signs 32 0x536232a063b996b8b39898b686219840964086b996b884a798b66475617590a3817321738073605287a16471a05150318621762132a09840964082a390a3a273827352738173217380735073605264715371534132a0a94084a76475617587a390a3a2735273a073507387a175a154a182a1a371)) = box27686_26_gram2122_run0 := by decide +kernel

private def box27686_26_gram2122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2122_run0.bind (run row27686Orientation.signs 26 0x536232a063b996b8b39898b686219840964086b996b884a798b66475617590a3817321738073605287a16471a051503186217621))).map Grid.toRows)
private def box27686_26_gram2122_run32 : Option (Grid 12) := box27686_26_gram2122_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2122_run32_eq : (box27686_26_gram2122_run0.bind (run row27686Orientation.signs 26 0x536232a063b996b8b39898b686219840964086b996b884a798b66475617590a3817321738073605287a16471a051503186217621)) = box27686_26_gram2122_run32 := by decide +kernel

private theorem box27686_26_gram2122_run : box27686_26_gram2121_left.bind (run row27686Orientation.signs 58 0x536232a063b996b8b39898b686219840964086b996b884a798b66475617590a3817321738073605287a16471a05150318621762132a09840964082a390a3a273827352738173217380735073605264715371534132a0a94084a76475617587a390a3a2735273a073507387a175a154a182a1a371) = box27686_26_gram2122_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x536232a063b996b8b39898b686219840964086b996b884a798b66475617590a3817321738073605287a16471a05150318621762132a09840964082a390a3a273827352738173217380735073605264715371534132a0a94084a76475617587a390a3a2735273a073507387a175a154a182a1a371 box27686_26_gram2122_run0_eq (box27686_26_gram2122_run32_eq)

def box27686_26_gram2122 : Tree 12 := .close 58 0x536232a063b996b8b39898b686219840964086b996b884a798b66475617590a3817321738073605287a16471a05150318621762132a09840964082a390a3a273827352738173217380735073605264715371534132a0a94084a76475617587a390a3a2735273a073507387a175a154a182a1a371
private theorem box27686_26_gram2122_checked : box27686_26_gram2122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2121_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2122_run (by decide +kernel)

private def box27686_26_gram2123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2121_right.bind (run row27686Orientation.signs 32 0x617587a18621762132a0a940617590a38573a2738273217332a0a051954150317621a273817321735073914387a153715341403132a043a787a375a154a182a1a371))).map Grid.toRows)
private def box27686_26_gram2123_run0 : Option (Grid 12) := box27686_26_gram2123_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2123_run0_eq : (box27686_26_gram2121_right.bind (run row27686Orientation.signs 32 0x617587a18621762132a0a940617590a38573a2738273217332a0a051954150317621a273817321735073914387a153715341403132a043a787a375a154a182a1a371)) = box27686_26_gram2123_run0 := by decide +kernel

private def box27686_26_gram2123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2123_run0.bind (run row27686Orientation.signs 1 0x6175))).map Grid.toRows)
private def box27686_26_gram2123_run32 : Option (Grid 12) := box27686_26_gram2123_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2123_run32_eq : (box27686_26_gram2123_run0.bind (run row27686Orientation.signs 1 0x6175)) = box27686_26_gram2123_run32 := by decide +kernel

private theorem box27686_26_gram2123_run : box27686_26_gram2121_right.bind (run row27686Orientation.signs 33 0x617587a18621762132a0a940617590a38573a2738273217332a0a051954150317621a273817321735073914387a153715341403132a043a787a375a154a182a1a371) = box27686_26_gram2123_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x617587a18621762132a0a940617590a38573a2738273217332a0a051954150317621a273817321735073914387a153715341403132a043a787a375a154a182a1a371 box27686_26_gram2123_run0_eq (box27686_26_gram2123_run32_eq)

private def box27686_26_gram2123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2123_run32 0 0 1 7 (-33314313670592) false).map Grid.toRows)
private def box27686_26_gram2123_left : Option (Grid 12) := box27686_26_gram2123_leftRows.map Grid.ofRows
private theorem box27686_26_gram2123_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2123_run32 0 0 1 7 (-33314313670592) false = box27686_26_gram2123_left := by decide +kernel

private def box27686_26_gram2123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2123_run32 0 0 1 7 (-33314313670592) true).map Grid.toRows)
private def box27686_26_gram2123_right : Option (Grid 12) := box27686_26_gram2123_rightRows.map Grid.ofRows
private theorem box27686_26_gram2123_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2123_run32 0 0 1 7 (-33314313670592) true = box27686_26_gram2123_right := by decide +kernel

private def box27686_26_gram2124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2123_left.bind (run row27686Orientation.signs 32 0x63a996b898b663759671867153719731a6217621a940984086b984a781a798b696756175957487a390a380a32173a07380739853975395439143a07275a15471a37153714371973170317621))).map Grid.toRows)
private def box27686_26_gram2124_run0 : Option (Grid 12) := box27686_26_gram2124_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2124_run0_eq : (box27686_26_gram2123_left.bind (run row27686Orientation.signs 32 0x63a996b898b663759671867153719731a6217621a940984086b984a781a798b696756175957487a390a380a32173a07380739853975395439143a07275a15471a37153714371973170317621)) = box27686_26_gram2124_run0 := by decide +kernel

private def box27686_26_gram2124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2124_run0.bind (run row27686Orientation.signs 6 0x63a996b898b6637596718671))).map Grid.toRows)
private def box27686_26_gram2124_run32 : Option (Grid 12) := box27686_26_gram2124_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2124_run32_eq : (box27686_26_gram2124_run0.bind (run row27686Orientation.signs 6 0x63a996b898b6637596718671)) = box27686_26_gram2124_run32 := by decide +kernel

private theorem box27686_26_gram2124_run : box27686_26_gram2123_left.bind (run row27686Orientation.signs 38 0x63a996b898b663759671867153719731a6217621a940984086b984a781a798b696756175957487a390a380a32173a07380739853975395439143a07275a15471a37153714371973170317621) = box27686_26_gram2124_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63a996b898b663759671867153719731a6217621a940984086b984a781a798b696756175957487a390a380a32173a07380739853975395439143a07275a15471a37153714371973170317621 box27686_26_gram2124_run0_eq (box27686_26_gram2124_run32_eq)

def box27686_26_gram2124 : Tree 12 := .close 38 0x63a996b898b663759671867153719731a6217621a940984086b984a781a798b696756175957487a390a380a32173a07380739853975395439143a07275a15471a37153714371973170317621
private theorem box27686_26_gram2124_checked : box27686_26_gram2124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2123_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2124_run (by decide +kernel)

private def box27686_26_gram2125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2123_right.bind (run row27686Orientation.signs 24 0x653232a063b9b3769675b794b38484a3a2735273a07397539543a072b781a4715471a371637153714371754170317621))).map Grid.toRows)
private def box27686_26_gram2125_run0 : Option (Grid 12) := box27686_26_gram2125_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2125_run0_eq : (box27686_26_gram2123_right.bind (run row27686Orientation.signs 24 0x653232a063b9b3769675b794b38484a3a2735273a07397539543a072b781a4715471a371637153714371754170317621)) = box27686_26_gram2125_run0 := by decide +kernel

private theorem box27686_26_gram2125_run : box27686_26_gram2123_right.bind (run row27686Orientation.signs 24 0x653232a063b9b3769675b794b38484a3a2735273a07397539543a072b781a4715471a371637153714371754170317621) = box27686_26_gram2125_run0 :=
  box27686_26_gram2125_run0_eq

def box27686_26_gram2125 : Tree 12 := .close 24 0x653232a063b9b3769675b794b38484a3a2735273a07397539543a072b781a4715471a371637153714371754170317621
private theorem box27686_26_gram2125_checked : box27686_26_gram2125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2123_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2125_run (by decide +kernel)

def box27686_26_gram2123 : Tree 12 := .split 33 0x617587a18621762132a0a940617590a38573a2738273217332a0a051954150317621a273817321735073914387a153715341403132a043a787a375a154a182a1a371 1 7 (-33314313670592) box27686_26_gram2124 box27686_26_gram2125
private theorem box27686_26_gram2123_checked : box27686_26_gram2123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2121_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2123_run box27686_26_gram2123_left_eq box27686_26_gram2123_right_eq box27686_26_gram2124_checked box27686_26_gram2125_checked

def box27686_26_gram2121 : Tree 12 := .split 13 0xa94076212173403132a043a7a974a273a073a072a37143717031 1 10 (135206246471571) box27686_26_gram2122 box27686_26_gram2123
private theorem box27686_26_gram2121_checked : box27686_26_gram2121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2113_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2121_run box27686_26_gram2121_left_eq box27686_26_gram2121_right_eq box27686_26_gram2122_checked box27686_26_gram2123_checked

def box27686_26_gram2113 : Tree 12 := .split 18 0x64a16471a621213032106175a2732173503176212130321021735371213075a154714371 3 7 (49586486333752) box27686_26_gram2114 box27686_26_gram2121
private theorem box27686_26_gram2113_checked : box27686_26_gram2113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2103_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2113_run box27686_26_gram2113_left_eq box27686_26_gram2113_right_eq box27686_26_gram2114_checked box27686_26_gram2121_checked

def box27686_26_gram2103 : Tree 12 := .split 12 0x61a5a6537653635252735371321043a7217375a1a471a371 1 7 (-38946335238856) box27686_26_gram2104 box27686_26_gram2113
theorem box27686_26_gram2103_checked : box27686_26_gram2103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2091_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2103_run box27686_26_gram2103_left_eq box27686_26_gram2103_right_eq box27686_26_gram2104_checked box27686_26_gram2113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
