module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1736_left.bind (run row27686Orientation.signs 16 0x2130321021732130321021732130321021306320321043a721736072a3717031))).map Grid.toRows)
private def box27686_23_gram1737_run0 : Option (Grid 12) := box27686_23_gram1737_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1737_run0_eq : (box27686_23_gram1736_left.bind (run row27686Orientation.signs 16 0x2130321021732130321021732130321021306320321043a721736072a3717031)) = box27686_23_gram1737_run0 := by decide +kernel

private theorem box27686_23_gram1737_run : box27686_23_gram1736_left.bind (run row27686Orientation.signs 16 0x2130321021732130321021732130321021306320321043a721736072a3717031) = box27686_23_gram1737_run0 :=
  box27686_23_gram1737_run0_eq

private def box27686_23_gram1737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1737_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1737_left : Option (Grid 12) := box27686_23_gram1737_leftRows.map Grid.ofRows
private theorem box27686_23_gram1737_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1737_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1737_left := by decide +kernel

private def box27686_23_gram1737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1737_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1737_right : Option (Grid 12) := box27686_23_gram1737_rightRows.map Grid.ofRows
private theorem box27686_23_gram1737_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1737_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1737_right := by decide +kernel

private def box27686_23_gram1738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1737_left.bind (run row27686Orientation.signs 20 0x21733210217332102173321061a52173a65376536352537132105273217375a1a371537143713210))).map Grid.toRows)
private def box27686_23_gram1738_run0 : Option (Grid 12) := box27686_23_gram1738_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1738_run0_eq : (box27686_23_gram1737_left.bind (run row27686Orientation.signs 20 0x21733210217332102173321061a52173a65376536352537132105273217375a1a371537143713210)) = box27686_23_gram1738_run0 := by decide +kernel

private theorem box27686_23_gram1738_run : box27686_23_gram1737_left.bind (run row27686Orientation.signs 20 0x21733210217332102173321061a52173a65376536352537132105273217375a1a371537143713210) = box27686_23_gram1738_run0 :=
  box27686_23_gram1738_run0_eq

private def box27686_23_gram1738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1738_run0 0 0 1 10 (128228193209665) false).map Grid.toRows)
private def box27686_23_gram1738_left : Option (Grid 12) := box27686_23_gram1738_leftRows.map Grid.ofRows
private theorem box27686_23_gram1738_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1738_run0 0 0 1 10 (128228193209665) false = box27686_23_gram1738_left := by decide +kernel

private def box27686_23_gram1738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1738_run0 0 0 1 10 (128228193209665) true).map Grid.toRows)
private def box27686_23_gram1738_right : Option (Grid 12) := box27686_23_gram1738_rightRows.map Grid.ofRows
private theorem box27686_23_gram1738_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1738_run0 0 0 1 10 (128228193209665) true = box27686_23_gram1738_right := by decide +kernel

private def box27686_23_gram1739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1738_left.bind (run row27686Orientation.signs 14 0x87a161758173762161754031762143a787a3217375a1a471a3713210))).map Grid.toRows)
private def box27686_23_gram1739_run0 : Option (Grid 12) := box27686_23_gram1739_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1739_run0_eq : (box27686_23_gram1738_left.bind (run row27686Orientation.signs 14 0x87a161758173762161754031762143a787a3217375a1a471a3713210)) = box27686_23_gram1739_run0 := by decide +kernel

private theorem box27686_23_gram1739_run : box27686_23_gram1738_left.bind (run row27686Orientation.signs 14 0x87a161758173762161754031762143a787a3217375a1a471a3713210) = box27686_23_gram1739_run0 :=
  box27686_23_gram1739_run0_eq

private def box27686_23_gram1739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1739_run0 0 0 3 7 (48432733406125) false).map Grid.toRows)
private def box27686_23_gram1739_left : Option (Grid 12) := box27686_23_gram1739_leftRows.map Grid.ofRows
private theorem box27686_23_gram1739_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1739_run0 0 0 3 7 (48432733406125) false = box27686_23_gram1739_left := by decide +kernel

private def box27686_23_gram1739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1739_run0 0 0 3 7 (48432733406125) true).map Grid.toRows)
private def box27686_23_gram1739_right : Option (Grid 12) := box27686_23_gram1739_rightRows.map Grid.ofRows
private theorem box27686_23_gram1739_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1739_run0 0 0 3 7 (48432733406125) true = box27686_23_gram1739_right := by decide +kernel

private def box27686_23_gram1740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1739_left.bind (run row27686Orientation.signs 29 0x8162826186b996b898b661758273817321739671973186217621984091402130321084a787a382a3a27382738173217380739143a37143717031))).map Grid.toRows)
private def box27686_23_gram1740_run0 : Option (Grid 12) := box27686_23_gram1740_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1740_run0_eq : (box27686_23_gram1739_left.bind (run row27686Orientation.signs 29 0x8162826186b996b898b661758273817321739671973186217621984091402130321084a787a382a3a27382738173217380739143a37143717031)) = box27686_23_gram1740_run0 := by decide +kernel

private theorem box27686_23_gram1740_run : box27686_23_gram1739_left.bind (run row27686Orientation.signs 29 0x8162826186b996b898b661758273817321739671973186217621984091402130321084a787a382a3a27382738173217380739143a37143717031) = box27686_23_gram1740_run0 :=
  box27686_23_gram1740_run0_eq

def box27686_23_gram1740 : Tree 12 := .close 29 0x8162826186b996b898b661758273817321739671973186217621984091402130321084a787a382a3a27382738173217380739143a37143717031
private theorem box27686_23_gram1740_checked : box27686_23_gram1740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1739_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1740_run (by decide +kernel)

private def box27686_23_gram1741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1739_right.bind (run row27686Orientation.signs 26 0x81628132826186b996b898b66175827396719731862176219840321084a787a382a3a27382738173217380739143a37143717031))).map Grid.toRows)
private def box27686_23_gram1741_run0 : Option (Grid 12) := box27686_23_gram1741_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1741_run0_eq : (box27686_23_gram1739_right.bind (run row27686Orientation.signs 26 0x81628132826186b996b898b66175827396719731862176219840321084a787a382a3a27382738173217380739143a37143717031)) = box27686_23_gram1741_run0 := by decide +kernel

private theorem box27686_23_gram1741_run : box27686_23_gram1739_right.bind (run row27686Orientation.signs 26 0x81628132826186b996b898b66175827396719731862176219840321084a787a382a3a27382738173217380739143a37143717031) = box27686_23_gram1741_run0 :=
  box27686_23_gram1741_run0_eq

def box27686_23_gram1741 : Tree 12 := .close 26 0x81628132826186b996b898b66175827396719731862176219840321084a787a382a3a27382738173217380739143a37143717031
private theorem box27686_23_gram1741_checked : box27686_23_gram1741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1739_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1741_run (by decide +kernel)

def box27686_23_gram1739 : Tree 12 := .split 14 0x87a161758173762161754031762143a787a3217375a1a471a3713210 3 7 (48432733406125) box27686_23_gram1740 box27686_23_gram1741
private theorem box27686_23_gram1739_checked : box27686_23_gram1739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1738_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1739_run box27686_23_gram1739_left_eq box27686_23_gram1739_right_eq box27686_23_gram1740_checked box27686_23_gram1741_checked

private def box27686_23_gram1742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1738_right.bind (run row27686Orientation.signs 4 0x87a175a154a1a471))).map Grid.toRows)
private def box27686_23_gram1742_run0 : Option (Grid 12) := box27686_23_gram1742_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1742_run0_eq : (box27686_23_gram1738_right.bind (run row27686Orientation.signs 4 0x87a175a154a1a471)) = box27686_23_gram1742_run0 := by decide +kernel

private theorem box27686_23_gram1742_run : box27686_23_gram1738_right.bind (run row27686Orientation.signs 4 0x87a175a154a1a471) = box27686_23_gram1742_run0 :=
  box27686_23_gram1742_run0_eq

private def box27686_23_gram1742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1742_run0 0 0 3 7 (48432733406125) false).map Grid.toRows)
private def box27686_23_gram1742_left : Option (Grid 12) := box27686_23_gram1742_leftRows.map Grid.ofRows
private theorem box27686_23_gram1742_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1742_run0 0 0 3 7 (48432733406125) false = box27686_23_gram1742_left := by decide +kernel

private def box27686_23_gram1742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1742_run0 0 0 3 7 (48432733406125) true).map Grid.toRows)
private def box27686_23_gram1742_right : Option (Grid 12) := box27686_23_gram1742_rightRows.map Grid.ofRows
private theorem box27686_23_gram1742_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1742_run0 0 0 3 7 (48432733406125) true = box27686_23_gram1742_right := by decide +kernel

private def box27686_23_gram1743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1742_left.bind (run row27686Orientation.signs 26 0x61a58573827381732173a6213210a27321733210617595742173914382a1973140317621321043a787a321739143a37153714371))).map Grid.toRows)
private def box27686_23_gram1743_run0 : Option (Grid 12) := box27686_23_gram1743_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1743_run0_eq : (box27686_23_gram1742_left.bind (run row27686Orientation.signs 26 0x61a58573827381732173a6213210a27321733210617595742173914382a1973140317621321043a787a321739143a37153714371)) = box27686_23_gram1743_run0 := by decide +kernel

private theorem box27686_23_gram1743_run : box27686_23_gram1742_left.bind (run row27686Orientation.signs 26 0x61a58573827381732173a6213210a27321733210617595742173914382a1973140317621321043a787a321739143a37153714371) = box27686_23_gram1743_run0 :=
  box27686_23_gram1743_run0_eq

private def box27686_23_gram1743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1743_run0 0 0 1 7 (-43121131988642) false).map Grid.toRows)
private def box27686_23_gram1743_left : Option (Grid 12) := box27686_23_gram1743_leftRows.map Grid.ofRows
private theorem box27686_23_gram1743_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1743_run0 0 0 1 7 (-43121131988642) false = box27686_23_gram1743_left := by decide +kernel

private def box27686_23_gram1743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1743_run0 0 0 1 7 (-43121131988642) true).map Grid.toRows)
private def box27686_23_gram1743_right : Option (Grid 12) := box27686_23_gram1743_rightRows.map Grid.ofRows
private theorem box27686_23_gram1743_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1743_run0 0 0 1 7 (-43121131988642) true = box27686_23_gram1743_right := by decide +kernel

private def box27686_23_gram1744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1743_left.bind (run row27686Orientation.signs 32 0x98b698739671973186217621984086b984a798b6617587a382a380a3a27381732173a07398539543914375a182a19671a4715471a3715371437197317031862176213210))).map Grid.toRows)
private def box27686_23_gram1744_run0 : Option (Grid 12) := box27686_23_gram1744_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1744_run0_eq : (box27686_23_gram1743_left.bind (run row27686Orientation.signs 32 0x98b698739671973186217621984086b984a798b6617587a382a380a3a27381732173a07398539543914375a182a19671a4715471a3715371437197317031862176213210)) = box27686_23_gram1744_run0 := by decide +kernel

private def box27686_23_gram1744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1744_run0.bind (run row27686Orientation.signs 2 0x98b69873))).map Grid.toRows)
private def box27686_23_gram1744_run32 : Option (Grid 12) := box27686_23_gram1744_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1744_run32_eq : (box27686_23_gram1744_run0.bind (run row27686Orientation.signs 2 0x98b69873)) = box27686_23_gram1744_run32 := by decide +kernel

private theorem box27686_23_gram1744_run : box27686_23_gram1743_left.bind (run row27686Orientation.signs 34 0x98b698739671973186217621984086b984a798b6617587a382a380a3a27381732173a07398539543914375a182a19671a4715471a3715371437197317031862176213210) = box27686_23_gram1744_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b698739671973186217621984086b984a798b6617587a382a380a3a27381732173a07398539543914375a182a19671a4715471a3715371437197317031862176213210 box27686_23_gram1744_run0_eq (box27686_23_gram1744_run32_eq)

def box27686_23_gram1744 : Tree 12 := .close 34 0x98b698739671973186217621984086b984a798b6617587a382a380a3a27381732173a07398539543914375a182a19671a4715471a3715371437197317031862176213210
private theorem box27686_23_gram1744_checked : box27686_23_gram1744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1743_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1744_run (by decide +kernel)

private def box27686_23_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1743_right.bind (run row27686Orientation.signs 15 0x96b898b69871967197318621617587a382a3a2739143a371437176213210))).map Grid.toRows)
private def box27686_23_gram1745_run0 : Option (Grid 12) := box27686_23_gram1745_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1745_run0_eq : (box27686_23_gram1743_right.bind (run row27686Orientation.signs 15 0x96b898b69871967197318621617587a382a3a2739143a371437176213210)) = box27686_23_gram1745_run0 := by decide +kernel

private theorem box27686_23_gram1745_run : box27686_23_gram1743_right.bind (run row27686Orientation.signs 15 0x96b898b69871967197318621617587a382a3a2739143a371437176213210) = box27686_23_gram1745_run0 :=
  box27686_23_gram1745_run0_eq

def box27686_23_gram1745 : Tree 12 := .close 15 0x96b898b69871967197318621617587a382a3a2739143a371437176213210
private theorem box27686_23_gram1745_checked : box27686_23_gram1745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1743_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1745_run (by decide +kernel)

def box27686_23_gram1743 : Tree 12 := .split 26 0x61a58573827381732173a6213210a27321733210617595742173914382a1973140317621321043a787a321739143a37153714371 1 7 (-43121131988642) box27686_23_gram1744 box27686_23_gram1745
private theorem box27686_23_gram1743_checked : box27686_23_gram1743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1742_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1743_run box27686_23_gram1743_left_eq box27686_23_gram1743_right_eq box27686_23_gram1744_checked box27686_23_gram1745_checked

private def box27686_23_gram1746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1742_right.bind (run row27686Orientation.signs 32 0xb1a6ba96ba8686a561a596a3b193a983a6738573a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a321739671862176219840321086b984a798b6617582a3a27381732173807387a182a19671862176219840321084a7617582a3a27381732173807387a182a197317621a9409140321061758273817321739143904340317621321043a787a32173a073a072a37153717031))).map Grid.toRows)
private def box27686_23_gram1746_run0 : Option (Grid 12) := box27686_23_gram1746_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1746_run0_eq : (box27686_23_gram1742_right.bind (run row27686Orientation.signs 32 0xb1a6ba96ba8686a561a596a3b193a983a6738573a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a321739671862176219840321086b984a798b6617582a3a27381732173807387a182a19671862176219840321084a7617582a3a27381732173807387a182a197317621a9409140321061758273817321739143904340317621321043a787a32173a073a072a37153717031)) = box27686_23_gram1746_run0 := by decide +kernel

private def box27686_23_gram1746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1746_run0.bind (run row27686Orientation.signs 32 0xb1a6ba96ba8686a561a596a3b193a983a6738573a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a321739671862176219840321086b984a798b6617582a3a27381732173807387a182a19671862176219840))).map Grid.toRows)
private def box27686_23_gram1746_run32 : Option (Grid 12) := box27686_23_gram1746_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1746_run32_eq : (box27686_23_gram1746_run0.bind (run row27686Orientation.signs 32 0xb1a6ba96ba8686a561a596a3b193a983a6738573a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a321739671862176219840321086b984a798b6617582a3a27381732173807387a182a19671862176219840)) = box27686_23_gram1746_run32 := by decide +kernel

private def box27686_23_gram1746_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1746_run32.bind (run row27686Orientation.signs 17 0xb1a6ba96ba8686a561a596a3b193a983a6738573a653a382873276326371826186b9))).map Grid.toRows)
private def box27686_23_gram1746_run64 : Option (Grid 12) := box27686_23_gram1746_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1746_run64_eq : (box27686_23_gram1746_run32.bind (run row27686Orientation.signs 17 0xb1a6ba96ba8686a561a596a3b193a983a6738573a653a382873276326371826186b9)) = box27686_23_gram1746_run64 := by decide +kernel

private theorem box27686_23_gram1746_run : box27686_23_gram1742_right.bind (run row27686Orientation.signs 81 0xb1a6ba96ba8686a561a596a3b193a983a6738573a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a321739671862176219840321086b984a798b6617582a3a27381732173807387a182a19671862176219840321084a7617582a3a27381732173807387a182a197317621a9409140321061758273817321739143904340317621321043a787a32173a073a072a37153717031) = box27686_23_gram1746_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xb1a6ba96ba8686a561a596a3b193a983a6738573a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a321739671862176219840321086b984a798b6617582a3a27381732173807387a182a19671862176219840321084a7617582a3a27381732173807387a182a197317621a9409140321061758273817321739143904340317621321043a787a32173a073a072a37153717031 box27686_23_gram1746_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xb1a6ba96ba8686a561a596a3b193a983a6738573a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a321739671862176219840321086b984a798b6617582a3a27381732173807387a182a19671862176219840 box27686_23_gram1746_run32_eq (box27686_23_gram1746_run64_eq))

def box27686_23_gram1746 : Tree 12 := .close 81 0xb1a6ba96ba8686a561a596a3b193a983a6738573a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a321739671862176219840321086b984a798b6617582a3a27381732173807387a182a19671862176219840321084a7617582a3a27381732173807387a182a197317621a9409140321061758273817321739143904340317621321043a787a32173a073a072a37153717031
private theorem box27686_23_gram1746_checked : box27686_23_gram1746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1742_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1746_run (by decide +kernel)

def box27686_23_gram1742 : Tree 12 := .split 4 0x87a175a154a1a471 3 7 (48432733406125) box27686_23_gram1743 box27686_23_gram1746
private theorem box27686_23_gram1742_checked : box27686_23_gram1742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1738_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1742_run box27686_23_gram1742_left_eq box27686_23_gram1742_right_eq box27686_23_gram1743_checked box27686_23_gram1746_checked

def box27686_23_gram1738 : Tree 12 := .split 20 0x21733210217332102173321061a52173a65376536352537132105273217375a1a371537143713210 1 10 (128228193209665) box27686_23_gram1739 box27686_23_gram1742
private theorem box27686_23_gram1738_checked : box27686_23_gram1738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1737_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1738_run box27686_23_gram1738_left_eq box27686_23_gram1738_right_eq box27686_23_gram1739_checked box27686_23_gram1742_checked

private def box27686_23_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1737_right.bind (run row27686Orientation.signs 20 0x321076212130321061757621213032102173321061522130321052732173765375a1547153714371))).map Grid.toRows)
private def box27686_23_gram1747_run0 : Option (Grid 12) := box27686_23_gram1747_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1747_run0_eq : (box27686_23_gram1737_right.bind (run row27686Orientation.signs 20 0x321076212130321061757621213032102173321061522130321052732173765375a1547153714371)) = box27686_23_gram1747_run0 := by decide +kernel

private theorem box27686_23_gram1747_run : box27686_23_gram1737_right.bind (run row27686Orientation.signs 20 0x321076212130321061757621213032102173321061522130321052732173765375a1547153714371) = box27686_23_gram1747_run0 :=
  box27686_23_gram1747_run0_eq

private def box27686_23_gram1747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1747_run0 0 0 1 10 (128228193209665) false).map Grid.toRows)
private def box27686_23_gram1747_left : Option (Grid 12) := box27686_23_gram1747_leftRows.map Grid.ofRows
private theorem box27686_23_gram1747_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1747_run0 0 0 1 10 (128228193209665) false = box27686_23_gram1747_left := by decide +kernel

private def box27686_23_gram1747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1747_run0 0 0 1 10 (128228193209665) true).map Grid.toRows)
private def box27686_23_gram1747_right : Option (Grid 12) := box27686_23_gram1747_rightRows.map Grid.ofRows
private theorem box27686_23_gram1747_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1747_run0 0 0 1 10 (128228193209665) true = box27686_23_gram1747_right := by decide +kernel

private def box27686_23_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1747_left.bind (run row27686Orientation.signs 21 0x87a196406475817387a164a582738173914364714031a621602143a7617587a3a27375a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram1748_run0 : Option (Grid 12) := box27686_23_gram1748_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1748_run0_eq : (box27686_23_gram1747_left.bind (run row27686Orientation.signs 21 0x87a196406475817387a164a582738173914364714031a621602143a7617587a3a27375a154a1a471a371)) = box27686_23_gram1748_run0 := by decide +kernel

private theorem box27686_23_gram1748_run : box27686_23_gram1747_left.bind (run row27686Orientation.signs 21 0x87a196406475817387a164a582738173914364714031a621602143a7617587a3a27375a154a1a471a371) = box27686_23_gram1748_run0 :=
  box27686_23_gram1748_run0_eq

private def box27686_23_gram1748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1748_run0 0 0 3 7 (48432733406125) false).map Grid.toRows)
private def box27686_23_gram1748_left : Option (Grid 12) := box27686_23_gram1748_leftRows.map Grid.ofRows
private theorem box27686_23_gram1748_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1748_run0 0 0 3 7 (48432733406125) false = box27686_23_gram1748_left := by decide +kernel

private def box27686_23_gram1748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1748_run0 0 0 3 7 (48432733406125) true).map Grid.toRows)
private def box27686_23_gram1748_right : Option (Grid 12) := box27686_23_gram1748_rightRows.map Grid.ofRows
private theorem box27686_23_gram1748_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1748_run0 0 0 3 7 (48432733406125) true = box27686_23_gram1748_right := by decide +kernel

private def box27686_23_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1748_left.bind (run row27686Orientation.signs 32 0x43b6b3a6ba96b4964396ba86b48686a564a56375a97497a396a385a375a36493a6738573a963a65384a2a38276326371826185414231762196402130321086b963b996b8b39898b661a56475a97482a3a273817387a19731a621862176216021984096402130321096b884a798b66475617582a3a273817321738073975395439143703287a182a16471403186217621602198402130321084a743a7957487a382a3a27382738173217380737032a371537197317031))).map Grid.toRows)
private def box27686_23_gram1749_run0 : Option (Grid 12) := box27686_23_gram1749_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1749_run0_eq : (box27686_23_gram1748_left.bind (run row27686Orientation.signs 32 0x43b6b3a6ba96b4964396ba86b48686a564a56375a97497a396a385a375a36493a6738573a963a65384a2a38276326371826185414231762196402130321086b963b996b8b39898b661a56475a97482a3a273817387a19731a621862176216021984096402130321096b884a798b66475617582a3a273817321738073975395439143703287a182a16471403186217621602198402130321084a743a7957487a382a3a27382738173217380737032a371537197317031)) = box27686_23_gram1749_run0 := by decide +kernel

private def box27686_23_gram1749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1749_run0.bind (run row27686Orientation.signs 32 0x43b6b3a6ba96b4964396ba86b48686a564a56375a97497a396a385a375a36493a6738573a963a65384a2a38276326371826185414231762196402130321086b963b996b8b39898b661a56475a97482a3a273817387a19731a621862176216021984096402130321096b884a798b66475617582a3a273))).map Grid.toRows)
private def box27686_23_gram1749_run32 : Option (Grid 12) := box27686_23_gram1749_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1749_run32_eq : (box27686_23_gram1749_run0.bind (run row27686Orientation.signs 32 0x43b6b3a6ba96b4964396ba86b48686a564a56375a97497a396a385a375a36493a6738573a963a65384a2a38276326371826185414231762196402130321086b963b996b8b39898b661a56475a97482a3a273817387a19731a621862176216021984096402130321096b884a798b66475617582a3a273)) = box27686_23_gram1749_run32 := by decide +kernel

private def box27686_23_gram1749_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1749_run32.bind (run row27686Orientation.signs 27 0x43b6b3a6ba96b4964396ba86b48686a564a56375a97497a396a385a375a36493a6738573a963a65384a2a38276326371826185414231))).map Grid.toRows)
private def box27686_23_gram1749_run64 : Option (Grid 12) := box27686_23_gram1749_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1749_run64_eq : (box27686_23_gram1749_run32.bind (run row27686Orientation.signs 27 0x43b6b3a6ba96b4964396ba86b48686a564a56375a97497a396a385a375a36493a6738573a963a65384a2a38276326371826185414231)) = box27686_23_gram1749_run64 := by decide +kernel

private theorem box27686_23_gram1749_run : box27686_23_gram1748_left.bind (run row27686Orientation.signs 91 0x43b6b3a6ba96b4964396ba86b48686a564a56375a97497a396a385a375a36493a6738573a963a65384a2a38276326371826185414231762196402130321086b963b996b8b39898b661a56475a97482a3a273817387a19731a621862176216021984096402130321096b884a798b66475617582a3a273817321738073975395439143703287a182a16471403186217621602198402130321084a743a7957487a382a3a27382738173217380737032a371537197317031) = box27686_23_gram1749_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x43b6b3a6ba96b4964396ba86b48686a564a56375a97497a396a385a375a36493a6738573a963a65384a2a38276326371826185414231762196402130321086b963b996b8b39898b661a56475a97482a3a273817387a19731a621862176216021984096402130321096b884a798b66475617582a3a273817321738073975395439143703287a182a16471403186217621602198402130321084a743a7957487a382a3a27382738173217380737032a371537197317031 box27686_23_gram1749_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x43b6b3a6ba96b4964396ba86b48686a564a56375a97497a396a385a375a36493a6738573a963a65384a2a38276326371826185414231762196402130321086b963b996b8b39898b661a56475a97482a3a273817387a19731a621862176216021984096402130321096b884a798b66475617582a3a273 box27686_23_gram1749_run32_eq (box27686_23_gram1749_run64_eq))

def box27686_23_gram1749 : Tree 12 := .close 91 0x43b6b3a6ba96b4964396ba86b48686a564a56375a97497a396a385a375a36493a6738573a963a65384a2a38276326371826185414231762196402130321086b963b996b8b39898b661a56475a97482a3a273817387a19731a621862176216021984096402130321096b884a798b66475617582a3a273817321738073975395439143703287a182a16471403186217621602198402130321084a743a7957487a382a3a27382738173217380737032a371537197317031
private theorem box27686_23_gram1749_checked : box27686_23_gram1749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1748_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1749_run (by decide +kernel)

private def box27686_23_gram1750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1748_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686219840964086b996b898b684a164716371826186217621984096402130321096b884a798b66475617582a3a2738173807387a182a16471403186217621602198402130321084a743a787a382a3a273817321738073a37143717031))).map Grid.toRows)
private def box27686_23_gram1750_run0 : Option (Grid 12) := box27686_23_gram1750_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1750_run0_eq : (box27686_23_gram1748_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686219840964086b996b898b684a164716371826186217621984096402130321096b884a798b66475617582a3a2738173807387a182a16471403186217621602198402130321084a743a787a382a3a273817321738073a37143717031)) = box27686_23_gram1750_run0 := by decide +kernel

private def box27686_23_gram1750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1750_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b686219840964086b996b898b684a16471637182618621762198409640))).map Grid.toRows)
private def box27686_23_gram1750_run32 : Option (Grid 12) := box27686_23_gram1750_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1750_run32_eq : (box27686_23_gram1750_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b686219840964086b996b898b684a16471637182618621762198409640)) = box27686_23_gram1750_run32 := by decide +kernel

private theorem box27686_23_gram1750_run : box27686_23_gram1748_right.bind (run row27686Orientation.signs 50 0x63b996b8b39898b686219840964086b996b898b684a164716371826186217621984096402130321096b884a798b66475617582a3a2738173807387a182a16471403186217621602198402130321084a743a787a382a3a273817321738073a37143717031) = box27686_23_gram1750_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b686219840964086b996b898b684a164716371826186217621984096402130321096b884a798b66475617582a3a2738173807387a182a16471403186217621602198402130321084a743a787a382a3a273817321738073a37143717031 box27686_23_gram1750_run0_eq (box27686_23_gram1750_run32_eq)

def box27686_23_gram1750 : Tree 12 := .close 50 0x63b996b8b39898b686219840964086b996b898b684a164716371826186217621984096402130321096b884a798b66475617582a3a2738173807387a182a16471403186217621602198402130321084a743a787a382a3a273817321738073a37143717031
private theorem box27686_23_gram1750_checked : box27686_23_gram1750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1748_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1750_run (by decide +kernel)

def box27686_23_gram1748 : Tree 12 := .split 21 0x87a196406475817387a164a582738173914364714031a621602143a7617587a3a27375a154a1a471a371 3 7 (48432733406125) box27686_23_gram1749 box27686_23_gram1750
private theorem box27686_23_gram1748_checked : box27686_23_gram1748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1747_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1748_run box27686_23_gram1748_left_eq box27686_23_gram1748_right_eq box27686_23_gram1749_checked box27686_23_gram1750_checked

private def box27686_23_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1747_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_23_gram1751_run0 : Option (Grid 12) := box27686_23_gram1751_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1751_run0_eq : (box27686_23_gram1747_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_23_gram1751_run0 := by decide +kernel

private theorem box27686_23_gram1751_run : box27686_23_gram1747_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_23_gram1751_run0 :=
  box27686_23_gram1751_run0_eq

private def box27686_23_gram1751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1751_run0 0 0 3 7 (48432733406125) false).map Grid.toRows)
private def box27686_23_gram1751_left : Option (Grid 12) := box27686_23_gram1751_leftRows.map Grid.ofRows
private theorem box27686_23_gram1751_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1751_run0 0 0 3 7 (48432733406125) false = box27686_23_gram1751_left := by decide +kernel

private def box27686_23_gram1751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1751_run0 0 0 3 7 (48432733406125) true).map Grid.toRows)
private def box27686_23_gram1751_right : Option (Grid 12) := box27686_23_gram1751_rightRows.map Grid.ofRows
private theorem box27686_23_gram1751_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1751_run0 0 0 3 7 (48432733406125) true = box27686_23_gram1751_right := by decide +kernel

private def box27686_23_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1751_left.bind (run row27686Orientation.signs 17 0x6175957475a3b1625371973176212130321091432130321043a7617587a32173a371))).map Grid.toRows)
private def box27686_23_gram1752_run0 : Option (Grid 12) := box27686_23_gram1752_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1752_run0_eq : (box27686_23_gram1751_left.bind (run row27686Orientation.signs 17 0x6175957475a3b1625371973176212130321091432130321043a7617587a32173a371)) = box27686_23_gram1752_run0 := by decide +kernel

private theorem box27686_23_gram1752_run : box27686_23_gram1751_left.bind (run row27686Orientation.signs 17 0x6175957475a3b1625371973176212130321091432130321043a7617587a32173a371) = box27686_23_gram1752_run0 :=
  box27686_23_gram1752_run0_eq

private def box27686_23_gram1752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1752_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1752_left : Option (Grid 12) := box27686_23_gram1752_leftRows.map Grid.ofRows
private theorem box27686_23_gram1752_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1752_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1752_left := by decide +kernel

private def box27686_23_gram1752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1752_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1752_right : Option (Grid 12) := box27686_23_gram1752_rightRows.map Grid.ofRows
private theorem box27686_23_gram1752_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1752_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1752_right := by decide +kernel

private def box27686_23_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1752_left.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6987196718671637197317621617587a375a321739143a3714371))).map Grid.toRows)
private def box27686_23_gram1753_run0 : Option (Grid 12) := box27686_23_gram1753_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1753_run0_eq : (box27686_23_gram1752_left.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6987196718671637197317621617587a375a321739143a3714371)) = box27686_23_gram1753_run0 := by decide +kernel

private theorem box27686_23_gram1753_run : box27686_23_gram1752_left.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6987196718671637197317621617587a375a321739143a3714371) = box27686_23_gram1753_run0 :=
  box27686_23_gram1753_run0_eq

def box27686_23_gram1753 : Tree 12 := .close 17 0x63b996b8b39898b6987196718671637197317621617587a375a321739143a3714371
private theorem box27686_23_gram1753_checked : box27686_23_gram1753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1752_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1753_run (by decide +kernel)

private def box27686_23_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1752_right.bind (run row27686Orientation.signs 30 0xb193b173b763b791b781b38163719731762121303210b1766175b79487a375a3b193b7838173217397539543914387a175a15471a371537143717621))).map Grid.toRows)
private def box27686_23_gram1754_run0 : Option (Grid 12) := box27686_23_gram1754_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1754_run0_eq : (box27686_23_gram1752_right.bind (run row27686Orientation.signs 30 0xb193b173b763b791b781b38163719731762121303210b1766175b79487a375a3b193b7838173217397539543914387a175a15471a371537143717621)) = box27686_23_gram1754_run0 := by decide +kernel

private theorem box27686_23_gram1754_run : box27686_23_gram1752_right.bind (run row27686Orientation.signs 30 0xb193b173b763b791b781b38163719731762121303210b1766175b79487a375a3b193b7838173217397539543914387a175a15471a371537143717621) = box27686_23_gram1754_run0 :=
  box27686_23_gram1754_run0_eq

def box27686_23_gram1754 : Tree 12 := .close 30 0xb193b173b763b791b781b38163719731762121303210b1766175b79487a375a3b193b7838173217397539543914387a175a15471a371537143717621
private theorem box27686_23_gram1754_checked : box27686_23_gram1754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1752_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1754_run (by decide +kernel)

def box27686_23_gram1752 : Tree 12 := .split 17 0x6175957475a3b1625371973176212130321091432130321043a7617587a32173a371 1 7 (-31734926331189) box27686_23_gram1753 box27686_23_gram1754
private theorem box27686_23_gram1752_checked : box27686_23_gram1752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1751_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1752_run box27686_23_gram1752_left_eq box27686_23_gram1752_right_eq box27686_23_gram1753_checked box27686_23_gram1754_checked

private def box27686_23_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1751_right.bind (run row27686Orientation.signs 9 0xb16287a1954121306175403143a787a3a371))).map Grid.toRows)
private def box27686_23_gram1755_run0 : Option (Grid 12) := box27686_23_gram1755_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1755_run0_eq : (box27686_23_gram1751_right.bind (run row27686Orientation.signs 9 0xb16287a1954121306175403143a787a3a371)) = box27686_23_gram1755_run0 := by decide +kernel

private theorem box27686_23_gram1755_run : box27686_23_gram1751_right.bind (run row27686Orientation.signs 9 0xb16287a1954121306175403143a787a3a371) = box27686_23_gram1755_run0 :=
  box27686_23_gram1755_run0_eq

private def box27686_23_gram1755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1755_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1755_left : Option (Grid 12) := box27686_23_gram1755_leftRows.map Grid.ofRows
private theorem box27686_23_gram1755_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1755_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1755_left := by decide +kernel

private def box27686_23_gram1755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1755_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1755_right : Option (Grid 12) := box27686_23_gram1755_rightRows.map Grid.ofRows
private theorem box27686_23_gram1755_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1755_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1755_right := by decide +kernel

private def box27686_23_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1755_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6637596718671537197317621984084a7617587a380a381732173a07380739143904375a1a3714371))).map Grid.toRows)
private def box27686_23_gram1756_run0 : Option (Grid 12) := box27686_23_gram1756_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1756_run0_eq : (box27686_23_gram1755_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6637596718671537197317621984084a7617587a380a381732173a07380739143904375a1a3714371)) = box27686_23_gram1756_run0 := by decide +kernel

private theorem box27686_23_gram1756_run : box27686_23_gram1755_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6637596718671537197317621984084a7617587a380a381732173a07380739143904375a1a3714371) = box27686_23_gram1756_run0 :=
  box27686_23_gram1756_run0_eq

def box27686_23_gram1756 : Tree 12 := .close 24 0x63b996b8b39898b6637596718671537197317621984084a7617587a380a381732173a07380739143904375a1a3714371
private theorem box27686_23_gram1756_checked : box27686_23_gram1756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1755_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1756_run (by decide +kernel)

private def box27686_23_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1755_right.bind (run row27686Orientation.signs 31 0x81b66175b193914375a1b381867176212130321043a7b1766175b794a17487a3b193b7838173217397539543914387a175a1a4715471a371537143717621))).map Grid.toRows)
private def box27686_23_gram1757_run0 : Option (Grid 12) := box27686_23_gram1757_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1757_run0_eq : (box27686_23_gram1755_right.bind (run row27686Orientation.signs 31 0x81b66175b193914375a1b381867176212130321043a7b1766175b794a17487a3b193b7838173217397539543914387a175a1a4715471a371537143717621)) = box27686_23_gram1757_run0 := by decide +kernel

private theorem box27686_23_gram1757_run : box27686_23_gram1755_right.bind (run row27686Orientation.signs 31 0x81b66175b193914375a1b381867176212130321043a7b1766175b794a17487a3b193b7838173217397539543914387a175a1a4715471a371537143717621) = box27686_23_gram1757_run0 :=
  box27686_23_gram1757_run0_eq

def box27686_23_gram1757 : Tree 12 := .close 31 0x81b66175b193914375a1b381867176212130321043a7b1766175b794a17487a3b193b7838173217397539543914387a175a1a4715471a371537143717621
private theorem box27686_23_gram1757_checked : box27686_23_gram1757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1755_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1757_run (by decide +kernel)

def box27686_23_gram1755 : Tree 12 := .split 9 0xb16287a1954121306175403143a787a3a371 1 7 (-31734926331189) box27686_23_gram1756 box27686_23_gram1757
private theorem box27686_23_gram1755_checked : box27686_23_gram1755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1751_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1755_run box27686_23_gram1755_left_eq box27686_23_gram1755_right_eq box27686_23_gram1756_checked box27686_23_gram1757_checked

def box27686_23_gram1751 : Tree 12 := .split 1 0x75a1 3 7 (48432733406125) box27686_23_gram1752 box27686_23_gram1755
private theorem box27686_23_gram1751_checked : box27686_23_gram1751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1747_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1751_run box27686_23_gram1751_left_eq box27686_23_gram1751_right_eq box27686_23_gram1752_checked box27686_23_gram1755_checked

def box27686_23_gram1747 : Tree 12 := .split 20 0x321076212130321061757621213032102173321061522130321052732173765375a1547153714371 1 10 (128228193209665) box27686_23_gram1748 box27686_23_gram1751
private theorem box27686_23_gram1747_checked : box27686_23_gram1747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1737_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1747_run box27686_23_gram1747_left_eq box27686_23_gram1747_right_eq box27686_23_gram1748_checked box27686_23_gram1751_checked

def box27686_23_gram1737 : Tree 12 := .split 16 0x2130321021732130321021732130321021306320321043a721736072a3717031 1 7 (-37428029159915) box27686_23_gram1738 box27686_23_gram1747
theorem box27686_23_gram1737_checked : box27686_23_gram1737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1736_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1737_run box27686_23_gram1737_left_eq box27686_23_gram1737_right_eq box27686_23_gram1738_checked box27686_23_gram1747_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
