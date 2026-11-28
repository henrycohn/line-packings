module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram803_left.bind (run row27686Orientation.signs 8 0x21732130321021303210217332102173))).map Grid.toRows)
private def box27686_9_gram804_run0 : Option (Grid 12) := box27686_9_gram804_run0Rows.map Grid.ofRows
private theorem box27686_9_gram804_run0_eq : (box27686_9_gram803_left.bind (run row27686Orientation.signs 8 0x21732130321021303210217332102173)) = box27686_9_gram804_run0 := by decide +kernel

private theorem box27686_9_gram804_run : box27686_9_gram803_left.bind (run row27686Orientation.signs 8 0x21732130321021303210217332102173) = box27686_9_gram804_run0 :=
  box27686_9_gram804_run0_eq

private def box27686_9_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram804_run0 0 0 1 7 (-41842886894571) false).map Grid.toRows)
private def box27686_9_gram804_left : Option (Grid 12) := box27686_9_gram804_leftRows.map Grid.ofRows
private theorem box27686_9_gram804_left_eq : splitChild? row27686Orientation.signs box27686_9_gram804_run0 0 0 1 7 (-41842886894571) false = box27686_9_gram804_left := by decide +kernel

private def box27686_9_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram804_run0 0 0 1 7 (-41842886894571) true).map Grid.toRows)
private def box27686_9_gram804_right : Option (Grid 12) := box27686_9_gram804_rightRows.map Grid.ofRows
private theorem box27686_9_gram804_right_eq : splitChild? row27686Orientation.signs box27686_9_gram804_run0 0 0 1 7 (-41842886894571) true = box27686_9_gram804_right := by decide +kernel

private def box27686_9_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram804_left.bind (run row27686Orientation.signs 7 0x6372213032102173213032105371))).map Grid.toRows)
private def box27686_9_gram805_run0 : Option (Grid 12) := box27686_9_gram805_run0Rows.map Grid.ofRows
private theorem box27686_9_gram805_run0_eq : (box27686_9_gram804_left.bind (run row27686Orientation.signs 7 0x6372213032102173213032105371)) = box27686_9_gram805_run0 := by decide +kernel

private theorem box27686_9_gram805_run : box27686_9_gram804_left.bind (run row27686Orientation.signs 7 0x6372213032102173213032105371) = box27686_9_gram805_run0 :=
  box27686_9_gram805_run0_eq

private def box27686_9_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram805_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram805_left : Option (Grid 12) := box27686_9_gram805_leftRows.map Grid.ofRows
private theorem box27686_9_gram805_left_eq : splitChild? row27686Orientation.signs box27686_9_gram805_run0 0 0 1 10 (135438415910916) false = box27686_9_gram805_left := by decide +kernel

private def box27686_9_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram805_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram805_right : Option (Grid 12) := box27686_9_gram805_rightRows.map Grid.ofRows
private theorem box27686_9_gram805_right_eq : splitChild? row27686Orientation.signs box27686_9_gram805_run0 0 0 1 10 (135438415910916) true = box27686_9_gram805_right := by decide +kernel

private def box27686_9_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram805_left.bind (run row27686Orientation.signs 10 0x63525273615253714375527387a175a154a1a471))).map Grid.toRows)
private def box27686_9_gram806_run0 : Option (Grid 12) := box27686_9_gram806_run0Rows.map Grid.ofRows
private theorem box27686_9_gram806_run0_eq : (box27686_9_gram805_left.bind (run row27686Orientation.signs 10 0x63525273615253714375527387a175a154a1a471)) = box27686_9_gram806_run0 := by decide +kernel

private theorem box27686_9_gram806_run : box27686_9_gram805_left.bind (run row27686Orientation.signs 10 0x63525273615253714375527387a175a154a1a471) = box27686_9_gram806_run0 :=
  box27686_9_gram806_run0_eq

private def box27686_9_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram806_run0 0 0 3 7 (25102864344801) false).map Grid.toRows)
private def box27686_9_gram806_left : Option (Grid 12) := box27686_9_gram806_leftRows.map Grid.ofRows
private theorem box27686_9_gram806_left_eq : splitChild? row27686Orientation.signs box27686_9_gram806_run0 0 0 3 7 (25102864344801) false = box27686_9_gram806_left := by decide +kernel

private def box27686_9_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram806_run0 0 0 3 7 (25102864344801) true).map Grid.toRows)
private def box27686_9_gram806_right : Option (Grid 12) := box27686_9_gram806_rightRows.map Grid.ofRows
private theorem box27686_9_gram806_right_eq : splitChild? row27686Orientation.signs box27686_9_gram806_run0 0 0 3 7 (25102864344801) true = box27686_9_gram806_right := by decide +kernel

private def box27686_9_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram806_left.bind (run row27686Orientation.signs 20 0x61a5a6212130321061a5a273217391402130321021734031a62121303210a27321737653a3714371))).map Grid.toRows)
private def box27686_9_gram807_run0 : Option (Grid 12) := box27686_9_gram807_run0Rows.map Grid.ofRows
private theorem box27686_9_gram807_run0_eq : (box27686_9_gram806_left.bind (run row27686Orientation.signs 20 0x61a5a6212130321061a5a273217391402130321021734031a62121303210a27321737653a3714371)) = box27686_9_gram807_run0 := by decide +kernel

private theorem box27686_9_gram807_run : box27686_9_gram806_left.bind (run row27686Orientation.signs 20 0x61a5a6212130321061a5a273217391402130321021734031a62121303210a27321737653a3714371) = box27686_9_gram807_run0 :=
  box27686_9_gram807_run0_eq

private def box27686_9_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram807_run0 0 0 1 7 (-53542328021615) false).map Grid.toRows)
private def box27686_9_gram807_left : Option (Grid 12) := box27686_9_gram807_leftRows.map Grid.ofRows
private theorem box27686_9_gram807_left_eq : splitChild? row27686Orientation.signs box27686_9_gram807_run0 0 0 1 7 (-53542328021615) false = box27686_9_gram807_left := by decide +kernel

private def box27686_9_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram807_run0 0 0 1 7 (-53542328021615) true).map Grid.toRows)
private def box27686_9_gram807_right : Option (Grid 12) := box27686_9_gram807_rightRows.map Grid.ofRows
private theorem box27686_9_gram807_right_eq : splitChild? row27686Orientation.signs box27686_9_gram807_run0 0 0 1 7 (-53542328021615) true = box27686_9_gram807_right := by decide +kernel

private def box27686_9_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram807_left.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b682a38273987196718671973161a587a39143a3714371a6217621))).map Grid.toRows)
private def box27686_9_gram808_run0 : Option (Grid 12) := box27686_9_gram808_run0Rows.map Grid.ofRows
private theorem box27686_9_gram808_run0_eq : (box27686_9_gram807_left.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b682a38273987196718671973161a587a39143a3714371a6217621)) = box27686_9_gram808_run0 := by decide +kernel

private theorem box27686_9_gram808_run : box27686_9_gram807_left.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b682a38273987196718671973161a587a39143a3714371a6217621) = box27686_9_gram808_run0 :=
  box27686_9_gram808_run0_eq

def box27686_9_gram808 : Tree 12 := .close 19 0x81628132826186b996b898b682a38273987196718671973161a587a39143a3714371a6217621
private theorem box27686_9_gram808_checked : box27686_9_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram807_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram808_run (by decide +kernel)

private def box27686_9_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram807_right.bind (run row27686Orientation.signs 32 0xa153a38253628261321086b963b9b39898b661a5a273827352732173985395439671867185715471537197419731a6217621213032106175957487a375a3a27321739143a3715371437197317621))).map Grid.toRows)
private def box27686_9_gram809_run0 : Option (Grid 12) := box27686_9_gram809_run0Rows.map Grid.ofRows
private theorem box27686_9_gram809_run0_eq : (box27686_9_gram807_right.bind (run row27686Orientation.signs 32 0xa153a38253628261321086b963b9b39898b661a5a273827352732173985395439671867185715471537197419731a6217621213032106175957487a375a3a27321739143a3715371437197317621)) = box27686_9_gram809_run0 := by decide +kernel

private def box27686_9_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram809_run0.bind (run row27686Orientation.signs 7 0xa153a38253628261321086b963b9))).map Grid.toRows)
private def box27686_9_gram809_run32 : Option (Grid 12) := box27686_9_gram809_run32Rows.map Grid.ofRows
private theorem box27686_9_gram809_run32_eq : (box27686_9_gram809_run0.bind (run row27686Orientation.signs 7 0xa153a38253628261321086b963b9)) = box27686_9_gram809_run32 := by decide +kernel

private theorem box27686_9_gram809_run : box27686_9_gram807_right.bind (run row27686Orientation.signs 39 0xa153a38253628261321086b963b9b39898b661a5a273827352732173985395439671867185715471537197419731a6217621213032106175957487a375a3a27321739143a3715371437197317621) = box27686_9_gram809_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa153a38253628261321086b963b9b39898b661a5a273827352732173985395439671867185715471537197419731a6217621213032106175957487a375a3a27321739143a3715371437197317621 box27686_9_gram809_run0_eq (box27686_9_gram809_run32_eq)

def box27686_9_gram809 : Tree 12 := .close 39 0xa153a38253628261321086b963b9b39898b661a5a273827352732173985395439671867185715471537197419731a6217621213032106175957487a375a3a27321739143a3715371437197317621
private theorem box27686_9_gram809_checked : box27686_9_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram807_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram809_run (by decide +kernel)

def box27686_9_gram807 : Tree 12 := .split 20 0x61a5a6212130321061a5a273217391402130321021734031a62121303210a27321737653a3714371 1 7 (-53542328021615) box27686_9_gram808 box27686_9_gram809
private theorem box27686_9_gram807_checked : box27686_9_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram806_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram807_run box27686_9_gram807_left_eq box27686_9_gram807_right_eq box27686_9_gram808_checked box27686_9_gram809_checked

private def box27686_9_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram806_right.bind (run row27686Orientation.signs 28 0x61a5a62161a5a273a621321061a52173a6212130321061a5a273a6212130321061a5a621a2732173914021303210217340317653a3714371))).map Grid.toRows)
private def box27686_9_gram810_run0 : Option (Grid 12) := box27686_9_gram810_run0Rows.map Grid.ofRows
private theorem box27686_9_gram810_run0_eq : (box27686_9_gram806_right.bind (run row27686Orientation.signs 28 0x61a5a62161a5a273a621321061a52173a6212130321061a5a273a6212130321061a5a621a2732173914021303210217340317653a3714371)) = box27686_9_gram810_run0 := by decide +kernel

private theorem box27686_9_gram810_run : box27686_9_gram806_right.bind (run row27686Orientation.signs 28 0x61a5a62161a5a273a621321061a52173a6212130321061a5a273a6212130321061a5a621a2732173914021303210217340317653a3714371) = box27686_9_gram810_run0 :=
  box27686_9_gram810_run0_eq

private def box27686_9_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram810_run0 0 0 1 7 (-53542328021615) false).map Grid.toRows)
private def box27686_9_gram810_left : Option (Grid 12) := box27686_9_gram810_leftRows.map Grid.ofRows
private theorem box27686_9_gram810_left_eq : splitChild? row27686Orientation.signs box27686_9_gram810_run0 0 0 1 7 (-53542328021615) false = box27686_9_gram810_left := by decide +kernel

private def box27686_9_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram810_run0 0 0 1 7 (-53542328021615) true).map Grid.toRows)
private def box27686_9_gram810_right : Option (Grid 12) := box27686_9_gram810_rightRows.map Grid.ofRows
private theorem box27686_9_gram810_right_eq : splitChild? row27686Orientation.signs box27686_9_gram810_run0 0 0 1 7 (-53542328021615) true = box27686_9_gram810_right := by decide +kernel

private def box27686_9_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram810_left.bind (run row27686Orientation.signs 32 0xa094a974a983a073a38282619840321086b998b686a561a5849385738473a27382738173807398719671857153719741a34197314031a621762187a3a2732173914375a1a471a37143717031))).map Grid.toRows)
private def box27686_9_gram811_run0 : Option (Grid 12) := box27686_9_gram811_run0Rows.map Grid.ofRows
private theorem box27686_9_gram811_run0_eq : (box27686_9_gram810_left.bind (run row27686Orientation.signs 32 0xa094a974a983a073a38282619840321086b998b686a561a5849385738473a27382738173807398719671857153719741a34197314031a621762187a3a2732173914375a1a471a37143717031)) = box27686_9_gram811_run0 := by decide +kernel

private def box27686_9_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram811_run0.bind (run row27686Orientation.signs 6 0xa094a974a983a073a3828261))).map Grid.toRows)
private def box27686_9_gram811_run32 : Option (Grid 12) := box27686_9_gram811_run32Rows.map Grid.ofRows
private theorem box27686_9_gram811_run32_eq : (box27686_9_gram811_run0.bind (run row27686Orientation.signs 6 0xa094a974a983a073a3828261)) = box27686_9_gram811_run32 := by decide +kernel

private theorem box27686_9_gram811_run : box27686_9_gram810_left.bind (run row27686Orientation.signs 38 0xa094a974a983a073a38282619840321086b998b686a561a5849385738473a27382738173807398719671857153719741a34197314031a621762187a3a2732173914375a1a471a37143717031) = box27686_9_gram811_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa094a974a983a073a38282619840321086b998b686a561a5849385738473a27382738173807398719671857153719741a34197314031a621762187a3a2732173914375a1a471a37143717031 box27686_9_gram811_run0_eq (box27686_9_gram811_run32_eq)

def box27686_9_gram811 : Tree 12 := .close 38 0xa094a974a983a073a38282619840321086b998b686a561a5849385738473a27382738173807398719671857153719741a34197314031a621762187a3a2732173914375a1a471a37143717031
private theorem box27686_9_gram811_checked : box27686_9_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram810_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram811_run (by decide +kernel)

private def box27686_9_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram810_right.bind (run row27686Orientation.signs 32 0x81628132613282612130321086b963b996b8b39898b661a582a3a27382738173217398719671867197419731a621762121303210617587a3a2732173914387a175a1a37143717621))).map Grid.toRows)
private def box27686_9_gram812_run0 : Option (Grid 12) := box27686_9_gram812_run0Rows.map Grid.ofRows
private theorem box27686_9_gram812_run0_eq : (box27686_9_gram810_right.bind (run row27686Orientation.signs 32 0x81628132613282612130321086b963b996b8b39898b661a582a3a27382738173217398719671867197419731a621762121303210617587a3a2732173914387a175a1a37143717621)) = box27686_9_gram812_run0 := by decide +kernel

private def box27686_9_gram812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram812_run0.bind (run row27686Orientation.signs 4 0x8162813261328261))).map Grid.toRows)
private def box27686_9_gram812_run32 : Option (Grid 12) := box27686_9_gram812_run32Rows.map Grid.ofRows
private theorem box27686_9_gram812_run32_eq : (box27686_9_gram812_run0.bind (run row27686Orientation.signs 4 0x8162813261328261)) = box27686_9_gram812_run32 := by decide +kernel

private theorem box27686_9_gram812_run : box27686_9_gram810_right.bind (run row27686Orientation.signs 36 0x81628132613282612130321086b963b996b8b39898b661a582a3a27382738173217398719671867197419731a621762121303210617587a3a2732173914387a175a1a37143717621) = box27686_9_gram812_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x81628132613282612130321086b963b996b8b39898b661a582a3a27382738173217398719671867197419731a621762121303210617587a3a2732173914387a175a1a37143717621 box27686_9_gram812_run0_eq (box27686_9_gram812_run32_eq)

def box27686_9_gram812 : Tree 12 := .close 36 0x81628132613282612130321086b963b996b8b39898b661a582a3a27382738173217398719671867197419731a621762121303210617587a3a2732173914387a175a1a37143717621
private theorem box27686_9_gram812_checked : box27686_9_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram810_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram812_run (by decide +kernel)

def box27686_9_gram810 : Tree 12 := .split 28 0x61a5a62161a5a273a621321061a52173a6212130321061a5a273a6212130321061a5a621a2732173914021303210217340317653a3714371 1 7 (-53542328021615) box27686_9_gram811 box27686_9_gram812
private theorem box27686_9_gram810_checked : box27686_9_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram806_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram810_run box27686_9_gram810_left_eq box27686_9_gram810_right_eq box27686_9_gram811_checked box27686_9_gram812_checked

def box27686_9_gram806 : Tree 12 := .split 10 0x63525273615253714375527387a175a154a1a471 3 7 (25102864344801) box27686_9_gram807 box27686_9_gram810
private theorem box27686_9_gram806_checked : box27686_9_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram805_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram806_run box27686_9_gram806_left_eq box27686_9_gram806_right_eq box27686_9_gram807_checked box27686_9_gram810_checked

private def box27686_9_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram805_right.bind (run row27686Orientation.signs 6 0x7653437587a175a154a1a471))).map Grid.toRows)
private def box27686_9_gram813_run0 : Option (Grid 12) := box27686_9_gram813_run0Rows.map Grid.ofRows
private theorem box27686_9_gram813_run0_eq : (box27686_9_gram805_right.bind (run row27686Orientation.signs 6 0x7653437587a175a154a1a471)) = box27686_9_gram813_run0 := by decide +kernel

private theorem box27686_9_gram813_run : box27686_9_gram805_right.bind (run row27686Orientation.signs 6 0x7653437587a175a154a1a471) = box27686_9_gram813_run0 :=
  box27686_9_gram813_run0_eq

private def box27686_9_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram813_run0 0 0 3 7 (25102864344801) false).map Grid.toRows)
private def box27686_9_gram813_left : Option (Grid 12) := box27686_9_gram813_leftRows.map Grid.ofRows
private theorem box27686_9_gram813_left_eq : splitChild? row27686Orientation.signs box27686_9_gram813_run0 0 0 3 7 (25102864344801) false = box27686_9_gram813_left := by decide +kernel

private def box27686_9_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram813_run0 0 0 3 7 (25102864344801) true).map Grid.toRows)
private def box27686_9_gram813_right : Option (Grid 12) := box27686_9_gram813_rightRows.map Grid.ofRows
private theorem box27686_9_gram813_right_eq : splitChild? row27686Orientation.signs box27686_9_gram813_run0 0 0 3 7 (25102864344801) true = box27686_9_gram813_right := by decide +kernel

private def box27686_9_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram813_left.bind (run row27686Orientation.signs 32 0x61a5a2738273a6212130321061a5a2732173a6212130321021732130321061a5a2732173914021303210217340312130321043a787a375a32173a37153714371))).map Grid.toRows)
private def box27686_9_gram814_run0 : Option (Grid 12) := box27686_9_gram814_run0Rows.map Grid.ofRows
private theorem box27686_9_gram814_run0_eq : (box27686_9_gram813_left.bind (run row27686Orientation.signs 32 0x61a5a2738273a6212130321061a5a2732173a6212130321021732130321061a5a2732173914021303210217340312130321043a787a375a32173a37153714371)) = box27686_9_gram814_run0 := by decide +kernel

private theorem box27686_9_gram814_run : box27686_9_gram813_left.bind (run row27686Orientation.signs 32 0x61a5a2738273a6212130321061a5a2732173a6212130321021732130321061a5a2732173914021303210217340312130321043a787a375a32173a37153714371) = box27686_9_gram814_run0 :=
  box27686_9_gram814_run0_eq

private def box27686_9_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram814_run0 0 0 1 7 (-53542328021615) false).map Grid.toRows)
private def box27686_9_gram814_left : Option (Grid 12) := box27686_9_gram814_leftRows.map Grid.ofRows
private theorem box27686_9_gram814_left_eq : splitChild? row27686Orientation.signs box27686_9_gram814_run0 0 0 1 7 (-53542328021615) false = box27686_9_gram814_left := by decide +kernel

private def box27686_9_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram814_run0 0 0 1 7 (-53542328021615) true).map Grid.toRows)
private def box27686_9_gram814_right : Option (Grid 12) := box27686_9_gram814_rightRows.map Grid.ofRows
private theorem box27686_9_gram814_right_eq : splitChild? row27686Orientation.signs box27686_9_gram814_run0 0 0 1 7 (-53542328021615) true = box27686_9_gram814_right := by decide +kernel

private def box27686_9_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram814_left.bind (run row27686Orientation.signs 32 0x7196917661759765957475a3976375637653a38276329671637182619731914086b963b9b39898b661a58273985395439671547197314031a621862143a761a5957487a375a38573a2739143a4715471a371537143718261a62186217621))).map Grid.toRows)
private def box27686_9_gram815_run0 : Option (Grid 12) := box27686_9_gram815_run0Rows.map Grid.ofRows
private theorem box27686_9_gram815_run0_eq : (box27686_9_gram814_left.bind (run row27686Orientation.signs 32 0x7196917661759765957475a3976375637653a38276329671637182619731914086b963b9b39898b661a58273985395439671547197314031a621862143a761a5957487a375a38573a2739143a4715471a371537143718261a62186217621)) = box27686_9_gram815_run0 := by decide +kernel

private def box27686_9_gram815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram815_run0.bind (run row27686Orientation.signs 15 0x7196917661759765957475a3976375637653a38276329671637182619731))).map Grid.toRows)
private def box27686_9_gram815_run32 : Option (Grid 12) := box27686_9_gram815_run32Rows.map Grid.ofRows
private theorem box27686_9_gram815_run32_eq : (box27686_9_gram815_run0.bind (run row27686Orientation.signs 15 0x7196917661759765957475a3976375637653a38276329671637182619731)) = box27686_9_gram815_run32 := by decide +kernel

private theorem box27686_9_gram815_run : box27686_9_gram814_left.bind (run row27686Orientation.signs 47 0x7196917661759765957475a3976375637653a38276329671637182619731914086b963b9b39898b661a58273985395439671547197314031a621862143a761a5957487a375a38573a2739143a4715471a371537143718261a62186217621) = box27686_9_gram815_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x7196917661759765957475a3976375637653a38276329671637182619731914086b963b9b39898b661a58273985395439671547197314031a621862143a761a5957487a375a38573a2739143a4715471a371537143718261a62186217621 box27686_9_gram815_run0_eq (box27686_9_gram815_run32_eq)

def box27686_9_gram815 : Tree 12 := .close 47 0x7196917661759765957475a3976375637653a38276329671637182619731914086b963b9b39898b661a58273985395439671547197314031a621862143a761a5957487a375a38573a2739143a4715471a371537143718261a62186217621
private theorem box27686_9_gram815_checked : box27686_9_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram814_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram815_run (by decide +kernel)

private def box27686_9_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram814_right.bind (run row27686Orientation.signs 21 0x3265639464935273967164719731762164756375617575a3217391435471a37163715371437164517621))).map Grid.toRows)
private def box27686_9_gram816_run0 : Option (Grid 12) := box27686_9_gram816_run0Rows.map Grid.ofRows
private theorem box27686_9_gram816_run0_eq : (box27686_9_gram814_right.bind (run row27686Orientation.signs 21 0x3265639464935273967164719731762164756375617575a3217391435471a37163715371437164517621)) = box27686_9_gram816_run0 := by decide +kernel

private theorem box27686_9_gram816_run : box27686_9_gram814_right.bind (run row27686Orientation.signs 21 0x3265639464935273967164719731762164756375617575a3217391435471a37163715371437164517621) = box27686_9_gram816_run0 :=
  box27686_9_gram816_run0_eq

def box27686_9_gram816 : Tree 12 := .close 21 0x3265639464935273967164719731762164756375617575a3217391435471a37163715371437164517621
private theorem box27686_9_gram816_checked : box27686_9_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram814_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram816_run (by decide +kernel)

def box27686_9_gram814 : Tree 12 := .split 32 0x61a5a2738273a6212130321061a5a2732173a6212130321021732130321061a5a2732173914021303210217340312130321043a787a375a32173a37153714371 1 7 (-53542328021615) box27686_9_gram815 box27686_9_gram816
private theorem box27686_9_gram814_checked : box27686_9_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram813_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram814_run box27686_9_gram814_left_eq box27686_9_gram814_right_eq box27686_9_gram815_checked box27686_9_gram816_checked

private def box27686_9_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram813_right.bind (run row27686Orientation.signs 28 0x61a5a62161a5a621321061a52173a6212130321061a5a2738273217321303210217391402130321040312130321043a787a32173a3714371))).map Grid.toRows)
private def box27686_9_gram817_run0 : Option (Grid 12) := box27686_9_gram817_run0Rows.map Grid.ofRows
private theorem box27686_9_gram817_run0_eq : (box27686_9_gram813_right.bind (run row27686Orientation.signs 28 0x61a5a62161a5a621321061a52173a6212130321061a5a2738273217321303210217391402130321040312130321043a787a32173a3714371)) = box27686_9_gram817_run0 := by decide +kernel

private theorem box27686_9_gram817_run : box27686_9_gram813_right.bind (run row27686Orientation.signs 28 0x61a5a62161a5a621321061a52173a6212130321061a5a2738273217321303210217391402130321040312130321043a787a32173a3714371) = box27686_9_gram817_run0 :=
  box27686_9_gram817_run0_eq

private def box27686_9_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram817_run0 0 0 1 7 (-53542328021615) false).map Grid.toRows)
private def box27686_9_gram817_left : Option (Grid 12) := box27686_9_gram817_leftRows.map Grid.ofRows
private theorem box27686_9_gram817_left_eq : splitChild? row27686Orientation.signs box27686_9_gram817_run0 0 0 1 7 (-53542328021615) false = box27686_9_gram817_left := by decide +kernel

private def box27686_9_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram817_run0 0 0 1 7 (-53542328021615) true).map Grid.toRows)
private def box27686_9_gram817_right : Option (Grid 12) := box27686_9_gram817_rightRows.map Grid.ofRows
private theorem box27686_9_gram817_right_eq : splitChild? row27686Orientation.signs box27686_9_gram817_run0 0 0 1 7 (-53542328021615) true = box27686_9_gram817_right := by decide +kernel

private def box27686_9_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram817_left.bind (run row27686Orientation.signs 32 0x63b8b3a6637575a3a653a382a632763282618621321086b963b9b39898b661a59671537182619731a6218621984086b998b661a5827321738091967182619741a62186217621632198409140321086b998b661a521738073914396718261974197314031a6218621762198409140321084a743a761a587a3a273827321738073914382617051a341504150314031a6218621321043a787a375a3a2732173a4715471a371537143717031))).map Grid.toRows)
private def box27686_9_gram818_run0 : Option (Grid 12) := box27686_9_gram818_run0Rows.map Grid.ofRows
private theorem box27686_9_gram818_run0_eq : (box27686_9_gram817_left.bind (run row27686Orientation.signs 32 0x63b8b3a6637575a3a653a382a632763282618621321086b963b9b39898b661a59671537182619731a6218621984086b998b661a5827321738091967182619741a62186217621632198409140321086b998b661a521738073914396718261974197314031a6218621762198409140321084a743a761a587a3a273827321738073914382617051a341504150314031a6218621321043a787a375a3a2732173a4715471a371537143717031)) = box27686_9_gram818_run0 := by decide +kernel

private def box27686_9_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram818_run0.bind (run row27686Orientation.signs 32 0x63b8b3a6637575a3a653a382a632763282618621321086b963b9b39898b661a59671537182619731a6218621984086b998b661a5827321738091967182619741a62186217621632198409140321086b998b661a521738073914396718261974197314031a62186217621))).map Grid.toRows)
private def box27686_9_gram818_run32 : Option (Grid 12) := box27686_9_gram818_run32Rows.map Grid.ofRows
private theorem box27686_9_gram818_run32_eq : (box27686_9_gram818_run0.bind (run row27686Orientation.signs 32 0x63b8b3a6637575a3a653a382a632763282618621321086b963b9b39898b661a59671537182619731a6218621984086b998b661a5827321738091967182619741a62186217621632198409140321086b998b661a521738073914396718261974197314031a62186217621)) = box27686_9_gram818_run32 := by decide +kernel

private def box27686_9_gram818_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram818_run32.bind (run row27686Orientation.signs 21 0x63b8b3a6637575a3a653a382a632763282618621321086b963b9b39898b661a59671537182619731a621))).map Grid.toRows)
private def box27686_9_gram818_run64 : Option (Grid 12) := box27686_9_gram818_run64Rows.map Grid.ofRows
private theorem box27686_9_gram818_run64_eq : (box27686_9_gram818_run32.bind (run row27686Orientation.signs 21 0x63b8b3a6637575a3a653a382a632763282618621321086b963b9b39898b661a59671537182619731a621)) = box27686_9_gram818_run64 := by decide +kernel

private theorem box27686_9_gram818_run : box27686_9_gram817_left.bind (run row27686Orientation.signs 85 0x63b8b3a6637575a3a653a382a632763282618621321086b963b9b39898b661a59671537182619731a6218621984086b998b661a5827321738091967182619741a62186217621632198409140321086b998b661a521738073914396718261974197314031a6218621762198409140321084a743a761a587a3a273827321738073914382617051a341504150314031a6218621321043a787a375a3a2732173a4715471a371537143717031) = box27686_9_gram818_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x63b8b3a6637575a3a653a382a632763282618621321086b963b9b39898b661a59671537182619731a6218621984086b998b661a5827321738091967182619741a62186217621632198409140321086b998b661a521738073914396718261974197314031a6218621762198409140321084a743a761a587a3a273827321738073914382617051a341504150314031a6218621321043a787a375a3a2732173a4715471a371537143717031 box27686_9_gram818_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x63b8b3a6637575a3a653a382a632763282618621321086b963b9b39898b661a59671537182619731a6218621984086b998b661a5827321738091967182619741a62186217621632198409140321086b998b661a521738073914396718261974197314031a62186217621 box27686_9_gram818_run32_eq (box27686_9_gram818_run64_eq))

def box27686_9_gram818 : Tree 12 := .close 85 0x63b8b3a6637575a3a653a382a632763282618621321086b963b9b39898b661a59671537182619731a6218621984086b998b661a5827321738091967182619741a62186217621632198409140321086b998b661a521738073914396718261974197314031a6218621762198409140321084a743a761a587a3a273827321738073914382617051a341504150314031a6218621321043a787a375a3a2732173a4715471a371537143717031
private theorem box27686_9_gram818_checked : box27686_9_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram817_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram818_run (by decide +kernel)

private def box27686_9_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram817_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b7946174b764765497a375a3b4936493b193a963a6537653a382b16276326471547182617621a9402130321086b963b9b39898b664756375617575a3a27382732173a07398539543967186715471537164519731403176212130321043a76175a974957487a375a3857321739143a471a37153714371973170317621))).map Grid.toRows)
private def box27686_9_gram819_run0 : Option (Grid 12) := box27686_9_gram819_run0Rows.map Grid.ofRows
private theorem box27686_9_gram819_run0_eq : (box27686_9_gram817_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b7946174b764765497a375a3b4936493b193a963a6537653a382b16276326471547182617621a9402130321086b963b9b39898b664756375617575a3a27382732173a07398539543967186715471537164519731403176212130321043a76175a974957487a375a3857321739143a471a37153714371973170317621)) = box27686_9_gram819_run0 := by decide +kernel

private def box27686_9_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram819_run0.bind (run row27686Orientation.signs 32 0x81b6b1766175b7946174b764765497a375a3b4936493b193a963a6537653a382b16276326471547182617621a9402130321086b963b9b39898b664756375617575a3))).map Grid.toRows)
private def box27686_9_gram819_run32 : Option (Grid 12) := box27686_9_gram819_run32Rows.map Grid.ofRows
private theorem box27686_9_gram819_run32_eq : (box27686_9_gram819_run0.bind (run row27686Orientation.signs 32 0x81b6b1766175b7946174b764765497a375a3b4936493b193a963a6537653a382b16276326471547182617621a9402130321086b963b9b39898b664756375617575a3)) = box27686_9_gram819_run32 := by decide +kernel

private def box27686_9_gram819_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram819_run32.bind (run row27686Orientation.signs 1 0x81b6))).map Grid.toRows)
private def box27686_9_gram819_run64 : Option (Grid 12) := box27686_9_gram819_run64Rows.map Grid.ofRows
private theorem box27686_9_gram819_run64_eq : (box27686_9_gram819_run32.bind (run row27686Orientation.signs 1 0x81b6)) = box27686_9_gram819_run64 := by decide +kernel

private theorem box27686_9_gram819_run : box27686_9_gram817_right.bind (run row27686Orientation.signs 65 0x81b6b1766175b7946174b764765497a375a3b4936493b193a963a6537653a382b16276326471547182617621a9402130321086b963b9b39898b664756375617575a3a27382732173a07398539543967186715471537164519731403176212130321043a76175a974957487a375a3857321739143a471a37153714371973170317621) = box27686_9_gram819_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x81b6b1766175b7946174b764765497a375a3b4936493b193a963a6537653a382b16276326471547182617621a9402130321086b963b9b39898b664756375617575a3a27382732173a07398539543967186715471537164519731403176212130321043a76175a974957487a375a3857321739143a471a37153714371973170317621 box27686_9_gram819_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x81b6b1766175b7946174b764765497a375a3b4936493b193a963a6537653a382b16276326471547182617621a9402130321086b963b9b39898b664756375617575a3 box27686_9_gram819_run32_eq (box27686_9_gram819_run64_eq))

def box27686_9_gram819 : Tree 12 := .close 65 0x81b6b1766175b7946174b764765497a375a3b4936493b193a963a6537653a382b16276326471547182617621a9402130321086b963b9b39898b664756375617575a3a27382732173a07398539543967186715471537164519731403176212130321043a76175a974957487a375a3857321739143a471a37153714371973170317621
private theorem box27686_9_gram819_checked : box27686_9_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram817_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram819_run (by decide +kernel)

def box27686_9_gram817 : Tree 12 := .split 28 0x61a5a62161a5a621321061a52173a6212130321061a5a2738273217321303210217391402130321040312130321043a787a32173a3714371 1 7 (-53542328021615) box27686_9_gram818 box27686_9_gram819
private theorem box27686_9_gram817_checked : box27686_9_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram813_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram817_run box27686_9_gram817_left_eq box27686_9_gram817_right_eq box27686_9_gram818_checked box27686_9_gram819_checked

def box27686_9_gram813 : Tree 12 := .split 6 0x7653437587a175a154a1a471 3 7 (25102864344801) box27686_9_gram814 box27686_9_gram817
private theorem box27686_9_gram813_checked : box27686_9_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram805_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram813_run box27686_9_gram813_left_eq box27686_9_gram813_right_eq box27686_9_gram814_checked box27686_9_gram817_checked

def box27686_9_gram805 : Tree 12 := .split 7 0x6372213032102173213032105371 1 10 (135438415910916) box27686_9_gram806 box27686_9_gram813
private theorem box27686_9_gram805_checked : box27686_9_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram804_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram805_run box27686_9_gram805_left_eq box27686_9_gram805_right_eq box27686_9_gram806_checked box27686_9_gram813_checked

private def box27686_9_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram804_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398539543a38286718571547153714371827182617621732196409540213032106475617587a375a3a273a382607254715371827182615031403176217321602164909640213032106475617587a375a3a2732173a382607264327132703264715471637153714371827182614031862176217321602121303210617587a375a3a2738273217343727132a371537143714231762173212130321043a787a375a32173765361527132a471a371537173212130321075a35273217371325371954121306320321075a3217387a15471a371537121303210))).map Grid.toRows)
private def box27686_9_gram820_run0 : Option (Grid 12) := box27686_9_gram820_run0Rows.map Grid.ofRows
private theorem box27686_9_gram820_run0_eq : (box27686_9_gram804_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398539543a38286718571547153714371827182617621732196409540213032106475617587a375a3a273a382607254715371827182615031403176217321602164909640213032106475617587a375a3a2732173a382607264327132703264715471637153714371827182614031862176217321602121303210617587a375a3a2738273217343727132a371537143714231762173212130321043a787a375a32173765361527132a471a371537173212130321075a35273217371325371954121306320321075a3217387a15471a371537121303210)) = box27686_9_gram820_run0 := by decide +kernel

private def box27686_9_gram820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram820_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398539543a38286718571547153714371827182617621732196409540213032106475617587a375a3a273a382607254715371827182615031403176217321602164909640213032106475617587a375a3a2732173a382607264327132703264715471637153714371827182614031862176217321602121303210617587a375a3a2738273217343727132a37153714371423176217321))).map Grid.toRows)
private def box27686_9_gram820_run32 : Option (Grid 12) := box27686_9_gram820_run32Rows.map Grid.ofRows
private theorem box27686_9_gram820_run32_eq : (box27686_9_gram820_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398539543a38286718571547153714371827182617621732196409540213032106475617587a375a3a273a382607254715371827182615031403176217321602164909640213032106475617587a375a3a2732173a382607264327132703264715471637153714371827182614031862176217321602121303210617587a375a3a2738273217343727132a37153714371423176217321)) = box27686_9_gram820_run32 := by decide +kernel

private def box27686_9_gram820_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram820_run32.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398539543a38286718571547153714371827182617621732196409540213032106475617587a375a3a273a382607254715371827182615031403176217321602164909640213032106475617587a375a3a2732173a382))).map Grid.toRows)
private def box27686_9_gram820_run64 : Option (Grid 12) := box27686_9_gram820_run64Rows.map Grid.ofRows
private theorem box27686_9_gram820_run64_eq : (box27686_9_gram820_run32.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398539543a38286718571547153714371827182617621732196409540213032106475617587a375a3a273a382607254715371827182615031403176217321602164909640213032106475617587a375a3a2732173a382)) = box27686_9_gram820_run64 := by decide +kernel

private def box27686_9_gram820_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram820_run64.bind (run row27686Orientation.signs 16 0x63b8b39898b6637575a398539543a38286718571547153714371827182617621))).map Grid.toRows)
private def box27686_9_gram820_run96 : Option (Grid 12) := box27686_9_gram820_run96Rows.map Grid.ofRows
private theorem box27686_9_gram820_run96_eq : (box27686_9_gram820_run64.bind (run row27686Orientation.signs 16 0x63b8b39898b6637575a398539543a38286718571547153714371827182617621)) = box27686_9_gram820_run96 := by decide +kernel

private theorem box27686_9_gram820_run : box27686_9_gram804_right.bind (run row27686Orientation.signs 112 0x63b8b39898b6637575a398539543a38286718571547153714371827182617621732196409540213032106475617587a375a3a273a382607254715371827182615031403176217321602164909640213032106475617587a375a3a2732173a382607264327132703264715471637153714371827182614031862176217321602121303210617587a375a3a2738273217343727132a371537143714231762173212130321043a787a375a32173765361527132a471a371537173212130321075a35273217371325371954121306320321075a3217387a15471a371537121303210) = box27686_9_gram820_run96 :=
  run_from_eq row27686Orientation.signs 32 80 0x63b8b39898b6637575a398539543a38286718571547153714371827182617621732196409540213032106475617587a375a3a273a382607254715371827182615031403176217321602164909640213032106475617587a375a3a2732173a382607264327132703264715471637153714371827182614031862176217321602121303210617587a375a3a2738273217343727132a371537143714231762173212130321043a787a375a32173765361527132a471a371537173212130321075a35273217371325371954121306320321075a3217387a15471a371537121303210 box27686_9_gram820_run0_eq (run_from_eq row27686Orientation.signs 32 48 0x63b8b39898b6637575a398539543a38286718571547153714371827182617621732196409540213032106475617587a375a3a273a382607254715371827182615031403176217321602164909640213032106475617587a375a3a2732173a382607264327132703264715471637153714371827182614031862176217321602121303210617587a375a3a2738273217343727132a37153714371423176217321 box27686_9_gram820_run32_eq (run_from_eq row27686Orientation.signs 32 16 0x63b8b39898b6637575a398539543a38286718571547153714371827182617621732196409540213032106475617587a375a3a273a382607254715371827182615031403176217321602164909640213032106475617587a375a3a2732173a382 box27686_9_gram820_run64_eq (box27686_9_gram820_run96_eq)))

def box27686_9_gram820 : Tree 12 := .close 112 0x63b8b39898b6637575a398539543a38286718571547153714371827182617621732196409540213032106475617587a375a3a273a382607254715371827182615031403176217321602164909640213032106475617587a375a3a2732173a382607264327132703264715471637153714371827182614031862176217321602121303210617587a375a3a2738273217343727132a371537143714231762173212130321043a787a375a32173765361527132a471a371537173212130321075a35273217371325371954121306320321075a3217387a15471a371537121303210
private theorem box27686_9_gram820_checked : box27686_9_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram804_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram820_run (by decide +kernel)

def box27686_9_gram804 : Tree 12 := .split 8 0x21732130321021303210217332102173 1 7 (-41842886894571) box27686_9_gram805 box27686_9_gram820
theorem box27686_9_gram804_checked : box27686_9_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram803_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram804_run box27686_9_gram804_left_eq box27686_9_gram804_right_eq box27686_9_gram805_checked box27686_9_gram820_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
