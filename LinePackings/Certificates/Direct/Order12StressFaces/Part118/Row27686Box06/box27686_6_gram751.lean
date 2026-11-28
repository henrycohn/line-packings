module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram733_right.bind (run row27686Orientation.signs 17 0x32102130321021303210213032102130321021732130321021735471923021303210))).map Grid.toRows)
private def box27686_6_gram751_run0 : Option (Grid 12) := box27686_6_gram751_run0Rows.map Grid.ofRows
private theorem box27686_6_gram751_run0_eq : (box27686_6_gram733_right.bind (run row27686Orientation.signs 17 0x32102130321021303210213032102130321021732130321021735471923021303210)) = box27686_6_gram751_run0 := by decide +kernel

private theorem box27686_6_gram751_run : box27686_6_gram733_right.bind (run row27686Orientation.signs 17 0x32102130321021303210213032102130321021732130321021735471923021303210) = box27686_6_gram751_run0 :=
  box27686_6_gram751_run0_eq

private def box27686_6_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram751_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram751_left : Option (Grid 12) := box27686_6_gram751_leftRows.map Grid.ofRows
private theorem box27686_6_gram751_left_eq : splitChild? row27686Orientation.signs box27686_6_gram751_run0 0 0 1 10 (134486167441727) false = box27686_6_gram751_left := by decide +kernel

private def box27686_6_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram751_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram751_right : Option (Grid 12) := box27686_6_gram751_rightRows.map Grid.ofRows
private theorem box27686_6_gram751_right_eq : splitChild? row27686Orientation.signs box27686_6_gram751_run0 0 0 1 10 (134486167441727) true = box27686_6_gram751_right := by decide +kernel

private def box27686_6_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram751_left.bind (run row27686Orientation.signs 8 0x6152a273527375a154a1a471a3716320))).map Grid.toRows)
private def box27686_6_gram752_run0 : Option (Grid 12) := box27686_6_gram752_run0Rows.map Grid.ofRows
private theorem box27686_6_gram752_run0_eq : (box27686_6_gram751_left.bind (run row27686Orientation.signs 8 0x6152a273527375a154a1a471a3716320)) = box27686_6_gram752_run0 := by decide +kernel

private theorem box27686_6_gram752_run : box27686_6_gram751_left.bind (run row27686Orientation.signs 8 0x6152a273527375a154a1a471a3716320) = box27686_6_gram752_run0 :=
  box27686_6_gram752_run0_eq

private def box27686_6_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram752_run0 0 0 3 7 (48086524654056) false).map Grid.toRows)
private def box27686_6_gram752_left : Option (Grid 12) := box27686_6_gram752_leftRows.map Grid.ofRows
private theorem box27686_6_gram752_left_eq : splitChild? row27686Orientation.signs box27686_6_gram752_run0 0 0 3 7 (48086524654056) false = box27686_6_gram752_left := by decide +kernel

private def box27686_6_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram752_run0 0 0 3 7 (48086524654056) true).map Grid.toRows)
private def box27686_6_gram752_right : Option (Grid 12) := box27686_6_gram752_rightRows.map Grid.ofRows
private theorem box27686_6_gram752_right_eq : splitChild? row27686Orientation.signs box27686_6_gram752_run0 0 0 3 7 (48086524654056) true = box27686_6_gram752_right := by decide +kernel

private def box27686_6_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram752_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a5637585a375a38573a3828732537182718261a621a3219640213064a5617587a375a3a273a38264718261a621a3216021321061a5a273827387a186714031a62176212130321043a761a587a3a2732173a3715371a621))).map Grid.toRows)
private def box27686_6_gram753_run0 : Option (Grid 12) := box27686_6_gram753_run0Rows.map Grid.ofRows
private theorem box27686_6_gram753_run0_eq : (box27686_6_gram752_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a5637585a375a38573a3828732537182718261a621a3219640213064a5617587a375a3a273a38264718261a621a3216021321061a5a273827387a186714031a62176212130321043a761a587a3a2732173a3715371a621)) = box27686_6_gram753_run0 := by decide +kernel

private def box27686_6_gram753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram753_run0.bind (run row27686Orientation.signs 15 0x63b8b39898b686a5637585a375a38573a3828732537182718261a621a321))).map Grid.toRows)
private def box27686_6_gram753_run32 : Option (Grid 12) := box27686_6_gram753_run32Rows.map Grid.ofRows
private theorem box27686_6_gram753_run32_eq : (box27686_6_gram753_run0.bind (run row27686Orientation.signs 15 0x63b8b39898b686a5637585a375a38573a3828732537182718261a621a321)) = box27686_6_gram753_run32 := by decide +kernel

private theorem box27686_6_gram753_run : box27686_6_gram752_left.bind (run row27686Orientation.signs 47 0x63b8b39898b686a5637585a375a38573a3828732537182718261a621a3219640213064a5617587a375a3a273a38264718261a621a3216021321061a5a273827387a186714031a62176212130321043a761a587a3a2732173a3715371a621) = box27686_6_gram753_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b8b39898b686a5637585a375a38573a3828732537182718261a621a3219640213064a5617587a375a3a273a38264718261a621a3216021321061a5a273827387a186714031a62176212130321043a761a587a3a2732173a3715371a621 box27686_6_gram753_run0_eq (box27686_6_gram753_run32_eq)

def box27686_6_gram753 : Tree 12 := .close 47 0x63b8b39898b686a5637585a375a38573a3828732537182718261a621a3219640213064a5617587a375a3a273a38264718261a621a3216021321061a5a273827387a186714031a62176212130321043a761a587a3a2732173a3715371a621
private theorem box27686_6_gram753_checked : box27686_6_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram752_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram753_run (by decide +kernel)

private def box27686_6_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram752_right.bind (run row27686Orientation.signs 11 0x602191402130321061a54031a62143a787a3a2732173))).map Grid.toRows)
private def box27686_6_gram754_run0 : Option (Grid 12) := box27686_6_gram754_run0Rows.map Grid.ofRows
private theorem box27686_6_gram754_run0_eq : (box27686_6_gram752_right.bind (run row27686Orientation.signs 11 0x602191402130321061a54031a62143a787a3a2732173)) = box27686_6_gram754_run0 := by decide +kernel

private theorem box27686_6_gram754_run : box27686_6_gram752_right.bind (run row27686Orientation.signs 11 0x602191402130321061a54031a62143a787a3a2732173) = box27686_6_gram754_run0 :=
  box27686_6_gram754_run0_eq

private def box27686_6_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram754_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram754_left : Option (Grid 12) := box27686_6_gram754_leftRows.map Grid.ofRows
private theorem box27686_6_gram754_left_eq : splitChild? row27686Orientation.signs box27686_6_gram754_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram754_left := by decide +kernel

private def box27686_6_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram754_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram754_right : Option (Grid 12) := box27686_6_gram754_rightRows.map Grid.ofRows
private theorem box27686_6_gram754_right_eq : splitChild? row27686Orientation.signs box27686_6_gram754_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram754_right := by decide +kernel

private def box27686_6_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram754_left.bind (run row27686Orientation.signs 15 0x63b996b8b39898b698719671867163719731617587a39143a37143717621))).map Grid.toRows)
private def box27686_6_gram755_run0 : Option (Grid 12) := box27686_6_gram755_run0Rows.map Grid.ofRows
private theorem box27686_6_gram755_run0_eq : (box27686_6_gram754_left.bind (run row27686Orientation.signs 15 0x63b996b8b39898b698719671867163719731617587a39143a37143717621)) = box27686_6_gram755_run0 := by decide +kernel

private theorem box27686_6_gram755_run : box27686_6_gram754_left.bind (run row27686Orientation.signs 15 0x63b996b8b39898b698719671867163719731617587a39143a37143717621) = box27686_6_gram755_run0 :=
  box27686_6_gram755_run0_eq

def box27686_6_gram755 : Tree 12 := .close 15 0x63b996b8b39898b698719671867163719731617587a39143a37143717621
private theorem box27686_6_gram755_checked : box27686_6_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram754_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram755_run (by decide +kernel)

private def box27686_6_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram754_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a596756375957495a385a375a3857397539543a382a372a67153718271826185417621a9409740964095402130321084a743a764a56175a974957487a3a27382732173a073507387a175a1a6718671a47164715471a371973170317621))).map Grid.toRows)
private def box27686_6_gram756_run0 : Option (Grid 12) := box27686_6_gram756_run0Rows.map Grid.ofRows
private theorem box27686_6_gram756_run0_eq : (box27686_6_gram754_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a596756375957495a385a375a3857397539543a382a372a67153718271826185417621a9409740964095402130321084a743a764a56175a974957487a3a27382732173a073507387a175a1a6718671a47164715471a371973170317621)) = box27686_6_gram756_run0 := by decide +kernel

private def box27686_6_gram756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram756_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b686a596756375957495a385a375a3857397539543a382a372a67153718271))).map Grid.toRows)
private def box27686_6_gram756_run32 : Option (Grid 12) := box27686_6_gram756_run32Rows.map Grid.ofRows
private theorem box27686_6_gram756_run32_eq : (box27686_6_gram756_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b686a596756375957495a385a375a3857397539543a382a372a67153718271)) = box27686_6_gram756_run32 := by decide +kernel

private theorem box27686_6_gram756_run : box27686_6_gram754_right.bind (run row27686Orientation.signs 50 0x63b8b39898b686a596756375957495a385a375a3857397539543a382a372a67153718271826185417621a9409740964095402130321084a743a764a56175a974957487a3a27382732173a073507387a175a1a6718671a47164715471a371973170317621) = box27686_6_gram756_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b8b39898b686a596756375957495a385a375a3857397539543a382a372a67153718271826185417621a9409740964095402130321084a743a764a56175a974957487a3a27382732173a073507387a175a1a6718671a47164715471a371973170317621 box27686_6_gram756_run0_eq (box27686_6_gram756_run32_eq)

def box27686_6_gram756 : Tree 12 := .close 50 0x63b8b39898b686a596756375957495a385a375a3857397539543a382a372a67153718271826185417621a9409740964095402130321084a743a764a56175a974957487a3a27382732173a073507387a175a1a6718671a47164715471a371973170317621
private theorem box27686_6_gram756_checked : box27686_6_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram754_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram756_run (by decide +kernel)

def box27686_6_gram754 : Tree 12 := .split 11 0x602191402130321061a54031a62143a787a3a2732173 1 7 (-28594055385151) box27686_6_gram755 box27686_6_gram756
private theorem box27686_6_gram754_checked : box27686_6_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram752_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram754_run box27686_6_gram754_left_eq box27686_6_gram754_right_eq box27686_6_gram755_checked box27686_6_gram756_checked

def box27686_6_gram752 : Tree 12 := .split 8 0x6152a273527375a154a1a471a3716320 3 7 (48086524654056) box27686_6_gram753 box27686_6_gram754
private theorem box27686_6_gram752_checked : box27686_6_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram751_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram752_run box27686_6_gram752_left_eq box27686_6_gram752_right_eq box27686_6_gram753_checked box27686_6_gram754_checked

private def box27686_6_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram751_right.bind (run row27686Orientation.signs 22 0x537164518621617575a3762161a5827376a253714031a621632043a761a5a974a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_6_gram757_run0 : Option (Grid 12) := box27686_6_gram757_run0Rows.map Grid.ofRows
private theorem box27686_6_gram757_run0_eq : (box27686_6_gram751_right.bind (run row27686Orientation.signs 22 0x537164518621617575a3762161a5827376a253714031a621632043a761a5a974a27387a175a154a1a471a371)) = box27686_6_gram757_run0 := by decide +kernel

private theorem box27686_6_gram757_run : box27686_6_gram751_right.bind (run row27686Orientation.signs 22 0x537164518621617575a3762161a5827376a253714031a621632043a761a5a974a27387a175a154a1a471a371) = box27686_6_gram757_run0 :=
  box27686_6_gram757_run0_eq

private def box27686_6_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram757_run0 0 0 3 7 (48086524654056) false).map Grid.toRows)
private def box27686_6_gram757_left : Option (Grid 12) := box27686_6_gram757_leftRows.map Grid.ofRows
private theorem box27686_6_gram757_left_eq : splitChild? row27686Orientation.signs box27686_6_gram757_run0 0 0 3 7 (48086524654056) false = box27686_6_gram757_left := by decide +kernel

private def box27686_6_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram757_run0 0 0 3 7 (48086524654056) true).map Grid.toRows)
private def box27686_6_gram757_right : Option (Grid 12) := box27686_6_gram757_rightRows.map Grid.ofRows
private theorem box27686_6_gram757_right_eq : splitChild? row27686Orientation.signs box27686_6_gram757_run0 0 0 3 7 (48086524654056) true = box27686_6_gram757_right := by decide +kernel

private def box27686_6_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram757_left.bind (run row27686Orientation.signs 32 0x73627631321063b9b39898b66375617575a398a2a382a3728671537182617621a94096402130321061a5647587a375a392a3a2738273a073a382a672a3726471537182718261403176216021a9402130321043a7617587a375a3a27382732173a073a0727032a37153717031))).map Grid.toRows)
private def box27686_6_gram758_run0 : Option (Grid 12) := box27686_6_gram758_run0Rows.map Grid.ofRows
private theorem box27686_6_gram758_run0_eq : (box27686_6_gram757_left.bind (run row27686Orientation.signs 32 0x73627631321063b9b39898b66375617575a398a2a382a3728671537182617621a94096402130321061a5647587a375a392a3a2738273a073a382a672a3726471537182718261403176216021a9402130321043a7617587a375a3a27382732173a073a0727032a37153717031)) = box27686_6_gram758_run0 := by decide +kernel

private def box27686_6_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram758_run0.bind (run row27686Orientation.signs 22 0x73627631321063b9b39898b66375617575a398a2a382a3728671537182617621a94096402130321061a56475))).map Grid.toRows)
private def box27686_6_gram758_run32 : Option (Grid 12) := box27686_6_gram758_run32Rows.map Grid.ofRows
private theorem box27686_6_gram758_run32_eq : (box27686_6_gram758_run0.bind (run row27686Orientation.signs 22 0x73627631321063b9b39898b66375617575a398a2a382a3728671537182617621a94096402130321061a56475)) = box27686_6_gram758_run32 := by decide +kernel

private theorem box27686_6_gram758_run : box27686_6_gram757_left.bind (run row27686Orientation.signs 54 0x73627631321063b9b39898b66375617575a398a2a382a3728671537182617621a94096402130321061a5647587a375a392a3a2738273a073a382a672a3726471537182718261403176216021a9402130321043a7617587a375a3a27382732173a073a0727032a37153717031) = box27686_6_gram758_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x73627631321063b9b39898b66375617575a398a2a382a3728671537182617621a94096402130321061a5647587a375a392a3a2738273a073a382a672a3726471537182718261403176216021a9402130321043a7617587a375a3a27382732173a073a0727032a37153717031 box27686_6_gram758_run0_eq (box27686_6_gram758_run32_eq)

def box27686_6_gram758 : Tree 12 := .close 54 0x73627631321063b9b39898b66375617575a398a2a382a3728671537182617621a94096402130321061a5647587a375a392a3a2738273a073a382a672a3726471537182718261403176216021a9402130321043a7617587a375a3a27382732173a073a0727032a37153717031
private theorem box27686_6_gram758_checked : box27686_6_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram757_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram758_run (by decide +kernel)

private def box27686_6_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram757_right.bind (run row27686Orientation.signs 32 0xa273a263a653a382a372a6325371826186b963b996b8b39898b66375617575a382a3a2738173a3828671537182617621984096402130321084a761a5647587a375a3827381738073a382a372703264715371827182614031a6218621762160212130321043a7617587a375a3a27382732173a372a3717031))).map Grid.toRows)
private def box27686_6_gram759_run0 : Option (Grid 12) := box27686_6_gram759_run0Rows.map Grid.ofRows
private theorem box27686_6_gram759_run0_eq : (box27686_6_gram757_right.bind (run row27686Orientation.signs 32 0xa273a263a653a382a372a6325371826186b963b996b8b39898b66375617575a382a3a2738173a3828671537182617621984096402130321084a761a5647587a375a3827381738073a382a372703264715371827182614031a6218621762160212130321043a7617587a375a3a27382732173a372a3717031)) = box27686_6_gram759_run0 := by decide +kernel

private def box27686_6_gram759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram759_run0.bind (run row27686Orientation.signs 28 0xa273a263a653a382a372a6325371826186b963b996b8b39898b66375617575a382a3a2738173a38286715371826176219840964021303210))).map Grid.toRows)
private def box27686_6_gram759_run32 : Option (Grid 12) := box27686_6_gram759_run32Rows.map Grid.ofRows
private theorem box27686_6_gram759_run32_eq : (box27686_6_gram759_run0.bind (run row27686Orientation.signs 28 0xa273a263a653a382a372a6325371826186b963b996b8b39898b66375617575a382a3a2738173a38286715371826176219840964021303210)) = box27686_6_gram759_run32 := by decide +kernel

private theorem box27686_6_gram759_run : box27686_6_gram757_right.bind (run row27686Orientation.signs 60 0xa273a263a653a382a372a6325371826186b963b996b8b39898b66375617575a382a3a2738173a3828671537182617621984096402130321084a761a5647587a375a3827381738073a382a372703264715371827182614031a6218621762160212130321043a7617587a375a3a27382732173a372a3717031) = box27686_6_gram759_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xa273a263a653a382a372a6325371826186b963b996b8b39898b66375617575a382a3a2738173a3828671537182617621984096402130321084a761a5647587a375a3827381738073a382a372703264715371827182614031a6218621762160212130321043a7617587a375a3a27382732173a372a3717031 box27686_6_gram759_run0_eq (box27686_6_gram759_run32_eq)

def box27686_6_gram759 : Tree 12 := .close 60 0xa273a263a653a382a372a6325371826186b963b996b8b39898b66375617575a382a3a2738173a3828671537182617621984096402130321084a761a5647587a375a3827381738073a382a372703264715371827182614031a6218621762160212130321043a7617587a375a3a27382732173a372a3717031
private theorem box27686_6_gram759_checked : box27686_6_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram757_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram759_run (by decide +kernel)

def box27686_6_gram757 : Tree 12 := .split 22 0x537164518621617575a3762161a5827376a253714031a621632043a761a5a974a27387a175a154a1a471a371 3 7 (48086524654056) box27686_6_gram758 box27686_6_gram759
private theorem box27686_6_gram757_checked : box27686_6_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram751_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram757_run box27686_6_gram757_left_eq box27686_6_gram757_right_eq box27686_6_gram758_checked box27686_6_gram759_checked

def box27686_6_gram751 : Tree 12 := .split 17 0x32102130321021303210213032102130321021732130321021735471923021303210 1 10 (134486167441727) box27686_6_gram752 box27686_6_gram757
theorem box27686_6_gram751_checked : box27686_6_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram733_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram751_run box27686_6_gram751_left_eq box27686_6_gram751_right_eq box27686_6_gram752_checked box27686_6_gram757_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
