module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1169_left.bind (run row27686Orientation.signs 7 0x32105371637275a1a47121303210))).map Grid.toRows)
private def box27686_16_gram1170_run0 : Option (Grid 12) := box27686_16_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1170_run0_eq : (box27686_16_gram1169_left.bind (run row27686Orientation.signs 7 0x32105371637275a1a47121303210)) = box27686_16_gram1170_run0 := by decide +kernel

private theorem box27686_16_gram1170_run : box27686_16_gram1169_left.bind (run row27686Orientation.signs 7 0x32105371637275a1a47121303210) = box27686_16_gram1170_run0 :=
  box27686_16_gram1170_run0_eq

private def box27686_16_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1170_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram1170_left : Option (Grid 12) := box27686_16_gram1170_leftRows.map Grid.ofRows
private theorem box27686_16_gram1170_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1170_run0 0 0 3 7 (51741067376034) false = box27686_16_gram1170_left := by decide +kernel

private def box27686_16_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1170_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram1170_right : Option (Grid 12) := box27686_16_gram1170_rightRows.map Grid.ofRows
private theorem box27686_16_gram1170_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1170_run0 0 0 3 7 (51741067376034) true = box27686_16_gram1170_right := by decide +kernel

private def box27686_16_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1170_left.bind (run row27686Orientation.signs 23 0x2130321061a5a621213032102130321061a52173a62121303210a2732173765361522130321043a752732173a371))).map Grid.toRows)
private def box27686_16_gram1171_run0 : Option (Grid 12) := box27686_16_gram1171_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1171_run0_eq : (box27686_16_gram1170_left.bind (run row27686Orientation.signs 23 0x2130321061a5a621213032102130321061a52173a62121303210a2732173765361522130321043a752732173a371)) = box27686_16_gram1171_run0 := by decide +kernel

private theorem box27686_16_gram1171_run : box27686_16_gram1170_left.bind (run row27686Orientation.signs 23 0x2130321061a5a621213032102130321061a52173a62121303210a2732173765361522130321043a752732173a371) = box27686_16_gram1171_run0 :=
  box27686_16_gram1171_run0_eq

private def box27686_16_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1171_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram1171_left : Option (Grid 12) := box27686_16_gram1171_leftRows.map Grid.ofRows
private theorem box27686_16_gram1171_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1171_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram1171_left := by decide +kernel

private def box27686_16_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1171_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram1171_right : Option (Grid 12) := box27686_16_gram1171_rightRows.map Grid.ofRows
private theorem box27686_16_gram1171_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1171_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram1171_right := by decide +kernel

private def box27686_16_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1171_left.bind (run row27686Orientation.signs 10 0x973191408273403187a39143a072437170317621))).map Grid.toRows)
private def box27686_16_gram1172_run0 : Option (Grid 12) := box27686_16_gram1172_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1172_run0_eq : (box27686_16_gram1171_left.bind (run row27686Orientation.signs 10 0x973191408273403187a39143a072437170317621)) = box27686_16_gram1172_run0 := by decide +kernel

private theorem box27686_16_gram1172_run : box27686_16_gram1171_left.bind (run row27686Orientation.signs 10 0x973191408273403187a39143a072437170317621) = box27686_16_gram1172_run0 :=
  box27686_16_gram1172_run0_eq

private def box27686_16_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1172_run0 0 0 1 10 (126057776740888) false).map Grid.toRows)
private def box27686_16_gram1172_left : Option (Grid 12) := box27686_16_gram1172_leftRows.map Grid.ofRows
private theorem box27686_16_gram1172_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1172_run0 0 0 1 10 (126057776740888) false = box27686_16_gram1172_left := by decide +kernel

private def box27686_16_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1172_run0 0 0 1 10 (126057776740888) true).map Grid.toRows)
private def box27686_16_gram1172_right : Option (Grid 12) := box27686_16_gram1172_rightRows.map Grid.ofRows
private theorem box27686_16_gram1172_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1172_run0 0 0 1 10 (126057776740888) true = box27686_16_gram1172_right := by decide +kernel

private def box27686_16_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1172_left.bind (run row27686Orientation.signs 15 0x86b996b898b696718671984084a7617587a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1173_run0 : Option (Grid 12) := box27686_16_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1173_run0_eq : (box27686_16_gram1172_left.bind (run row27686Orientation.signs 15 0x86b996b898b696718671984084a7617587a380a3a07387a175a1a471a371)) = box27686_16_gram1173_run0 := by decide +kernel

private theorem box27686_16_gram1173_run : box27686_16_gram1172_left.bind (run row27686Orientation.signs 15 0x86b996b898b696718671984084a7617587a380a3a07387a175a1a471a371) = box27686_16_gram1173_run0 :=
  box27686_16_gram1173_run0_eq

def box27686_16_gram1173 : Tree 12 := .close 15 0x86b996b898b696718671984084a7617587a380a3a07387a175a1a471a371
private theorem box27686_16_gram1173_checked : box27686_16_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1172_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1173_run (by decide +kernel)

private def box27686_16_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1172_right.bind (run row27686Orientation.signs 32 0x52a3a2735263a3825362826186b963b996b8b39898b698a282618621a94086b996b898b692a3a9839283817387a196718261a0518621a940984098b682a3827352738173807350739753954396718671547153718261862184a76175a974957487a3a273a07387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_16_gram1174_run0 : Option (Grid 12) := box27686_16_gram1174_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1174_run0_eq : (box27686_16_gram1172_right.bind (run row27686Orientation.signs 32 0x52a3a2735263a3825362826186b963b996b8b39898b698a282618621a94086b996b898b692a3a9839283817387a196718261a0518621a940984098b682a3827352738173807350739753954396718671547153718261862184a76175a974957487a3a273a07387a175a154a182a1a471a371)) = box27686_16_gram1174_run0 := by decide +kernel

private def box27686_16_gram1174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1174_run0.bind (run row27686Orientation.signs 25 0x52a3a2735263a3825362826186b963b996b8b39898b698a282618621a94086b996b898b692a3a9839283817387a196718261))).map Grid.toRows)
private def box27686_16_gram1174_run32 : Option (Grid 12) := box27686_16_gram1174_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1174_run32_eq : (box27686_16_gram1174_run0.bind (run row27686Orientation.signs 25 0x52a3a2735263a3825362826186b963b996b8b39898b698a282618621a94086b996b898b692a3a9839283817387a196718261)) = box27686_16_gram1174_run32 := by decide +kernel

private theorem box27686_16_gram1174_run : box27686_16_gram1172_right.bind (run row27686Orientation.signs 57 0x52a3a2735263a3825362826186b963b996b8b39898b698a282618621a94086b996b898b692a3a9839283817387a196718261a0518621a940984098b682a3827352738173807350739753954396718671547153718261862184a76175a974957487a3a273a07387a175a154a182a1a471a371) = box27686_16_gram1174_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x52a3a2735263a3825362826186b963b996b8b39898b698a282618621a94086b996b898b692a3a9839283817387a196718261a0518621a940984098b682a3827352738173807350739753954396718671547153718261862184a76175a974957487a3a273a07387a175a154a182a1a471a371 box27686_16_gram1174_run0_eq (box27686_16_gram1174_run32_eq)

def box27686_16_gram1174 : Tree 12 := .close 57 0x52a3a2735263a3825362826186b963b996b8b39898b698a282618621a94086b996b898b692a3a9839283817387a196718261a0518621a940984098b682a3827352738173807350739753954396718671547153718261862184a76175a974957487a3a273a07387a175a154a182a1a471a371
private theorem box27686_16_gram1174_checked : box27686_16_gram1174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1172_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1174_run (by decide +kernel)

def box27686_16_gram1172 : Tree 12 := .split 10 0x973191408273403187a39143a072437170317621 1 10 (126057776740888) box27686_16_gram1173 box27686_16_gram1174
private theorem box27686_16_gram1172_checked : box27686_16_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1171_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1172_run box27686_16_gram1172_left_eq box27686_16_gram1172_right_eq box27686_16_gram1173_checked box27686_16_gram1174_checked

private def box27686_16_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1171_right.bind (run row27686Orientation.signs 28 0x64717621602121303210617575a3703264a1a671537197314031a62176212130321043a7617587a32173914375a164715471a37143717621))).map Grid.toRows)
private def box27686_16_gram1175_run0 : Option (Grid 12) := box27686_16_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1175_run0_eq : (box27686_16_gram1171_right.bind (run row27686Orientation.signs 28 0x64717621602121303210617575a3703264a1a671537197314031a62176212130321043a7617587a32173914375a164715471a37143717621)) = box27686_16_gram1175_run0 := by decide +kernel

private theorem box27686_16_gram1175_run : box27686_16_gram1171_right.bind (run row27686Orientation.signs 28 0x64717621602121303210617575a3703264a1a671537197314031a62176212130321043a7617587a32173914375a164715471a37143717621) = box27686_16_gram1175_run0 :=
  box27686_16_gram1175_run0_eq

private def box27686_16_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1175_run0 0 0 1 10 (126057776740888) false).map Grid.toRows)
private def box27686_16_gram1175_left : Option (Grid 12) := box27686_16_gram1175_leftRows.map Grid.ofRows
private theorem box27686_16_gram1175_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1175_run0 0 0 1 10 (126057776740888) false = box27686_16_gram1175_left := by decide +kernel

private def box27686_16_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1175_run0 0 0 1 10 (126057776740888) true).map Grid.toRows)
private def box27686_16_gram1175_right : Option (Grid 12) := box27686_16_gram1175_rightRows.map Grid.ofRows
private theorem box27686_16_gram1175_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1175_run0 0 0 1 10 (126057776740888) true = box27686_16_gram1175_right := by decide +kernel

private def box27686_16_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1175_left.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6867163719840964084a76475617587a3807387a175a154a1a371))).map Grid.toRows)
private def box27686_16_gram1176_run0 : Option (Grid 12) := box27686_16_gram1176_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1176_run0_eq : (box27686_16_gram1175_left.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6867163719840964084a76475617587a3807387a175a154a1a371)) = box27686_16_gram1176_run0 := by decide +kernel

private theorem box27686_16_gram1176_run : box27686_16_gram1175_left.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6867163719840964084a76475617587a3807387a175a154a1a371) = box27686_16_gram1176_run0 :=
  box27686_16_gram1176_run0_eq

def box27686_16_gram1176 : Tree 12 := .close 17 0x63b996b8b39898b6867163719840964084a76475617587a3807387a175a154a1a371
private theorem box27686_16_gram1176_checked : box27686_16_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1175_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1176_run (by decide +kernel)

private def box27686_16_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1175_right.bind (run row27686Orientation.signs 32 0xb1766175b764b493b19376537632b781b37163b9b39898b6b176b794b193b7839853973196409140b39898b664758573985395439143b1628671647163715371403176216021964043a764756175957487a3857387a175a154a1a371))).map Grid.toRows)
private def box27686_16_gram1177_run0 : Option (Grid 12) := box27686_16_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1177_run0_eq : (box27686_16_gram1175_right.bind (run row27686Orientation.signs 32 0xb1766175b764b493b19376537632b781b37163b9b39898b6b176b794b193b7839853973196409140b39898b664758573985395439143b1628671647163715371403176216021964043a764756175957487a3857387a175a154a1a371)) = box27686_16_gram1177_run0 := by decide +kernel

private def box27686_16_gram1177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1177_run0.bind (run row27686Orientation.signs 14 0xb1766175b764b493b19376537632b781b37163b9b39898b6b176b794))).map Grid.toRows)
private def box27686_16_gram1177_run32 : Option (Grid 12) := box27686_16_gram1177_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1177_run32_eq : (box27686_16_gram1177_run0.bind (run row27686Orientation.signs 14 0xb1766175b764b493b19376537632b781b37163b9b39898b6b176b794)) = box27686_16_gram1177_run32 := by decide +kernel

private theorem box27686_16_gram1177_run : box27686_16_gram1175_right.bind (run row27686Orientation.signs 46 0xb1766175b764b493b19376537632b781b37163b9b39898b6b176b794b193b7839853973196409140b39898b664758573985395439143b1628671647163715371403176216021964043a764756175957487a3857387a175a154a1a371) = box27686_16_gram1177_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb1766175b764b493b19376537632b781b37163b9b39898b6b176b794b193b7839853973196409140b39898b664758573985395439143b1628671647163715371403176216021964043a764756175957487a3857387a175a154a1a371 box27686_16_gram1177_run0_eq (box27686_16_gram1177_run32_eq)

def box27686_16_gram1177 : Tree 12 := .close 46 0xb1766175b764b493b19376537632b781b37163b9b39898b6b176b794b193b7839853973196409140b39898b664758573985395439143b1628671647163715371403176216021964043a764756175957487a3857387a175a154a1a371
private theorem box27686_16_gram1177_checked : box27686_16_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1175_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1177_run (by decide +kernel)

def box27686_16_gram1175 : Tree 12 := .split 28 0x64717621602121303210617575a3703264a1a671537197314031a62176212130321043a7617587a32173914375a164715471a37143717621 1 10 (126057776740888) box27686_16_gram1176 box27686_16_gram1177
private theorem box27686_16_gram1175_checked : box27686_16_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1171_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1175_run box27686_16_gram1175_left_eq box27686_16_gram1175_right_eq box27686_16_gram1176_checked box27686_16_gram1177_checked

def box27686_16_gram1171 : Tree 12 := .split 23 0x2130321061a5a621213032102130321061a52173a62121303210a2732173765361522130321043a752732173a371 1 7 (-33774600269927) box27686_16_gram1172 box27686_16_gram1175
private theorem box27686_16_gram1171_checked : box27686_16_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1170_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1171_run box27686_16_gram1171_left_eq box27686_16_gram1171_right_eq box27686_16_gram1172_checked box27686_16_gram1175_checked

private def box27686_16_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1170_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a27376536352a6212130321061a521303210a273527321303210a65363522130321043a752732173a371))).map Grid.toRows)
private def box27686_16_gram1178_run0 : Option (Grid 12) := box27686_16_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1178_run0_eq : (box27686_16_gram1170_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a27376536352a6212130321061a521303210a273527321303210a65363522130321043a752732173a371)) = box27686_16_gram1178_run0 := by decide +kernel

private theorem box27686_16_gram1178_run : box27686_16_gram1170_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a27376536352a6212130321061a521303210a273527321303210a65363522130321043a752732173a371) = box27686_16_gram1178_run0 :=
  box27686_16_gram1178_run0_eq

private def box27686_16_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1178_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram1178_left : Option (Grid 12) := box27686_16_gram1178_leftRows.map Grid.ofRows
private theorem box27686_16_gram1178_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1178_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram1178_left := by decide +kernel

private def box27686_16_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1178_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram1178_right : Option (Grid 12) := box27686_16_gram1178_rightRows.map Grid.ofRows
private theorem box27686_16_gram1178_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1178_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram1178_right := by decide +kernel

private def box27686_16_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1178_left.bind (run row27686Orientation.signs 25 0x6175827376212173321021733210217332102173321021739731914032105371403187a321739143a07275a1a37143717031))).map Grid.toRows)
private def box27686_16_gram1179_run0 : Option (Grid 12) := box27686_16_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1179_run0_eq : (box27686_16_gram1178_left.bind (run row27686Orientation.signs 25 0x6175827376212173321021733210217332102173321021739731914032105371403187a321739143a07275a1a37143717031)) = box27686_16_gram1179_run0 := by decide +kernel

private theorem box27686_16_gram1179_run : box27686_16_gram1178_left.bind (run row27686Orientation.signs 25 0x6175827376212173321021733210217332102173321021739731914032105371403187a321739143a07275a1a37143717031) = box27686_16_gram1179_run0 :=
  box27686_16_gram1179_run0_eq

private def box27686_16_gram1179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1179_run0 0 0 1 10 (126057776740888) false).map Grid.toRows)
private def box27686_16_gram1179_left : Option (Grid 12) := box27686_16_gram1179_leftRows.map Grid.ofRows
private theorem box27686_16_gram1179_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1179_run0 0 0 1 10 (126057776740888) false = box27686_16_gram1179_left := by decide +kernel

private def box27686_16_gram1179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1179_run0 0 0 1 10 (126057776740888) true).map Grid.toRows)
private def box27686_16_gram1179_right : Option (Grid 12) := box27686_16_gram1179_rightRows.map Grid.ofRows
private theorem box27686_16_gram1179_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1179_run0 0 0 1 10 (126057776740888) true = box27686_16_gram1179_right := by decide +kernel

private def box27686_16_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1179_left.bind (run row27686Orientation.signs 21 0x70627681608186b996b898b68173807396718671984084a7617587a380a3a07387a175a1a471a3717621))).map Grid.toRows)
private def box27686_16_gram1180_run0 : Option (Grid 12) := box27686_16_gram1180_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1180_run0_eq : (box27686_16_gram1179_left.bind (run row27686Orientation.signs 21 0x70627681608186b996b898b68173807396718671984084a7617587a380a3a07387a175a1a471a3717621)) = box27686_16_gram1180_run0 := by decide +kernel

private theorem box27686_16_gram1180_run : box27686_16_gram1179_left.bind (run row27686Orientation.signs 21 0x70627681608186b996b898b68173807396718671984084a7617587a380a3a07387a175a1a471a3717621) = box27686_16_gram1180_run0 :=
  box27686_16_gram1180_run0_eq

def box27686_16_gram1180 : Tree 12 := .close 21 0x70627681608186b996b898b68173807396718671984084a7617587a380a3a07387a175a1a471a3717621
private theorem box27686_16_gram1180_checked : box27686_16_gram1180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1179_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1180_run (by decide +kernel)

private def box27686_16_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1179_right.bind (run row27686Orientation.signs 32 0xa26552a3a673a2735263a653a38276326371826132a086b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3a27381732173a073807387a19671826170518621762132a0984082a3a273827381732173a07380735073975395435471537182617051862132a084a76175957487a3a273a073507387a175a154a182a1a471a3717621))).map Grid.toRows)
private def box27686_16_gram1181_run0 : Option (Grid 12) := box27686_16_gram1181_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1181_run0_eq : (box27686_16_gram1179_right.bind (run row27686Orientation.signs 32 0xa26552a3a673a2735263a653a38276326371826132a086b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3a27381732173a073807387a19671826170518621762132a0984082a3a273827381732173a07380735073975395435471537182617051862132a084a76175957487a3a273a073507387a175a154a182a1a471a3717621)) = box27686_16_gram1181_run0 := by decide +kernel

private def box27686_16_gram1181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1181_run0.bind (run row27686Orientation.signs 32 0xa26552a3a673a2735263a653a38276326371826132a086b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3a27381732173a073807387a196718261705186217621))).map Grid.toRows)
private def box27686_16_gram1181_run32 : Option (Grid 12) := box27686_16_gram1181_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1181_run32_eq : (box27686_16_gram1181_run0.bind (run row27686Orientation.signs 32 0xa26552a3a673a2735263a653a38276326371826132a086b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3a27381732173a073807387a196718261705186217621)) = box27686_16_gram1181_run32 := by decide +kernel

private def box27686_16_gram1181_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1181_run32.bind (run row27686Orientation.signs 6 0xa26552a3a673a2735263a653))).map Grid.toRows)
private def box27686_16_gram1181_run64 : Option (Grid 12) := box27686_16_gram1181_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1181_run64_eq : (box27686_16_gram1181_run32.bind (run row27686Orientation.signs 6 0xa26552a3a673a2735263a653)) = box27686_16_gram1181_run64 := by decide +kernel

private theorem box27686_16_gram1181_run : box27686_16_gram1179_right.bind (run row27686Orientation.signs 70 0xa26552a3a673a2735263a653a38276326371826132a086b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3a27381732173a073807387a19671826170518621762132a0984082a3a273827381732173a07380735073975395435471537182617051862132a084a76175957487a3a273a073507387a175a154a182a1a471a3717621) = box27686_16_gram1181_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xa26552a3a673a2735263a653a38276326371826132a086b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3a27381732173a073807387a19671826170518621762132a0984082a3a273827381732173a07380735073975395435471537182617051862132a084a76175957487a3a273a073507387a175a154a182a1a471a3717621 box27686_16_gram1181_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xa26552a3a673a2735263a653a38276326371826132a086b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3a27381732173a073807387a196718261705186217621 box27686_16_gram1181_run32_eq (box27686_16_gram1181_run64_eq))

def box27686_16_gram1181 : Tree 12 := .close 70 0xa26552a3a673a2735263a653a38276326371826132a086b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3a27381732173a073807387a19671826170518621762132a0984082a3a273827381732173a07380735073975395435471537182617051862132a084a76175957487a3a273a073507387a175a154a182a1a471a3717621
private theorem box27686_16_gram1181_checked : box27686_16_gram1181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1179_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1181_run (by decide +kernel)

def box27686_16_gram1179 : Tree 12 := .split 25 0x6175827376212173321021733210217332102173321021739731914032105371403187a321739143a07275a1a37143717031 1 10 (126057776740888) box27686_16_gram1180 box27686_16_gram1181
private theorem box27686_16_gram1179_checked : box27686_16_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1178_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1179_run box27686_16_gram1179_left_eq box27686_16_gram1179_right_eq box27686_16_gram1180_checked box27686_16_gram1181_checked

private def box27686_16_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1178_right.bind (run row27686Orientation.signs 26 0x602121303210617564717621213032106175a072762121303210617540312130321043a787a3217375a15471a371437170317621))).map Grid.toRows)
private def box27686_16_gram1182_run0 : Option (Grid 12) := box27686_16_gram1182_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1182_run0_eq : (box27686_16_gram1178_right.bind (run row27686Orientation.signs 26 0x602121303210617564717621213032106175a072762121303210617540312130321043a787a3217375a15471a371437170317621)) = box27686_16_gram1182_run0 := by decide +kernel

private theorem box27686_16_gram1182_run : box27686_16_gram1178_right.bind (run row27686Orientation.signs 26 0x602121303210617564717621213032106175a072762121303210617540312130321043a787a3217375a15471a371437170317621) = box27686_16_gram1182_run0 :=
  box27686_16_gram1182_run0_eq

private def box27686_16_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1182_run0 0 0 1 10 (126057776740888) false).map Grid.toRows)
private def box27686_16_gram1182_left : Option (Grid 12) := box27686_16_gram1182_leftRows.map Grid.ofRows
private theorem box27686_16_gram1182_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1182_run0 0 0 1 10 (126057776740888) false = box27686_16_gram1182_left := by decide +kernel

private def box27686_16_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1182_run0 0 0 1 10 (126057776740888) true).map Grid.toRows)
private def box27686_16_gram1182_right : Option (Grid 12) := box27686_16_gram1182_rightRows.map Grid.ofRows
private theorem box27686_16_gram1182_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1182_run0 0 0 1 10 (126057776740888) true = box27686_16_gram1182_right := by decide +kernel

private def box27686_16_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1182_left.bind (run row27686Orientation.signs 32 0x63b8b3a6ba86637575a3a653a38276328671826186b963b996b8b39898b681738671637153719840964084a76475617587a380a3a27382738173a073807387a175a164a154a1a371a621))).map Grid.toRows)
private def box27686_16_gram1183_run0 : Option (Grid 12) := box27686_16_gram1183_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1183_run0_eq : (box27686_16_gram1182_left.bind (run row27686Orientation.signs 32 0x63b8b3a6ba86637575a3a653a38276328671826186b963b996b8b39898b681738671637153719840964084a76475617587a380a3a27382738173a073807387a175a164a154a1a371a621)) = box27686_16_gram1183_run0 := by decide +kernel

private def box27686_16_gram1183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1183_run0.bind (run row27686Orientation.signs 5 0x63b8b3a6ba86637575a3))).map Grid.toRows)
private def box27686_16_gram1183_run32 : Option (Grid 12) := box27686_16_gram1183_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1183_run32_eq : (box27686_16_gram1183_run0.bind (run row27686Orientation.signs 5 0x63b8b3a6ba86637575a3)) = box27686_16_gram1183_run32 := by decide +kernel

private theorem box27686_16_gram1183_run : box27686_16_gram1182_left.bind (run row27686Orientation.signs 37 0x63b8b3a6ba86637575a3a653a38276328671826186b963b996b8b39898b681738671637153719840964084a76475617587a380a3a27382738173a073807387a175a164a154a1a371a621) = box27686_16_gram1183_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b8b3a6ba86637575a3a653a38276328671826186b963b996b8b39898b681738671637153719840964084a76475617587a380a3a27382738173a073807387a175a164a154a1a371a621 box27686_16_gram1183_run0_eq (box27686_16_gram1183_run32_eq)

def box27686_16_gram1183 : Tree 12 := .close 37 0x63b8b3a6ba86637575a3a653a38276328671826186b963b996b8b39898b681738671637153719840964084a76475617587a380a3a27382738173a073807387a175a164a154a1a371a621
private theorem box27686_16_gram1183_checked : box27686_16_gram1183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1182_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1183_run (by decide +kernel)

private def box27686_16_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1182_right.bind (run row27686Orientation.signs 15 0x964091434031602143a76475617587a387a175a164a154a1a671a471a371))).map Grid.toRows)
private def box27686_16_gram1184_run0 : Option (Grid 12) := box27686_16_gram1184_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1184_run0_eq : (box27686_16_gram1182_right.bind (run row27686Orientation.signs 15 0x964091434031602143a76475617587a387a175a164a154a1a671a471a371)) = box27686_16_gram1184_run0 := by decide +kernel

private theorem box27686_16_gram1184_run : box27686_16_gram1182_right.bind (run row27686Orientation.signs 15 0x964091434031602143a76475617587a387a175a164a154a1a671a471a371) = box27686_16_gram1184_run0 :=
  box27686_16_gram1184_run0_eq

private def box27686_16_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1184_run0 0 0 3 7 (57709798951857) false).map Grid.toRows)
private def box27686_16_gram1184_left : Option (Grid 12) := box27686_16_gram1184_leftRows.map Grid.ofRows
private theorem box27686_16_gram1184_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1184_run0 0 0 3 7 (57709798951857) false = box27686_16_gram1184_left := by decide +kernel

private def box27686_16_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1184_run0 0 0 3 7 (57709798951857) true).map Grid.toRows)
private def box27686_16_gram1184_right : Option (Grid 12) := box27686_16_gram1184_rightRows.map Grid.ofRows
private theorem box27686_16_gram1184_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1184_run0 0 0 3 7 (57709798951857) true = box27686_16_gram1184_right := by decide +kernel

private def box27686_16_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1184_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967595749753954398a2867163718261762192a0a9402130321043a7957487a382a3a273827381732173a073a072a371537197317031))).map Grid.toRows)
private def box27686_16_gram1185_run0 : Option (Grid 12) := box27686_16_gram1185_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1185_run0_eq : (box27686_16_gram1184_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967595749753954398a2867163718261762192a0a9402130321043a7957487a382a3a273827381732173a073a072a371537197317031)) = box27686_16_gram1185_run0 := by decide +kernel

private theorem box27686_16_gram1185_run : box27686_16_gram1184_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967595749753954398a2867163718261762192a0a9402130321043a7957487a382a3a273827381732173a073a072a371537197317031) = box27686_16_gram1185_run0 :=
  box27686_16_gram1185_run0_eq

def box27686_16_gram1185 : Tree 12 := .close 31 0x63b996b8b39898b6967595749753954398a2867163718261762192a0a9402130321043a7957487a382a3a273827381732173a073a072a371537197317031
private theorem box27686_16_gram1185_checked : box27686_16_gram1185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1184_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1185_run (by decide +kernel)

private def box27686_16_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1184_right.bind (run row27686Orientation.signs 24 0x63b996b8b39898b698a28671637182618621762192a0a9402130321087a382a3a273827381732173a073a072a3717031))).map Grid.toRows)
private def box27686_16_gram1186_run0 : Option (Grid 12) := box27686_16_gram1186_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1186_run0_eq : (box27686_16_gram1184_right.bind (run row27686Orientation.signs 24 0x63b996b8b39898b698a28671637182618621762192a0a9402130321087a382a3a273827381732173a073a072a3717031)) = box27686_16_gram1186_run0 := by decide +kernel

private theorem box27686_16_gram1186_run : box27686_16_gram1184_right.bind (run row27686Orientation.signs 24 0x63b996b8b39898b698a28671637182618621762192a0a9402130321087a382a3a273827381732173a073a072a3717031) = box27686_16_gram1186_run0 :=
  box27686_16_gram1186_run0_eq

def box27686_16_gram1186 : Tree 12 := .close 24 0x63b996b8b39898b698a28671637182618621762192a0a9402130321087a382a3a273827381732173a073a072a3717031
private theorem box27686_16_gram1186_checked : box27686_16_gram1186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1184_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1186_run (by decide +kernel)

def box27686_16_gram1184 : Tree 12 := .split 15 0x964091434031602143a76475617587a387a175a164a154a1a671a471a371 3 7 (57709798951857) box27686_16_gram1185 box27686_16_gram1186
private theorem box27686_16_gram1184_checked : box27686_16_gram1184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1182_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1184_run box27686_16_gram1184_left_eq box27686_16_gram1184_right_eq box27686_16_gram1185_checked box27686_16_gram1186_checked

def box27686_16_gram1182 : Tree 12 := .split 26 0x602121303210617564717621213032106175a072762121303210617540312130321043a787a3217375a15471a371437170317621 1 10 (126057776740888) box27686_16_gram1183 box27686_16_gram1184
private theorem box27686_16_gram1182_checked : box27686_16_gram1182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1178_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1182_run box27686_16_gram1182_left_eq box27686_16_gram1182_right_eq box27686_16_gram1183_checked box27686_16_gram1184_checked

def box27686_16_gram1178 : Tree 12 := .split 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a27376536352a6212130321061a521303210a273527321303210a65363522130321043a752732173a371 1 7 (-33774600269927) box27686_16_gram1179 box27686_16_gram1182
private theorem box27686_16_gram1178_checked : box27686_16_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1170_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1178_run box27686_16_gram1178_left_eq box27686_16_gram1178_right_eq box27686_16_gram1179_checked box27686_16_gram1182_checked

def box27686_16_gram1170 : Tree 12 := .split 7 0x32105371637275a1a47121303210 3 7 (51741067376034) box27686_16_gram1171 box27686_16_gram1178
theorem box27686_16_gram1170_checked : box27686_16_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1169_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1170_run box27686_16_gram1170_left_eq box27686_16_gram1170_right_eq box27686_16_gram1171_checked box27686_16_gram1178_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
