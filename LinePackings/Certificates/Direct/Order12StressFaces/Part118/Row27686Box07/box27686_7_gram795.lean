module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram775_right.bind (run row27686Orientation.signs 13 0x2130321021303210923021303210217321303210217354712130))).map Grid.toRows)
private def box27686_7_gram795_run0 : Option (Grid 12) := box27686_7_gram795_run0Rows.map Grid.ofRows
private theorem box27686_7_gram795_run0_eq : (box27686_7_gram775_right.bind (run row27686Orientation.signs 13 0x2130321021303210923021303210217321303210217354712130)) = box27686_7_gram795_run0 := by decide +kernel

private theorem box27686_7_gram795_run : box27686_7_gram775_right.bind (run row27686Orientation.signs 13 0x2130321021303210923021303210217321303210217354712130) = box27686_7_gram795_run0 :=
  box27686_7_gram795_run0_eq

private def box27686_7_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram795_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram795_left : Option (Grid 12) := box27686_7_gram795_leftRows.map Grid.ofRows
private theorem box27686_7_gram795_left_eq : splitChild? row27686Orientation.signs box27686_7_gram795_run0 0 0 1 10 (134803401766387) false = box27686_7_gram795_left := by decide +kernel

private def box27686_7_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram795_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram795_right : Option (Grid 12) := box27686_7_gram795_rightRows.map Grid.ofRows
private theorem box27686_7_gram795_right_eq : splitChild? row27686Orientation.signs box27686_7_gram795_run0 0 0 1 10 (134803401766387) true = box27686_7_gram795_right := by decide +kernel

private def box27686_7_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram795_left.bind (run row27686Orientation.signs 11 0x61a5a6216152a273527387a175a154a1a471a3716320))).map Grid.toRows)
private def box27686_7_gram796_run0 : Option (Grid 12) := box27686_7_gram796_run0Rows.map Grid.ofRows
private theorem box27686_7_gram796_run0_eq : (box27686_7_gram795_left.bind (run row27686Orientation.signs 11 0x61a5a6216152a273527387a175a154a1a471a3716320)) = box27686_7_gram796_run0 := by decide +kernel

private theorem box27686_7_gram796_run : box27686_7_gram795_left.bind (run row27686Orientation.signs 11 0x61a5a6216152a273527387a175a154a1a471a3716320) = box27686_7_gram796_run0 :=
  box27686_7_gram796_run0_eq

private def box27686_7_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram796_run0 0 0 3 7 (48448096960337) false).map Grid.toRows)
private def box27686_7_gram796_left : Option (Grid 12) := box27686_7_gram796_leftRows.map Grid.ofRows
private theorem box27686_7_gram796_left_eq : splitChild? row27686Orientation.signs box27686_7_gram796_run0 0 0 3 7 (48448096960337) false = box27686_7_gram796_left := by decide +kernel

private def box27686_7_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram796_run0 0 0 3 7 (48448096960337) true).map Grid.toRows)
private def box27686_7_gram796_right : Option (Grid 12) := box27686_7_gram796_rightRows.map Grid.ofRows
private theorem box27686_7_gram796_right_eq : splitChild? row27686Orientation.signs box27686_7_gram796_run0 0 0 3 7 (48448096960337) true = box27686_7_gram796_right := by decide +kernel

private def box27686_7_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram796_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a5637585a375a38573a3828571537182718261a621a321964032106475617587a375a3a273a382873264a182a1537182614031a6217621a3216021617575a3a273a38282612130321064a561a5a27382738671a62176212130321043a761a587a3a2732173a3715371a621))).map Grid.toRows)
private def box27686_7_gram797_run0 : Option (Grid 12) := box27686_7_gram797_run0Rows.map Grid.ofRows
private theorem box27686_7_gram797_run0_eq : (box27686_7_gram796_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a5637585a375a38573a3828571537182718261a621a321964032106475617587a375a3a273a382873264a182a1537182614031a6217621a3216021617575a3a273a38282612130321064a561a5a27382738671a62176212130321043a761a587a3a2732173a3715371a621)) = box27686_7_gram797_run0 := by decide +kernel

private def box27686_7_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram797_run0.bind (run row27686Orientation.signs 25 0x63b8b39898b686a5637585a375a38573a3828571537182718261a621a321964032106475617587a375a3a273a382873264a1))).map Grid.toRows)
private def box27686_7_gram797_run32 : Option (Grid 12) := box27686_7_gram797_run32Rows.map Grid.ofRows
private theorem box27686_7_gram797_run32_eq : (box27686_7_gram797_run0.bind (run row27686Orientation.signs 25 0x63b8b39898b686a5637585a375a38573a3828571537182718261a621a321964032106475617587a375a3a273a382873264a1)) = box27686_7_gram797_run32 := by decide +kernel

private theorem box27686_7_gram797_run : box27686_7_gram796_left.bind (run row27686Orientation.signs 57 0x63b8b39898b686a5637585a375a38573a3828571537182718261a621a321964032106475617587a375a3a273a382873264a182a1537182614031a6217621a3216021617575a3a273a38282612130321064a561a5a27382738671a62176212130321043a761a587a3a2732173a3715371a621) = box27686_7_gram797_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x63b8b39898b686a5637585a375a38573a3828571537182718261a621a321964032106475617587a375a3a273a382873264a182a1537182614031a6217621a3216021617575a3a273a38282612130321064a561a5a27382738671a62176212130321043a761a587a3a2732173a3715371a621 box27686_7_gram797_run0_eq (box27686_7_gram797_run32_eq)

def box27686_7_gram797 : Tree 12 := .close 57 0x63b8b39898b686a5637585a375a38573a3828571537182718261a621a321964032106475617587a375a3a273a382873264a182a1537182614031a6217621a3216021617575a3a273a38282612130321064a561a5a27382738671a62176212130321043a761a587a3a2732173a3715371a621
private theorem box27686_7_gram797_checked : box27686_7_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram796_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram797_run (by decide +kernel)

private def box27686_7_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram796_right.bind (run row27686Orientation.signs 17 0x61a5a621602197402130321061a5a27370324031a6212130321043a72173a3717031))).map Grid.toRows)
private def box27686_7_gram798_run0 : Option (Grid 12) := box27686_7_gram798_run0Rows.map Grid.ofRows
private theorem box27686_7_gram798_run0_eq : (box27686_7_gram796_right.bind (run row27686Orientation.signs 17 0x61a5a621602197402130321061a5a27370324031a6212130321043a72173a3717031)) = box27686_7_gram798_run0 := by decide +kernel

private theorem box27686_7_gram798_run : box27686_7_gram796_right.bind (run row27686Orientation.signs 17 0x61a5a621602197402130321061a5a27370324031a6212130321043a72173a3717031) = box27686_7_gram798_run0 :=
  box27686_7_gram798_run0_eq

private def box27686_7_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram798_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram798_left : Option (Grid 12) := box27686_7_gram798_leftRows.map Grid.ofRows
private theorem box27686_7_gram798_left_eq : splitChild? row27686Orientation.signs box27686_7_gram798_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram798_left := by decide +kernel

private def box27686_7_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram798_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram798_right : Option (Grid 12) := box27686_7_gram798_rightRows.map Grid.ofRows
private theorem box27686_7_gram798_right_eq : splitChild? row27686Orientation.signs box27686_7_gram798_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram798_right := by decide +kernel

private def box27686_7_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram798_left.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69871967186719731617587a3914375a1a371637143717621))).map Grid.toRows)
private def box27686_7_gram799_run0 : Option (Grid 12) := box27686_7_gram799_run0Rows.map Grid.ofRows
private theorem box27686_7_gram799_run0_eq : (box27686_7_gram798_left.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69871967186719731617587a3914375a1a371637143717621)) = box27686_7_gram799_run0 := by decide +kernel

private theorem box27686_7_gram799_run : box27686_7_gram798_left.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69871967186719731617587a3914375a1a371637143717621) = box27686_7_gram799_run0 :=
  box27686_7_gram799_run0_eq

def box27686_7_gram799 : Tree 12 := .close 16 0x63b996b8b39898b69871967186719731617587a3914375a1a371637143717621
private theorem box27686_7_gram799_checked : box27686_7_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram798_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram799_run (by decide +kernel)

private def box27686_7_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram798_right.bind (run row27686Orientation.signs 32 0x10323261321063b8b39898b686a5967563756175957495a385a375a3857397539543a382a372a671537182718261854197317621a940964095402130321084a743a764a561a5a974957487a3a27382732173a07350739143a07275a1a6718671a47184715471a37153714371876170317621))).map Grid.toRows)
private def box27686_7_gram800_run0 : Option (Grid 12) := box27686_7_gram800_run0Rows.map Grid.ofRows
private theorem box27686_7_gram800_run0_eq : (box27686_7_gram798_right.bind (run row27686Orientation.signs 32 0x10323261321063b8b39898b686a5967563756175957495a385a375a3857397539543a382a372a671537182718261854197317621a940964095402130321084a743a764a561a5a974957487a3a27382732173a07350739143a07275a1a6718671a47184715471a37153714371876170317621)) = box27686_7_gram800_run0 := by decide +kernel

private def box27686_7_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram800_run0.bind (run row27686Orientation.signs 25 0x10323261321063b8b39898b686a5967563756175957495a385a375a3857397539543a382a372a67153718271826185419731))).map Grid.toRows)
private def box27686_7_gram800_run32 : Option (Grid 12) := box27686_7_gram800_run32Rows.map Grid.ofRows
private theorem box27686_7_gram800_run32_eq : (box27686_7_gram800_run0.bind (run row27686Orientation.signs 25 0x10323261321063b8b39898b686a5967563756175957495a385a375a3857397539543a382a372a67153718271826185419731)) = box27686_7_gram800_run32 := by decide +kernel

private theorem box27686_7_gram800_run : box27686_7_gram798_right.bind (run row27686Orientation.signs 57 0x10323261321063b8b39898b686a5967563756175957495a385a375a3857397539543a382a372a671537182718261854197317621a940964095402130321084a743a764a561a5a974957487a3a27382732173a07350739143a07275a1a6718671a47184715471a37153714371876170317621) = box27686_7_gram800_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x10323261321063b8b39898b686a5967563756175957495a385a375a3857397539543a382a372a671537182718261854197317621a940964095402130321084a743a764a561a5a974957487a3a27382732173a07350739143a07275a1a6718671a47184715471a37153714371876170317621 box27686_7_gram800_run0_eq (box27686_7_gram800_run32_eq)

def box27686_7_gram800 : Tree 12 := .close 57 0x10323261321063b8b39898b686a5967563756175957495a385a375a3857397539543a382a372a671537182718261854197317621a940964095402130321084a743a764a561a5a974957487a3a27382732173a07350739143a07275a1a6718671a47184715471a37153714371876170317621
private theorem box27686_7_gram800_checked : box27686_7_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram798_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram800_run (by decide +kernel)

def box27686_7_gram798 : Tree 12 := .split 17 0x61a5a621602197402130321061a5a27370324031a6212130321043a72173a3717031 1 7 (-29110064266603) box27686_7_gram799 box27686_7_gram800
private theorem box27686_7_gram798_checked : box27686_7_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram796_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram798_run box27686_7_gram798_left_eq box27686_7_gram798_right_eq box27686_7_gram799_checked box27686_7_gram800_checked

def box27686_7_gram796 : Tree 12 := .split 11 0x61a5a6216152a273527387a175a154a1a471a3716320 3 7 (48448096960337) box27686_7_gram797 box27686_7_gram798
private theorem box27686_7_gram796_checked : box27686_7_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram795_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram796_run box27686_7_gram796_left_eq box27686_7_gram796_right_eq box27686_7_gram797_checked box27686_7_gram798_checked

private def box27686_7_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram795_right.bind (run row27686Orientation.signs 21 0x645161a5a6217621914061a575a376a253714031a621632043a761a5a974a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_7_gram801_run0 : Option (Grid 12) := box27686_7_gram801_run0Rows.map Grid.ofRows
private theorem box27686_7_gram801_run0_eq : (box27686_7_gram795_right.bind (run row27686Orientation.signs 21 0x645161a5a6217621914061a575a376a253714031a621632043a761a5a974a27387a175a154a1a471a371)) = box27686_7_gram801_run0 := by decide +kernel

private theorem box27686_7_gram801_run : box27686_7_gram795_right.bind (run row27686Orientation.signs 21 0x645161a5a6217621914061a575a376a253714031a621632043a761a5a974a27387a175a154a1a471a371) = box27686_7_gram801_run0 :=
  box27686_7_gram801_run0_eq

private def box27686_7_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram801_run0 0 0 3 7 (48448096960337) false).map Grid.toRows)
private def box27686_7_gram801_left : Option (Grid 12) := box27686_7_gram801_leftRows.map Grid.ofRows
private theorem box27686_7_gram801_left_eq : splitChild? row27686Orientation.signs box27686_7_gram801_run0 0 0 3 7 (48448096960337) false = box27686_7_gram801_left := by decide +kernel

private def box27686_7_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram801_run0 0 0 3 7 (48448096960337) true).map Grid.toRows)
private def box27686_7_gram801_right : Option (Grid 12) := box27686_7_gram801_rightRows.map Grid.ofRows
private theorem box27686_7_gram801_right_eq : splitChild? row27686Orientation.signs box27686_7_gram801_run0 0 0 3 7 (48448096960337) true = box27686_7_gram801_right := by decide +kernel

private def box27686_7_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram801_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a375a3a65398a2a382a37276328671537182617621a9402130321063b9b39898b66375617587a375a392a390a3a2738273a0739853a382a3728671537182617621a940964095402130321061a56475957487a375a38573a27382735073a372703286716471537150314031a621762160212130321043a7617587a375a3a2732173a073a0727032a371537197317031))).map Grid.toRows)
private def box27686_7_gram802_run0 : Option (Grid 12) := box27686_7_gram802_run0Rows.map Grid.ofRows
private theorem box27686_7_gram802_run0_eq : (box27686_7_gram801_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a375a3a65398a2a382a37276328671537182617621a9402130321063b9b39898b66375617587a375a392a390a3a2738273a0739853a382a3728671537182617621a940964095402130321061a56475957487a375a38573a27382735073a372703286716471537150314031a621762160212130321043a7617587a375a3a2732173a073a0727032a371537197317031)) = box27686_7_gram802_run0 := by decide +kernel

private def box27686_7_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram802_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a375a3a65398a2a382a37276328671537182617621a9402130321063b9b39898b66375617587a375a392a390a3a2738273a0739853a382a3728671537182617621a940964095402130321061a56475))).map Grid.toRows)
private def box27686_7_gram802_run32 : Option (Grid 12) := box27686_7_gram802_run32Rows.map Grid.ofRows
private theorem box27686_7_gram802_run32_eq : (box27686_7_gram802_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a375a3a65398a2a382a37276328671537182617621a9402130321063b9b39898b66375617587a375a392a390a3a2738273a0739853a382a3728671537182617621a940964095402130321061a56475)) = box27686_7_gram802_run32 := by decide +kernel

private def box27686_7_gram802_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram802_run32.bind (run row27686Orientation.signs 12 0x63b8b39898b6637596a375a3a65398a2a382a37276328671))).map Grid.toRows)
private def box27686_7_gram802_run64 : Option (Grid 12) := box27686_7_gram802_run64Rows.map Grid.ofRows
private theorem box27686_7_gram802_run64_eq : (box27686_7_gram802_run32.bind (run row27686Orientation.signs 12 0x63b8b39898b6637596a375a3a65398a2a382a37276328671)) = box27686_7_gram802_run64 := by decide +kernel

private theorem box27686_7_gram802_run : box27686_7_gram801_left.bind (run row27686Orientation.signs 76 0x63b8b39898b6637596a375a3a65398a2a382a37276328671537182617621a9402130321063b9b39898b66375617587a375a392a390a3a2738273a0739853a382a3728671537182617621a940964095402130321061a56475957487a375a38573a27382735073a372703286716471537150314031a621762160212130321043a7617587a375a3a2732173a073a0727032a371537197317031) = box27686_7_gram802_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x63b8b39898b6637596a375a3a65398a2a382a37276328671537182617621a9402130321063b9b39898b66375617587a375a392a390a3a2738273a0739853a382a3728671537182617621a940964095402130321061a56475957487a375a38573a27382735073a372703286716471537150314031a621762160212130321043a7617587a375a3a2732173a073a0727032a371537197317031 box27686_7_gram802_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x63b8b39898b6637596a375a3a65398a2a382a37276328671537182617621a9402130321063b9b39898b66375617587a375a392a390a3a2738273a0739853a382a3728671537182617621a940964095402130321061a56475 box27686_7_gram802_run32_eq (box27686_7_gram802_run64_eq))

def box27686_7_gram802 : Tree 12 := .close 76 0x63b8b39898b6637596a375a3a65398a2a382a37276328671537182617621a9402130321063b9b39898b66375617587a375a392a390a3a2738273a0739853a382a3728671537182617621a940964095402130321061a56475957487a375a38573a27382735073a372703286716471537150314031a621762160212130321043a7617587a375a3a2732173a073a0727032a371537197317031
private theorem box27686_7_gram802_checked : box27686_7_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram801_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram802_run (by decide +kernel)

private def box27686_7_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram801_right.bind (run row27686Orientation.signs 32 0x61a56475957487a3807384a2a382a3728261a051973142314031a62143a742a761a587a375a3a27382735073a382a37253718261a62161a587a375a3a273a382a37253718261a62161a5a273a382a3728261a6216021321084a761a575a3a273a382a37253718261a62186212130321061a575a3a2738273a3727032a6212130321087a3a273a37221303210a273213032102173a372a072a3717031))).map Grid.toRows)
private def box27686_7_gram803_run0 : Option (Grid 12) := box27686_7_gram803_run0Rows.map Grid.ofRows
private theorem box27686_7_gram803_run0_eq : (box27686_7_gram801_right.bind (run row27686Orientation.signs 32 0x61a56475957487a3807384a2a382a3728261a051973142314031a62143a742a761a587a375a3a27382735073a382a37253718261a62161a587a375a3a273a382a37253718261a62161a5a273a382a3728261a6216021321084a761a575a3a273a382a37253718261a62186212130321061a575a3a2738273a3727032a6212130321087a3a273a37221303210a273213032102173a372a072a3717031)) = box27686_7_gram803_run0 := by decide +kernel

private def box27686_7_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram803_run0.bind (run row27686Orientation.signs 32 0x61a56475957487a3807384a2a382a3728261a051973142314031a62143a742a761a587a375a3a27382735073a382a37253718261a62161a587a375a3a273a382a37253718261a62161a5a273a382a3728261a6216021321084a761a5))).map Grid.toRows)
private def box27686_7_gram803_run32 : Option (Grid 12) := box27686_7_gram803_run32Rows.map Grid.ofRows
private theorem box27686_7_gram803_run32_eq : (box27686_7_gram803_run0.bind (run row27686Orientation.signs 32 0x61a56475957487a3807384a2a382a3728261a051973142314031a62143a742a761a587a375a3a27382735073a382a37253718261a62161a587a375a3a273a382a37253718261a62161a5a273a382a3728261a6216021321084a761a5)) = box27686_7_gram803_run32 := by decide +kernel

private def box27686_7_gram803_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram803_run32.bind (run row27686Orientation.signs 14 0x61a56475957487a3807384a2a382a3728261a051973142314031a621))).map Grid.toRows)
private def box27686_7_gram803_run64 : Option (Grid 12) := box27686_7_gram803_run64Rows.map Grid.ofRows
private theorem box27686_7_gram803_run64_eq : (box27686_7_gram803_run32.bind (run row27686Orientation.signs 14 0x61a56475957487a3807384a2a382a3728261a051973142314031a621)) = box27686_7_gram803_run64 := by decide +kernel

private theorem box27686_7_gram803_run : box27686_7_gram801_right.bind (run row27686Orientation.signs 78 0x61a56475957487a3807384a2a382a3728261a051973142314031a62143a742a761a587a375a3a27382735073a382a37253718261a62161a587a375a3a273a382a37253718261a62161a5a273a382a3728261a6216021321084a761a575a3a273a382a37253718261a62186212130321061a575a3a2738273a3727032a6212130321087a3a273a37221303210a273213032102173a372a072a3717031) = box27686_7_gram803_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x61a56475957487a3807384a2a382a3728261a051973142314031a62143a742a761a587a375a3a27382735073a382a37253718261a62161a587a375a3a273a382a37253718261a62161a5a273a382a3728261a6216021321084a761a575a3a273a382a37253718261a62186212130321061a575a3a2738273a3727032a6212130321087a3a273a37221303210a273213032102173a372a072a3717031 box27686_7_gram803_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x61a56475957487a3807384a2a382a3728261a051973142314031a62143a742a761a587a375a3a27382735073a382a37253718261a62161a587a375a3a273a382a37253718261a62161a5a273a382a3728261a6216021321084a761a5 box27686_7_gram803_run32_eq (box27686_7_gram803_run64_eq))

private def box27686_7_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram803_run64 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram803_left : Option (Grid 12) := box27686_7_gram803_leftRows.map Grid.ofRows
private theorem box27686_7_gram803_left_eq : splitChild? row27686Orientation.signs box27686_7_gram803_run64 0 0 1 7 (-29110064266603) false = box27686_7_gram803_left := by decide +kernel

private def box27686_7_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram803_run64 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram803_right : Option (Grid 12) := box27686_7_gram803_rightRows.map Grid.ofRows
private theorem box27686_7_gram803_right_eq : splitChild? row27686Orientation.signs box27686_7_gram803_run64 0 0 1 7 (-29110064266603) true = box27686_7_gram803_right := by decide +kernel

private def box27686_7_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram803_left.bind (run row27686Orientation.signs 17 0x63b996b8b39898b696718671637197317621984084a7617587a375a39143a3714371))).map Grid.toRows)
private def box27686_7_gram804_run0 : Option (Grid 12) := box27686_7_gram804_run0Rows.map Grid.ofRows
private theorem box27686_7_gram804_run0_eq : (box27686_7_gram803_left.bind (run row27686Orientation.signs 17 0x63b996b8b39898b696718671637197317621984084a7617587a375a39143a3714371)) = box27686_7_gram804_run0 := by decide +kernel

private theorem box27686_7_gram804_run : box27686_7_gram803_left.bind (run row27686Orientation.signs 17 0x63b996b8b39898b696718671637197317621984084a7617587a375a39143a3714371) = box27686_7_gram804_run0 :=
  box27686_7_gram804_run0_eq

def box27686_7_gram804 : Tree 12 := .close 17 0x63b996b8b39898b696718671637197317621984084a7617587a375a39143a3714371
private theorem box27686_7_gram804_checked : box27686_7_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram803_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram804_run (by decide +kernel)

private def box27686_7_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram803_right.bind (run row27686Orientation.signs 23 0x63b996b8b39898b696756375957495a375a39753954386715471a3715371437197317621a9409840964095409140))).map Grid.toRows)
private def box27686_7_gram805_run0 : Option (Grid 12) := box27686_7_gram805_run0Rows.map Grid.ofRows
private theorem box27686_7_gram805_run0_eq : (box27686_7_gram803_right.bind (run row27686Orientation.signs 23 0x63b996b8b39898b696756375957495a375a39753954386715471a3715371437197317621a9409840964095409140)) = box27686_7_gram805_run0 := by decide +kernel

private theorem box27686_7_gram805_run : box27686_7_gram803_right.bind (run row27686Orientation.signs 23 0x63b996b8b39898b696756375957495a375a39753954386715471a3715371437197317621a9409840964095409140) = box27686_7_gram805_run0 :=
  box27686_7_gram805_run0_eq

def box27686_7_gram805 : Tree 12 := .close 23 0x63b996b8b39898b696756375957495a375a39753954386715471a3715371437197317621a9409840964095409140
private theorem box27686_7_gram805_checked : box27686_7_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram803_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram805_run (by decide +kernel)

def box27686_7_gram803 : Tree 12 := .split 78 0x61a56475957487a3807384a2a382a3728261a051973142314031a62143a742a761a587a375a3a27382735073a382a37253718261a62161a587a375a3a273a382a37253718261a62161a5a273a382a3728261a6216021321084a761a575a3a273a382a37253718261a62186212130321061a575a3a2738273a3727032a6212130321087a3a273a37221303210a273213032102173a372a072a3717031 1 7 (-29110064266603) box27686_7_gram804 box27686_7_gram805
private theorem box27686_7_gram803_checked : box27686_7_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram801_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram803_run box27686_7_gram803_left_eq box27686_7_gram803_right_eq box27686_7_gram804_checked box27686_7_gram805_checked

def box27686_7_gram801 : Tree 12 := .split 21 0x645161a5a6217621914061a575a376a253714031a621632043a761a5a974a27387a175a154a1a471a371 3 7 (48448096960337) box27686_7_gram802 box27686_7_gram803
private theorem box27686_7_gram801_checked : box27686_7_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram795_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram801_run box27686_7_gram801_left_eq box27686_7_gram801_right_eq box27686_7_gram802_checked box27686_7_gram803_checked

def box27686_7_gram795 : Tree 12 := .split 13 0x2130321021303210923021303210217321303210217354712130 1 10 (134803401766387) box27686_7_gram796 box27686_7_gram801
theorem box27686_7_gram795_checked : box27686_7_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram775_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram795_run box27686_7_gram795_left_eq box27686_7_gram795_right_eq box27686_7_gram796_checked box27686_7_gram801_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
