module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram867_right.bind (run row27686Orientation.signs 10 0x21303210923021303210217353713210217375a1))).map Grid.toRows)
private def box27686_10_gram893_run0 : Option (Grid 12) := box27686_10_gram893_run0Rows.map Grid.ofRows
private theorem box27686_10_gram893_run0_eq : (box27686_10_gram867_right.bind (run row27686Orientation.signs 10 0x21303210923021303210217353713210217375a1)) = box27686_10_gram893_run0 := by decide +kernel

private theorem box27686_10_gram893_run : box27686_10_gram867_right.bind (run row27686Orientation.signs 10 0x21303210923021303210217353713210217375a1) = box27686_10_gram893_run0 :=
  box27686_10_gram893_run0_eq

private def box27686_10_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram893_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram893_left : Option (Grid 12) := box27686_10_gram893_leftRows.map Grid.ofRows
private theorem box27686_10_gram893_left_eq : splitChild? row27686Orientation.signs box27686_10_gram893_run0 0 0 1 10 (135756195730783) false = box27686_10_gram893_left := by decide +kernel

private def box27686_10_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram893_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram893_right : Option (Grid 12) := box27686_10_gram893_rightRows.map Grid.ofRows
private theorem box27686_10_gram893_right_eq : splitChild? row27686Orientation.signs box27686_10_gram893_run0 0 0 1 10 (135756195730783) true = box27686_10_gram893_right := by decide +kernel

private def box27686_10_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram893_left.bind (run row27686Orientation.signs 7 0x6152527387a175a154a1a4716320))).map Grid.toRows)
private def box27686_10_gram894_run0 : Option (Grid 12) := box27686_10_gram894_run0Rows.map Grid.ofRows
private theorem box27686_10_gram894_run0_eq : (box27686_10_gram893_left.bind (run row27686Orientation.signs 7 0x6152527387a175a154a1a4716320)) = box27686_10_gram894_run0 := by decide +kernel

private theorem box27686_10_gram894_run : box27686_10_gram893_left.bind (run row27686Orientation.signs 7 0x6152527387a175a154a1a4716320) = box27686_10_gram894_run0 :=
  box27686_10_gram894_run0_eq

private def box27686_10_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram894_run0 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram894_left : Option (Grid 12) := box27686_10_gram894_leftRows.map Grid.ofRows
private theorem box27686_10_gram894_left_eq : splitChild? row27686Orientation.signs box27686_10_gram894_run0 0 0 3 7 (49537980528146) false = box27686_10_gram894_left := by decide +kernel

private def box27686_10_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram894_run0 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram894_right : Option (Grid 12) := box27686_10_gram894_rightRows.map Grid.ofRows
private theorem box27686_10_gram894_right_eq : splitChild? row27686Orientation.signs box27686_10_gram894_run0 0 0 3 7 (49537980528146) true = box27686_10_gram894_right := by decide +kernel

private def box27686_10_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram894_left.bind (run row27686Orientation.signs 32 0x43a761a575a3a2738273a38253718261a62161a587a375a3a273a38253718261a62161a5a2738273a3828261a6212130321061a587a3a2738273a3828261a6212130321061a587a3a2738273a38287a3a273a38270328261a62161a5a27382738671a62176212130321061a5a6212130321061a587a3a2732173a62121303210a2732173a371))).map Grid.toRows)
private def box27686_10_gram895_run0 : Option (Grid 12) := box27686_10_gram895_run0Rows.map Grid.ofRows
private theorem box27686_10_gram895_run0_eq : (box27686_10_gram894_left.bind (run row27686Orientation.signs 32 0x43a761a575a3a2738273a38253718261a62161a587a375a3a273a38253718261a62161a5a2738273a3828261a6212130321061a587a3a2738273a3828261a6212130321061a587a3a2738273a38287a3a273a38270328261a62161a5a27382738671a62176212130321061a5a6212130321061a587a3a2732173a62121303210a2732173a371)) = box27686_10_gram895_run0 := by decide +kernel

private def box27686_10_gram895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram895_run0.bind (run row27686Orientation.signs 32 0x43a761a575a3a2738273a38253718261a62161a587a375a3a273a38253718261a62161a5a2738273a3828261a6212130321061a587a3a2738273a3828261a6212130321061a5))).map Grid.toRows)
private def box27686_10_gram895_run32 : Option (Grid 12) := box27686_10_gram895_run32Rows.map Grid.ofRows
private theorem box27686_10_gram895_run32_eq : (box27686_10_gram895_run0.bind (run row27686Orientation.signs 32 0x43a761a575a3a2738273a38253718261a62161a587a375a3a273a38253718261a62161a5a2738273a3828261a6212130321061a587a3a2738273a3828261a6212130321061a5)) = box27686_10_gram895_run32 := by decide +kernel

private def box27686_10_gram895_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram895_run32.bind (run row27686Orientation.signs 3 0x43a761a575a3))).map Grid.toRows)
private def box27686_10_gram895_run64 : Option (Grid 12) := box27686_10_gram895_run64Rows.map Grid.ofRows
private theorem box27686_10_gram895_run64_eq : (box27686_10_gram895_run32.bind (run row27686Orientation.signs 3 0x43a761a575a3)) = box27686_10_gram895_run64 := by decide +kernel

private theorem box27686_10_gram895_run : box27686_10_gram894_left.bind (run row27686Orientation.signs 67 0x43a761a575a3a2738273a38253718261a62161a587a375a3a273a38253718261a62161a5a2738273a3828261a6212130321061a587a3a2738273a3828261a6212130321061a587a3a2738273a38287a3a273a38270328261a62161a5a27382738671a62176212130321061a5a6212130321061a587a3a2732173a62121303210a2732173a371) = box27686_10_gram895_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x43a761a575a3a2738273a38253718261a62161a587a375a3a273a38253718261a62161a5a2738273a3828261a6212130321061a587a3a2738273a3828261a6212130321061a587a3a2738273a38287a3a273a38270328261a62161a5a27382738671a62176212130321061a5a6212130321061a587a3a2732173a62121303210a2732173a371 box27686_10_gram895_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x43a761a575a3a2738273a38253718261a62161a587a375a3a273a38253718261a62161a5a2738273a3828261a6212130321061a587a3a2738273a3828261a6212130321061a5 box27686_10_gram895_run32_eq (box27686_10_gram895_run64_eq))

private def box27686_10_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram895_run64 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram895_left : Option (Grid 12) := box27686_10_gram895_leftRows.map Grid.ofRows
private theorem box27686_10_gram895_left_eq : splitChild? row27686Orientation.signs box27686_10_gram895_run64 0 0 1 7 (-30660818386996) false = box27686_10_gram895_left := by decide +kernel

private def box27686_10_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram895_run64 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram895_right : Option (Grid 12) := box27686_10_gram895_rightRows.map Grid.ofRows
private theorem box27686_10_gram895_right_eq : splitChild? row27686Orientation.signs box27686_10_gram895_run64 0 0 1 7 (-30660818386996) true = box27686_10_gram895_right := by decide +kernel

private def box27686_10_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram895_left.bind (run row27686Orientation.signs 28 0x63b8b39898b6637575a3a3829671867153718271826197317621984084a7617587a375a380a3a273a073807391438732a471a37153714371))).map Grid.toRows)
private def box27686_10_gram896_run0 : Option (Grid 12) := box27686_10_gram896_run0Rows.map Grid.ofRows
private theorem box27686_10_gram896_run0_eq : (box27686_10_gram895_left.bind (run row27686Orientation.signs 28 0x63b8b39898b6637575a3a3829671867153718271826197317621984084a7617587a375a380a3a273a073807391438732a471a37153714371)) = box27686_10_gram896_run0 := by decide +kernel

private theorem box27686_10_gram896_run : box27686_10_gram895_left.bind (run row27686Orientation.signs 28 0x63b8b39898b6637575a3a3829671867153718271826197317621984084a7617587a375a380a3a273a073807391438732a471a37153714371) = box27686_10_gram896_run0 :=
  box27686_10_gram896_run0_eq

def box27686_10_gram896 : Tree 12 := .close 28 0x63b8b39898b6637575a3a3829671867153718271826197317621984084a7617587a375a380a3a273a073807391438732a471a37153714371
private theorem box27686_10_gram896_checked : box27686_10_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram895_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram896_run (by decide +kernel)

private def box27686_10_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram895_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a375a398a2a3829671867163715371827182619731a6217621a321632192a0a940213032106175a97487a375a3a2732173a0739143a382a072a471a37153718261703140317621))).map Grid.toRows)
private def box27686_10_gram897_run0 : Option (Grid 12) := box27686_10_gram897_run0Rows.map Grid.ofRows
private theorem box27686_10_gram897_run0_eq : (box27686_10_gram895_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a375a398a2a3829671867163715371827182619731a6217621a321632192a0a940213032106175a97487a375a3a2732173a0739143a382a072a471a37153718261703140317621)) = box27686_10_gram897_run0 := by decide +kernel

private def box27686_10_gram897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram897_run0.bind (run row27686Orientation.signs 8 0x63b8b39898b6637596a375a398a2a382))).map Grid.toRows)
private def box27686_10_gram897_run32 : Option (Grid 12) := box27686_10_gram897_run32Rows.map Grid.ofRows
private theorem box27686_10_gram897_run32_eq : (box27686_10_gram897_run0.bind (run row27686Orientation.signs 8 0x63b8b39898b6637596a375a398a2a382)) = box27686_10_gram897_run32 := by decide +kernel

private theorem box27686_10_gram897_run : box27686_10_gram895_right.bind (run row27686Orientation.signs 40 0x63b8b39898b6637596a375a398a2a3829671867163715371827182619731a6217621a321632192a0a940213032106175a97487a375a3a2732173a0739143a382a072a471a37153718261703140317621) = box27686_10_gram897_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b8b39898b6637596a375a398a2a3829671867163715371827182619731a6217621a321632192a0a940213032106175a97487a375a3a2732173a0739143a382a072a471a37153718261703140317621 box27686_10_gram897_run0_eq (box27686_10_gram897_run32_eq)

def box27686_10_gram897 : Tree 12 := .close 40 0x63b8b39898b6637596a375a398a2a3829671867163715371827182619731a6217621a321632192a0a940213032106175a97487a375a3a2732173a0739143a382a072a471a37153718261703140317621
private theorem box27686_10_gram897_checked : box27686_10_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram895_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram897_run (by decide +kernel)

def box27686_10_gram895 : Tree 12 := .split 67 0x43a761a575a3a2738273a38253718261a62161a587a375a3a273a38253718261a62161a5a2738273a3828261a6212130321061a587a3a2738273a3828261a6212130321061a587a3a2738273a38287a3a273a38270328261a62161a5a27382738671a62176212130321061a5a6212130321061a587a3a2732173a62121303210a2732173a371 1 7 (-30660818386996) box27686_10_gram896 box27686_10_gram897
private theorem box27686_10_gram895_checked : box27686_10_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram894_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram895_run box27686_10_gram895_left_eq box27686_10_gram895_right_eq box27686_10_gram896_checked box27686_10_gram897_checked

private def box27686_10_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram894_right.bind (run row27686Orientation.signs 19 0x61a5a62161a5a6212130321061a5a62121303210a273213032102130321043a787a32173a371))).map Grid.toRows)
private def box27686_10_gram898_run0 : Option (Grid 12) := box27686_10_gram898_run0Rows.map Grid.ofRows
private theorem box27686_10_gram898_run0_eq : (box27686_10_gram894_right.bind (run row27686Orientation.signs 19 0x61a5a62161a5a6212130321061a5a62121303210a273213032102130321043a787a32173a371)) = box27686_10_gram898_run0 := by decide +kernel

private theorem box27686_10_gram898_run : box27686_10_gram894_right.bind (run row27686Orientation.signs 19 0x61a5a62161a5a6212130321061a5a62121303210a273213032102130321043a787a32173a371) = box27686_10_gram898_run0 :=
  box27686_10_gram898_run0_eq

private def box27686_10_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram898_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram898_left : Option (Grid 12) := box27686_10_gram898_leftRows.map Grid.ofRows
private theorem box27686_10_gram898_left_eq : splitChild? row27686Orientation.signs box27686_10_gram898_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram898_left := by decide +kernel

private def box27686_10_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram898_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram898_right : Option (Grid 12) := box27686_10_gram898_rightRows.map Grid.ofRows
private theorem box27686_10_gram898_right_eq : splitChild? row27686Orientation.signs box27686_10_gram898_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram898_right := by decide +kernel

private def box27686_10_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram898_left.bind (run row27686Orientation.signs 32 0x826186b996b861b898b6617582a3b193a2738173a382b1628732763282618621984086b963b996b8b39898b6b283807384a28432987196718671826197319140b39898b682a3827381739871967186716371973142314031617587a3a273914375a1a471a371437170317621))).map Grid.toRows)
private def box27686_10_gram899_run0 : Option (Grid 12) := box27686_10_gram899_run0Rows.map Grid.ofRows
private theorem box27686_10_gram899_run0_eq : (box27686_10_gram898_left.bind (run row27686Orientation.signs 32 0x826186b996b861b898b6617582a3b193a2738173a382b1628732763282618621984086b963b996b8b39898b6b283807384a28432987196718671826197319140b39898b682a3827381739871967186716371973142314031617587a3a273914375a1a471a371437170317621)) = box27686_10_gram899_run0 := by decide +kernel

private def box27686_10_gram899_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram899_run0.bind (run row27686Orientation.signs 22 0x826186b996b861b898b6617582a3b193a2738173a382b1628732763282618621984086b963b996b8b39898b6))).map Grid.toRows)
private def box27686_10_gram899_run32 : Option (Grid 12) := box27686_10_gram899_run32Rows.map Grid.ofRows
private theorem box27686_10_gram899_run32_eq : (box27686_10_gram899_run0.bind (run row27686Orientation.signs 22 0x826186b996b861b898b6617582a3b193a2738173a382b1628732763282618621984086b963b996b8b39898b6)) = box27686_10_gram899_run32 := by decide +kernel

private theorem box27686_10_gram899_run : box27686_10_gram898_left.bind (run row27686Orientation.signs 54 0x826186b996b861b898b6617582a3b193a2738173a382b1628732763282618621984086b963b996b8b39898b6b283807384a28432987196718671826197319140b39898b682a3827381739871967186716371973142314031617587a3a273914375a1a471a371437170317621) = box27686_10_gram899_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x826186b996b861b898b6617582a3b193a2738173a382b1628732763282618621984086b963b996b8b39898b6b283807384a28432987196718671826197319140b39898b682a3827381739871967186716371973142314031617587a3a273914375a1a471a371437170317621 box27686_10_gram899_run0_eq (box27686_10_gram899_run32_eq)

def box27686_10_gram899 : Tree 12 := .close 54 0x826186b996b861b898b6617582a3b193a2738173a382b1628732763282618621984086b963b996b8b39898b6b283807384a28432987196718671826197319140b39898b682a3827381739871967186716371973142314031617587a3a273914375a1a471a371437170317621
private theorem box27686_10_gram899_checked : box27686_10_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram898_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram899_run (by decide +kernel)

private def box27686_10_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram898_right.bind (run row27686Orientation.signs 32 0xb2a6ba96ba8686a5a97497a396a385a3b283a6738573a273a9639753a6539543a382a372a63276326371537182617621a9402130321096b863b8b39843a798b66175957475a382a3a2738173a07398a287a2a382a37287328671826197314031762192a0a94096402130321043a764a561a5a97487a382a3a27382738173a0739143a382a07287327032a67164715371827182614031a621762160212130321043a7617587a3a2738273217387a175a18671a4715471a371437170317621))).map Grid.toRows)
private def box27686_10_gram900_run0 : Option (Grid 12) := box27686_10_gram900_run0Rows.map Grid.ofRows
private theorem box27686_10_gram900_run0_eq : (box27686_10_gram898_right.bind (run row27686Orientation.signs 32 0xb2a6ba96ba8686a5a97497a396a385a3b283a6738573a273a9639753a6539543a382a372a63276326371537182617621a9402130321096b863b8b39843a798b66175957475a382a3a2738173a07398a287a2a382a37287328671826197314031762192a0a94096402130321043a764a561a5a97487a382a3a27382738173a0739143a382a07287327032a67164715371827182614031a621762160212130321043a7617587a3a2738273217387a175a18671a4715471a371437170317621)) = box27686_10_gram900_run0 := by decide +kernel

private def box27686_10_gram900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram900_run0.bind (run row27686Orientation.signs 32 0xb2a6ba96ba8686a5a97497a396a385a3b283a6738573a273a9639753a6539543a382a372a63276326371537182617621a9402130321096b863b8b39843a798b66175957475a382a3a2738173a07398a287a2a382a37287328671826197314031762192a0a94096402130321043a764a561a5a97487a382a3a27382738173))).map Grid.toRows)
private def box27686_10_gram900_run32 : Option (Grid 12) := box27686_10_gram900_run32Rows.map Grid.ofRows
private theorem box27686_10_gram900_run32_eq : (box27686_10_gram900_run0.bind (run row27686Orientation.signs 32 0xb2a6ba96ba8686a5a97497a396a385a3b283a6738573a273a9639753a6539543a382a372a63276326371537182617621a9402130321096b863b8b39843a798b66175957475a382a3a2738173a07398a287a2a382a37287328671826197314031762192a0a94096402130321043a764a561a5a97487a382a3a27382738173)) = box27686_10_gram900_run32 := by decide +kernel

private def box27686_10_gram900_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram900_run32.bind (run row27686Orientation.signs 31 0xb2a6ba96ba8686a5a97497a396a385a3b283a6738573a273a9639753a6539543a382a372a63276326371537182617621a9402130321096b863b8b39843a7))).map Grid.toRows)
private def box27686_10_gram900_run64 : Option (Grid 12) := box27686_10_gram900_run64Rows.map Grid.ofRows
private theorem box27686_10_gram900_run64_eq : (box27686_10_gram900_run32.bind (run row27686Orientation.signs 31 0xb2a6ba96ba8686a5a97497a396a385a3b283a6738573a273a9639753a6539543a382a372a63276326371537182617621a9402130321096b863b8b39843a7)) = box27686_10_gram900_run64 := by decide +kernel

private theorem box27686_10_gram900_run : box27686_10_gram898_right.bind (run row27686Orientation.signs 95 0xb2a6ba96ba8686a5a97497a396a385a3b283a6738573a273a9639753a6539543a382a372a63276326371537182617621a9402130321096b863b8b39843a798b66175957475a382a3a2738173a07398a287a2a382a37287328671826197314031762192a0a94096402130321043a764a561a5a97487a382a3a27382738173a0739143a382a07287327032a67164715371827182614031a621762160212130321043a7617587a3a2738273217387a175a18671a4715471a371437170317621) = box27686_10_gram900_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0xb2a6ba96ba8686a5a97497a396a385a3b283a6738573a273a9639753a6539543a382a372a63276326371537182617621a9402130321096b863b8b39843a798b66175957475a382a3a2738173a07398a287a2a382a37287328671826197314031762192a0a94096402130321043a764a561a5a97487a382a3a27382738173a0739143a382a07287327032a67164715371827182614031a621762160212130321043a7617587a3a2738273217387a175a18671a4715471a371437170317621 box27686_10_gram900_run0_eq (run_from_eq row27686Orientation.signs 32 31 0xb2a6ba96ba8686a5a97497a396a385a3b283a6738573a273a9639753a6539543a382a372a63276326371537182617621a9402130321096b863b8b39843a798b66175957475a382a3a2738173a07398a287a2a382a37287328671826197314031762192a0a94096402130321043a764a561a5a97487a382a3a27382738173 box27686_10_gram900_run32_eq (box27686_10_gram900_run64_eq))

def box27686_10_gram900 : Tree 12 := .close 95 0xb2a6ba96ba8686a5a97497a396a385a3b283a6738573a273a9639753a6539543a382a372a63276326371537182617621a9402130321096b863b8b39843a798b66175957475a382a3a2738173a07398a287a2a382a37287328671826197314031762192a0a94096402130321043a764a561a5a97487a382a3a27382738173a0739143a382a07287327032a67164715371827182614031a621762160212130321043a7617587a3a2738273217387a175a18671a4715471a371437170317621
private theorem box27686_10_gram900_checked : box27686_10_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram898_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram900_run (by decide +kernel)

def box27686_10_gram898 : Tree 12 := .split 19 0x61a5a62161a5a6212130321061a5a62121303210a273213032102130321043a787a32173a371 1 7 (-30660818386996) box27686_10_gram899 box27686_10_gram900
private theorem box27686_10_gram898_checked : box27686_10_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram894_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram898_run box27686_10_gram898_left_eq box27686_10_gram898_right_eq box27686_10_gram899_checked box27686_10_gram900_checked

def box27686_10_gram894 : Tree 12 := .split 7 0x6152527387a175a154a1a4716320 3 7 (49537980528146) box27686_10_gram895 box27686_10_gram898
private theorem box27686_10_gram894_checked : box27686_10_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram893_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram894_run box27686_10_gram894_left_eq box27686_10_gram894_right_eq box27686_10_gram895_checked box27686_10_gram898_checked

private def box27686_10_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram893_right.bind (run row27686Orientation.signs 4 0xa97487a154a1a471))).map Grid.toRows)
private def box27686_10_gram901_run0 : Option (Grid 12) := box27686_10_gram901_run0Rows.map Grid.ofRows
private theorem box27686_10_gram901_run0_eq : (box27686_10_gram893_right.bind (run row27686Orientation.signs 4 0xa97487a154a1a471)) = box27686_10_gram901_run0 := by decide +kernel

private theorem box27686_10_gram901_run : box27686_10_gram893_right.bind (run row27686Orientation.signs 4 0xa97487a154a1a471) = box27686_10_gram901_run0 :=
  box27686_10_gram901_run0_eq

private def box27686_10_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram901_run0 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram901_left : Option (Grid 12) := box27686_10_gram901_leftRows.map Grid.ofRows
private theorem box27686_10_gram901_left_eq : splitChild? row27686Orientation.signs box27686_10_gram901_run0 0 0 3 7 (49537980528146) false = box27686_10_gram901_left := by decide +kernel

private def box27686_10_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram901_run0 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram901_right : Option (Grid 12) := box27686_10_gram901_rightRows.map Grid.ofRows
private theorem box27686_10_gram901_right_eq : splitChild? row27686Orientation.signs box27686_10_gram901_run0 0 0 3 7 (49537980528146) true = box27686_10_gram901_right := by decide +kernel

private def box27686_10_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram901_left.bind (run row27686Orientation.signs 32 0x9640647176216021a9402130321061a5a051a621213061a5a27350737032a621321061a5957475a3a273537197319140213021734031321043a787a375a32173a072a3717031))).map Grid.toRows)
private def box27686_10_gram902_run0 : Option (Grid 12) := box27686_10_gram902_run0Rows.map Grid.ofRows
private theorem box27686_10_gram902_run0_eq : (box27686_10_gram901_left.bind (run row27686Orientation.signs 32 0x9640647176216021a9402130321061a5a051a621213061a5a27350737032a621321061a5957475a3a273537197319140213021734031321043a787a375a32173a072a3717031)) = box27686_10_gram902_run0 := by decide +kernel

private def box27686_10_gram902_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram902_run0.bind (run row27686Orientation.signs 3 0x964064717621))).map Grid.toRows)
private def box27686_10_gram902_run32 : Option (Grid 12) := box27686_10_gram902_run32Rows.map Grid.ofRows
private theorem box27686_10_gram902_run32_eq : (box27686_10_gram902_run0.bind (run row27686Orientation.signs 3 0x964064717621)) = box27686_10_gram902_run32 := by decide +kernel

private theorem box27686_10_gram902_run : box27686_10_gram901_left.bind (run row27686Orientation.signs 35 0x9640647176216021a9402130321061a5a051a621213061a5a27350737032a621321061a5957475a3a273537197319140213021734031321043a787a375a32173a072a3717031) = box27686_10_gram902_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x9640647176216021a9402130321061a5a051a621213061a5a27350737032a621321061a5957475a3a273537197319140213021734031321043a787a375a32173a072a3717031 box27686_10_gram902_run0_eq (box27686_10_gram902_run32_eq)

private def box27686_10_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram902_run32 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram902_left : Option (Grid 12) := box27686_10_gram902_leftRows.map Grid.ofRows
private theorem box27686_10_gram902_left_eq : splitChild? row27686Orientation.signs box27686_10_gram902_run32 0 0 1 7 (-30660818386996) false = box27686_10_gram902_left := by decide +kernel

private def box27686_10_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram902_run32 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram902_right : Option (Grid 12) := box27686_10_gram902_rightRows.map Grid.ofRows
private theorem box27686_10_gram902_right_eq : splitChild? row27686Orientation.signs box27686_10_gram902_run32 0 0 1 7 (-30660818386996) true = box27686_10_gram902_right := by decide +kernel

private def box27686_10_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram902_left.bind (run row27686Orientation.signs 23 0x765376326371537163b9b39898b6985396718671617587a375a385739753954391435471a3715371437197317621))).map Grid.toRows)
private def box27686_10_gram903_run0 : Option (Grid 12) := box27686_10_gram903_run0Rows.map Grid.ofRows
private theorem box27686_10_gram903_run0_eq : (box27686_10_gram902_left.bind (run row27686Orientation.signs 23 0x765376326371537163b9b39898b6985396718671617587a375a385739753954391435471a3715371437197317621)) = box27686_10_gram903_run0 := by decide +kernel

private theorem box27686_10_gram903_run : box27686_10_gram902_left.bind (run row27686Orientation.signs 23 0x765376326371537163b9b39898b6985396718671617587a375a385739753954391435471a3715371437197317621) = box27686_10_gram903_run0 :=
  box27686_10_gram903_run0_eq

def box27686_10_gram903 : Tree 12 := .close 23 0x765376326371537163b9b39898b6985396718671617587a375a385739753954391435471a3715371437197317621
private theorem box27686_10_gram903_checked : box27686_10_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram902_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram903_run (by decide +kernel)

private def box27686_10_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram902_right.bind (run row27686Orientation.signs 32 0xa165a674649361737653645396437632643254a163715371423176212130321063b9b39843a798b6967561759574a17495a375a3217398539753954386718571a4715471a3715371437197317621))).map Grid.toRows)
private def box27686_10_gram904_run0 : Option (Grid 12) := box27686_10_gram904_run0Rows.map Grid.ofRows
private theorem box27686_10_gram904_run0_eq : (box27686_10_gram902_right.bind (run row27686Orientation.signs 32 0xa165a674649361737653645396437632643254a163715371423176212130321063b9b39843a798b6967561759574a17495a375a3217398539753954386718571a4715471a3715371437197317621)) = box27686_10_gram904_run0 := by decide +kernel

private def box27686_10_gram904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram904_run0.bind (run row27686Orientation.signs 7 0xa165a67464936173765364539643))).map Grid.toRows)
private def box27686_10_gram904_run32 : Option (Grid 12) := box27686_10_gram904_run32Rows.map Grid.ofRows
private theorem box27686_10_gram904_run32_eq : (box27686_10_gram904_run0.bind (run row27686Orientation.signs 7 0xa165a67464936173765364539643)) = box27686_10_gram904_run32 := by decide +kernel

private theorem box27686_10_gram904_run : box27686_10_gram902_right.bind (run row27686Orientation.signs 39 0xa165a674649361737653645396437632643254a163715371423176212130321063b9b39843a798b6967561759574a17495a375a3217398539753954386718571a4715471a3715371437197317621) = box27686_10_gram904_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa165a674649361737653645396437632643254a163715371423176212130321063b9b39843a798b6967561759574a17495a375a3217398539753954386718571a4715471a3715371437197317621 box27686_10_gram904_run0_eq (box27686_10_gram904_run32_eq)

def box27686_10_gram904 : Tree 12 := .close 39 0xa165a674649361737653645396437632643254a163715371423176212130321063b9b39843a798b6967561759574a17495a375a3217398539753954386718571a4715471a3715371437197317621
private theorem box27686_10_gram904_checked : box27686_10_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram902_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram904_run (by decide +kernel)

def box27686_10_gram902 : Tree 12 := .split 35 0x9640647176216021a9402130321061a5a051a621213061a5a27350737032a621321061a5957475a3a273537197319140213021734031321043a787a375a32173a072a3717031 1 7 (-30660818386996) box27686_10_gram903 box27686_10_gram904
private theorem box27686_10_gram902_checked : box27686_10_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram901_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram902_run box27686_10_gram902_left_eq box27686_10_gram902_right_eq box27686_10_gram903_checked box27686_10_gram904_checked

private def box27686_10_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram901_right.bind (run row27686Orientation.signs 23 0x2130321043a761a5957487a375a3a3725371a6212130321061a575a3a62197402130321061a5a2732173a3717031))).map Grid.toRows)
private def box27686_10_gram905_run0 : Option (Grid 12) := box27686_10_gram905_run0Rows.map Grid.ofRows
private theorem box27686_10_gram905_run0_eq : (box27686_10_gram901_right.bind (run row27686Orientation.signs 23 0x2130321043a761a5957487a375a3a3725371a6212130321061a575a3a62197402130321061a5a2732173a3717031)) = box27686_10_gram905_run0 := by decide +kernel

private theorem box27686_10_gram905_run : box27686_10_gram901_right.bind (run row27686Orientation.signs 23 0x2130321043a761a5957487a375a3a3725371a6212130321061a575a3a62197402130321061a5a2732173a3717031) = box27686_10_gram905_run0 :=
  box27686_10_gram905_run0_eq

private def box27686_10_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram905_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram905_left : Option (Grid 12) := box27686_10_gram905_leftRows.map Grid.ofRows
private theorem box27686_10_gram905_left_eq : splitChild? row27686Orientation.signs box27686_10_gram905_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram905_left := by decide +kernel

private def box27686_10_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram905_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram905_right : Option (Grid 12) := box27686_10_gram905_rightRows.map Grid.ofRows
private theorem box27686_10_gram905_right_eq : splitChild? row27686Orientation.signs box27686_10_gram905_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram905_right := by decide +kernel

private def box27686_10_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram905_left.bind (run row27686Orientation.signs 32 0x21b6b2a6b296ba86b17686a5617596a375a392a3b193b283a6738573a2738273a6537653a38287327632b7816371826132a0914086b963b9b39821a798b690a3b193a27382738173a073b16296718671762198402130b39884a798b66175b79487a375a3807397539543a37296718671547153719731762132a0a94098409140213084a7617587a375a3a273a0738073a3725371403132a075a3a273a0739143a072a3715371437170317621))).map Grid.toRows)
private def box27686_10_gram906_run0 : Option (Grid 12) := box27686_10_gram906_run0Rows.map Grid.ofRows
private theorem box27686_10_gram906_run0_eq : (box27686_10_gram905_left.bind (run row27686Orientation.signs 32 0x21b6b2a6b296ba86b17686a5617596a375a392a3b193b283a6738573a2738273a6537653a38287327632b7816371826132a0914086b963b9b39821a798b690a3b193a27382738173a073b16296718671762198402130b39884a798b66175b79487a375a3807397539543a37296718671547153719731762132a0a94098409140213084a7617587a375a3a273a0738073a3725371403132a075a3a273a0739143a072a3715371437170317621)) = box27686_10_gram906_run0 := by decide +kernel

private def box27686_10_gram906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram906_run0.bind (run row27686Orientation.signs 32 0x21b6b2a6b296ba86b17686a5617596a375a392a3b193b283a6738573a2738273a6537653a38287327632b7816371826132a0914086b963b9b39821a798b690a3b193a27382738173a073b16296718671762198402130b39884a798b66175b79487a375a3807397539543a372))).map Grid.toRows)
private def box27686_10_gram906_run32 : Option (Grid 12) := box27686_10_gram906_run32Rows.map Grid.ofRows
private theorem box27686_10_gram906_run32_eq : (box27686_10_gram906_run0.bind (run row27686Orientation.signs 32 0x21b6b2a6b296ba86b17686a5617596a375a392a3b193b283a6738573a2738273a6537653a38287327632b7816371826132a0914086b963b9b39821a798b690a3b193a27382738173a073b16296718671762198402130b39884a798b66175b79487a375a3807397539543a372)) = box27686_10_gram906_run32 := by decide +kernel

private def box27686_10_gram906_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram906_run32.bind (run row27686Orientation.signs 22 0x21b6b2a6b296ba86b17686a5617596a375a392a3b193b283a6738573a2738273a6537653a38287327632b781))).map Grid.toRows)
private def box27686_10_gram906_run64 : Option (Grid 12) := box27686_10_gram906_run64Rows.map Grid.ofRows
private theorem box27686_10_gram906_run64_eq : (box27686_10_gram906_run32.bind (run row27686Orientation.signs 22 0x21b6b2a6b296ba86b17686a5617596a375a392a3b193b283a6738573a2738273a6537653a38287327632b781)) = box27686_10_gram906_run64 := by decide +kernel

private theorem box27686_10_gram906_run : box27686_10_gram905_left.bind (run row27686Orientation.signs 86 0x21b6b2a6b296ba86b17686a5617596a375a392a3b193b283a6738573a2738273a6537653a38287327632b7816371826132a0914086b963b9b39821a798b690a3b193a27382738173a073b16296718671762198402130b39884a798b66175b79487a375a3807397539543a37296718671547153719731762132a0a94098409140213084a7617587a375a3a273a0738073a3725371403132a075a3a273a0739143a072a3715371437170317621) = box27686_10_gram906_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x21b6b2a6b296ba86b17686a5617596a375a392a3b193b283a6738573a2738273a6537653a38287327632b7816371826132a0914086b963b9b39821a798b690a3b193a27382738173a073b16296718671762198402130b39884a798b66175b79487a375a3807397539543a37296718671547153719731762132a0a94098409140213084a7617587a375a3a273a0738073a3725371403132a075a3a273a0739143a072a3715371437170317621 box27686_10_gram906_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x21b6b2a6b296ba86b17686a5617596a375a392a3b193b283a6738573a2738273a6537653a38287327632b7816371826132a0914086b963b9b39821a798b690a3b193a27382738173a073b16296718671762198402130b39884a798b66175b79487a375a3807397539543a372 box27686_10_gram906_run32_eq (box27686_10_gram906_run64_eq))

def box27686_10_gram906 : Tree 12 := .close 86 0x21b6b2a6b296ba86b17686a5617596a375a392a3b193b283a6738573a2738273a6537653a38287327632b7816371826132a0914086b963b9b39821a798b690a3b193a27382738173a073b16296718671762198402130b39884a798b66175b79487a375a3807397539543a37296718671547153719731762132a0a94098409140213084a7617587a375a3a273a0738073a3725371403132a075a3a273a0739143a072a3715371437170317621
private theorem box27686_10_gram906_checked : box27686_10_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram905_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram906_run (by decide +kernel)

private def box27686_10_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram905_right.bind (run row27686Orientation.signs 32 0x103232612130321063b9b39821a798b6967563756175957475a3a273985397539543a37254a1867153715341762163212130321043a721a761759574a17487a375a38573a27397539543a4715471a371537143717621))).map Grid.toRows)
private def box27686_10_gram907_run0 : Option (Grid 12) := box27686_10_gram907_run0Rows.map Grid.ofRows
private theorem box27686_10_gram907_run0_eq : (box27686_10_gram905_right.bind (run row27686Orientation.signs 32 0x103232612130321063b9b39821a798b6967563756175957475a3a273985397539543a37254a1867153715341762163212130321043a721a761759574a17487a375a38573a27397539543a4715471a371537143717621)) = box27686_10_gram907_run0 := by decide +kernel

private def box27686_10_gram907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram907_run0.bind (run row27686Orientation.signs 11 0x103232612130321063b9b39821a798b6967563756175))).map Grid.toRows)
private def box27686_10_gram907_run32 : Option (Grid 12) := box27686_10_gram907_run32Rows.map Grid.ofRows
private theorem box27686_10_gram907_run32_eq : (box27686_10_gram907_run0.bind (run row27686Orientation.signs 11 0x103232612130321063b9b39821a798b6967563756175)) = box27686_10_gram907_run32 := by decide +kernel

private theorem box27686_10_gram907_run : box27686_10_gram905_right.bind (run row27686Orientation.signs 43 0x103232612130321063b9b39821a798b6967563756175957475a3a273985397539543a37254a1867153715341762163212130321043a721a761759574a17487a375a38573a27397539543a4715471a371537143717621) = box27686_10_gram907_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x103232612130321063b9b39821a798b6967563756175957475a3a273985397539543a37254a1867153715341762163212130321043a721a761759574a17487a375a38573a27397539543a4715471a371537143717621 box27686_10_gram907_run0_eq (box27686_10_gram907_run32_eq)

def box27686_10_gram907 : Tree 12 := .close 43 0x103232612130321063b9b39821a798b6967563756175957475a3a273985397539543a37254a1867153715341762163212130321043a721a761759574a17487a375a38573a27397539543a4715471a371537143717621
private theorem box27686_10_gram907_checked : box27686_10_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram905_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram907_run (by decide +kernel)

def box27686_10_gram905 : Tree 12 := .split 23 0x2130321043a761a5957487a375a3a3725371a6212130321061a575a3a62197402130321061a5a2732173a3717031 1 7 (-30660818386996) box27686_10_gram906 box27686_10_gram907
private theorem box27686_10_gram905_checked : box27686_10_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram901_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram905_run box27686_10_gram905_left_eq box27686_10_gram905_right_eq box27686_10_gram906_checked box27686_10_gram907_checked

def box27686_10_gram901 : Tree 12 := .split 4 0xa97487a154a1a471 3 7 (49537980528146) box27686_10_gram902 box27686_10_gram905
private theorem box27686_10_gram901_checked : box27686_10_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram893_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram901_run box27686_10_gram901_left_eq box27686_10_gram901_right_eq box27686_10_gram902_checked box27686_10_gram905_checked

def box27686_10_gram893 : Tree 12 := .split 10 0x21303210923021303210217353713210217375a1 1 10 (135756195730783) box27686_10_gram894 box27686_10_gram901
theorem box27686_10_gram893_checked : box27686_10_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram867_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram893_run box27686_10_gram893_left_eq box27686_10_gram893_right_eq box27686_10_gram894_checked box27686_10_gram901_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
