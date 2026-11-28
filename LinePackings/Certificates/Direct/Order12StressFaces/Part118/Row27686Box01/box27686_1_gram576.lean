module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram575_left.bind (run row27686Orientation.signs 26 0x21303210217321303210217321303210217363722130321021737132213032102173213032102173213032102173213032102173))).map Grid.toRows)
private def box27686_1_gram576_run0 : Option (Grid 12) := box27686_1_gram576_run0Rows.map Grid.ofRows
private theorem box27686_1_gram576_run0_eq : (box27686_1_gram575_left.bind (run row27686Orientation.signs 26 0x21303210217321303210217321303210217363722130321021737132213032102173213032102173213032102173213032102173)) = box27686_1_gram576_run0 := by decide +kernel

private theorem box27686_1_gram576_run : box27686_1_gram575_left.bind (run row27686Orientation.signs 26 0x21303210217321303210217321303210217363722130321021737132213032102173213032102173213032102173213032102173) = box27686_1_gram576_run0 :=
  box27686_1_gram576_run0_eq

private def box27686_1_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram576_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram576_left : Option (Grid 12) := box27686_1_gram576_leftRows.map Grid.ofRows
private theorem box27686_1_gram576_left_eq : splitChild? row27686Orientation.signs box27686_1_gram576_run0 0 0 1 10 (132902723294452) false = box27686_1_gram576_left := by decide +kernel

private def box27686_1_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram576_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram576_right : Option (Grid 12) := box27686_1_gram576_rightRows.map Grid.ofRows
private theorem box27686_1_gram576_right_eq : splitChild? row27686Orientation.signs box27686_1_gram576_run0 0 0 1 10 (132902723294452) true = box27686_1_gram576_right := by decide +kernel

private def box27686_1_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram576_left.bind (run row27686Orientation.signs 13 0x61a587a3a62161a5a62161a5a62143a761a5a27375a1a471a371))).map Grid.toRows)
private def box27686_1_gram577_run0 : Option (Grid 12) := box27686_1_gram577_run0Rows.map Grid.ofRows
private theorem box27686_1_gram577_run0_eq : (box27686_1_gram576_left.bind (run row27686Orientation.signs 13 0x61a587a3a62161a5a62161a5a62143a761a5a27375a1a471a371)) = box27686_1_gram577_run0 := by decide +kernel

private theorem box27686_1_gram577_run : box27686_1_gram576_left.bind (run row27686Orientation.signs 13 0x61a587a3a62161a5a62161a5a62143a761a5a27375a1a471a371) = box27686_1_gram577_run0 :=
  box27686_1_gram577_run0_eq

private def box27686_1_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram577_run0 0 0 1 7 (-43361249909155) false).map Grid.toRows)
private def box27686_1_gram577_left : Option (Grid 12) := box27686_1_gram577_leftRows.map Grid.ofRows
private theorem box27686_1_gram577_left_eq : splitChild? row27686Orientation.signs box27686_1_gram577_run0 0 0 1 7 (-43361249909155) false = box27686_1_gram577_left := by decide +kernel

private def box27686_1_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram577_run0 0 0 1 7 (-43361249909155) true).map Grid.toRows)
private def box27686_1_gram577_right : Option (Grid 12) := box27686_1_gram577_rightRows.map Grid.ofRows
private theorem box27686_1_gram577_right_eq : splitChild? row27686Orientation.signs box27686_1_gram577_run0 0 0 1 7 (-43361249909155) true = box27686_1_gram577_right := by decide +kernel

private def box27686_1_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram577_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637575a3a3829671537182618621984084a7617587a375a382a38493a273807398539753a38287328261862197409540914061a595748573827387a154715371974150314031a62187a3a2735073914375a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_1_gram578_run0 : Option (Grid 12) := box27686_1_gram578_run0Rows.map Grid.ofRows
private theorem box27686_1_gram578_run0_eq : (box27686_1_gram577_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637575a3a3829671537182618621984084a7617587a375a382a38493a273807398539753a38287328261862197409540914061a595748573827387a154715371974150314031a62187a3a2735073914375a1a471a3715371437170317621)) = box27686_1_gram578_run0 := by decide +kernel

private def box27686_1_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram578_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6637575a3a3829671537182618621984084a7617587a375a382a38493a273))).map Grid.toRows)
private def box27686_1_gram578_run32 : Option (Grid 12) := box27686_1_gram578_run32Rows.map Grid.ofRows
private theorem box27686_1_gram578_run32_eq : (box27686_1_gram578_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6637575a3a3829671537182618621984084a7617587a375a382a38493a273)) = box27686_1_gram578_run32 := by decide +kernel

private theorem box27686_1_gram578_run : box27686_1_gram577_left.bind (run row27686Orientation.signs 51 0x63b996b8b39898b6637575a3a3829671537182618621984084a7617587a375a382a38493a273807398539753a38287328261862197409540914061a595748573827387a154715371974150314031a62187a3a2735073914375a1a471a3715371437170317621) = box27686_1_gram578_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b6637575a3a3829671537182618621984084a7617587a375a382a38493a273807398539753a38287328261862197409540914061a595748573827387a154715371974150314031a62187a3a2735073914375a1a471a3715371437170317621 box27686_1_gram578_run0_eq (box27686_1_gram578_run32_eq)

def box27686_1_gram578 : Tree 12 := .close 51 0x63b996b8b39898b6637575a3a3829671537182618621984084a7617587a375a382a38493a273807398539753a38287328261862197409540914061a595748573827387a154715371974150314031a62187a3a2735073914375a1a471a3715371437170317621
private theorem box27686_1_gram578_checked : box27686_1_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram577_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram578_run (by decide +kernel)

private def box27686_1_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram577_right.bind (run row27686Orientation.signs 27 0x63b8b3a8ba8686a5637585a375a38573a38253718261a62186217621a32173212130321061a5a2738273217387a175a1a671a3717621))).map Grid.toRows)
private def box27686_1_gram579_run0 : Option (Grid 12) := box27686_1_gram579_run0Rows.map Grid.ofRows
private theorem box27686_1_gram579_run0_eq : (box27686_1_gram577_right.bind (run row27686Orientation.signs 27 0x63b8b3a8ba8686a5637585a375a38573a38253718261a62186217621a32173212130321061a5a2738273217387a175a1a671a3717621)) = box27686_1_gram579_run0 := by decide +kernel

private theorem box27686_1_gram579_run : box27686_1_gram577_right.bind (run row27686Orientation.signs 27 0x63b8b3a8ba8686a5637585a375a38573a38253718261a62186217621a32173212130321061a5a2738273217387a175a1a671a3717621) = box27686_1_gram579_run0 :=
  box27686_1_gram579_run0_eq

def box27686_1_gram579 : Tree 12 := .close 27 0x63b8b3a8ba8686a5637585a375a38573a38253718261a62186217621a32173212130321061a5a2738273217387a175a1a671a3717621
private theorem box27686_1_gram579_checked : box27686_1_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram577_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram579_run (by decide +kernel)

def box27686_1_gram577 : Tree 12 := .split 13 0x61a587a3a62161a5a62161a5a62143a761a5a27375a1a471a371 1 7 (-43361249909155) box27686_1_gram578 box27686_1_gram579
private theorem box27686_1_gram577_checked : box27686_1_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram576_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram577_run box27686_1_gram577_left_eq box27686_1_gram577_right_eq box27686_1_gram578_checked box27686_1_gram579_checked

private def box27686_1_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram576_right.bind (run row27686Orientation.signs 32 0x61a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a38253718261a62161a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a382a621437587a375a3a273a382826161a5a621862161a58273a62161a587a3a27354a182a1a3713210))).map Grid.toRows)
private def box27686_1_gram580_run0 : Option (Grid 12) := box27686_1_gram580_run0Rows.map Grid.ofRows
private theorem box27686_1_gram580_run0_eq : (box27686_1_gram576_right.bind (run row27686Orientation.signs 32 0x61a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a38253718261a62161a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a382a621437587a375a3a273a382826161a5a621862161a58273a62161a587a3a27354a182a1a3713210)) = box27686_1_gram580_run0 := by decide +kernel

private def box27686_1_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram580_run0.bind (run row27686Orientation.signs 32 0x61a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a38253718261a62161a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a621))).map Grid.toRows)
private def box27686_1_gram580_run32 : Option (Grid 12) := box27686_1_gram580_run32Rows.map Grid.ofRows
private theorem box27686_1_gram580_run32_eq : (box27686_1_gram580_run0.bind (run row27686Orientation.signs 32 0x61a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a38253718261a62161a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a621)) = box27686_1_gram580_run32 := by decide +kernel

private def box27686_1_gram580_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram580_run32.bind (run row27686Orientation.signs 13 0x61a587a375a3a2738273a3828261a62161a587a3a2738273a382))).map Grid.toRows)
private def box27686_1_gram580_run64 : Option (Grid 12) := box27686_1_gram580_run64Rows.map Grid.ofRows
private theorem box27686_1_gram580_run64_eq : (box27686_1_gram580_run32.bind (run row27686Orientation.signs 13 0x61a587a375a3a2738273a3828261a62161a587a3a2738273a382)) = box27686_1_gram580_run64 := by decide +kernel

private theorem box27686_1_gram580_run : box27686_1_gram576_right.bind (run row27686Orientation.signs 77 0x61a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a38253718261a62161a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a382a621437587a375a3a273a382826161a5a621862161a58273a62161a587a3a27354a182a1a3713210) = box27686_1_gram580_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x61a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a38253718261a62161a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a382a621437587a375a3a273a382826161a5a621862161a58273a62161a587a3a27354a182a1a3713210 box27686_1_gram580_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x61a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a38253718261a62161a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a621 box27686_1_gram580_run32_eq (box27686_1_gram580_run64_eq))

private def box27686_1_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram580_run64 0 0 1 7 (-43361249909155) false).map Grid.toRows)
private def box27686_1_gram580_left : Option (Grid 12) := box27686_1_gram580_leftRows.map Grid.ofRows
private theorem box27686_1_gram580_left_eq : splitChild? row27686Orientation.signs box27686_1_gram580_run64 0 0 1 7 (-43361249909155) false = box27686_1_gram580_left := by decide +kernel

private def box27686_1_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram580_run64 0 0 1 7 (-43361249909155) true).map Grid.toRows)
private def box27686_1_gram580_right : Option (Grid 12) := box27686_1_gram580_rightRows.map Grid.ofRows
private theorem box27686_1_gram580_right_eq : splitChild? row27686Orientation.signs box27686_1_gram580_run64 0 0 1 7 (-43361249909155) true = box27686_1_gram580_right := by decide +kernel

private def box27686_1_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram580_left.bind (run row27686Orientation.signs 32 0x61747654649376537632547163b9b39843a798b661a5637575a39853a3828261a62186219640954061a5609495748573a2738273a382873264715471826150314031a621762160215021961043a761a5647587a375a3a273827352739143a382a47154715371437182616451a62176216021))).map Grid.toRows)
private def box27686_1_gram581_run0 : Option (Grid 12) := box27686_1_gram581_run0Rows.map Grid.ofRows
private theorem box27686_1_gram581_run0_eq : (box27686_1_gram580_left.bind (run row27686Orientation.signs 32 0x61747654649376537632547163b9b39843a798b661a5637575a39853a3828261a62186219640954061a5609495748573a2738273a382873264715471826150314031a621762160215021961043a761a5647587a375a3a273827352739143a382a47154715371437182616451a62176216021)) = box27686_1_gram581_run0 := by decide +kernel

private def box27686_1_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram581_run0.bind (run row27686Orientation.signs 25 0x61747654649376537632547163b9b39843a798b661a5637575a39853a3828261a62186219640954061a5609495748573a273))).map Grid.toRows)
private def box27686_1_gram581_run32 : Option (Grid 12) := box27686_1_gram581_run32Rows.map Grid.ofRows
private theorem box27686_1_gram581_run32_eq : (box27686_1_gram581_run0.bind (run row27686Orientation.signs 25 0x61747654649376537632547163b9b39843a798b661a5637575a39853a3828261a62186219640954061a5609495748573a273)) = box27686_1_gram581_run32 := by decide +kernel

private theorem box27686_1_gram581_run : box27686_1_gram580_left.bind (run row27686Orientation.signs 57 0x61747654649376537632547163b9b39843a798b661a5637575a39853a3828261a62186219640954061a5609495748573a2738273a382873264715471826150314031a621762160215021961043a761a5647587a375a3a273827352739143a382a47154715371437182616451a62176216021) = box27686_1_gram581_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x61747654649376537632547163b9b39843a798b661a5637575a39853a3828261a62186219640954061a5609495748573a2738273a382873264715471826150314031a621762160215021961043a761a5647587a375a3a273827352739143a382a47154715371437182616451a62176216021 box27686_1_gram581_run0_eq (box27686_1_gram581_run32_eq)

def box27686_1_gram581 : Tree 12 := .close 57 0x61747654649376537632547163b9b39843a798b661a5637575a39853a3828261a62186219640954061a5609495748573a2738273a382873264715471826150314031a621762160215021961043a761a5647587a375a3a273827352739143a382a47154715371437182616451a62176216021
private theorem box27686_1_gram581_checked : box27686_1_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram580_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram581_run (by decide +kernel)

private def box27686_1_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram580_right.bind (run row27686Orientation.signs 15 0x63b8b39898b68671964064756375617575a3647154715371645176216021))).map Grid.toRows)
private def box27686_1_gram582_run0 : Option (Grid 12) := box27686_1_gram582_run0Rows.map Grid.ofRows
private theorem box27686_1_gram582_run0_eq : (box27686_1_gram580_right.bind (run row27686Orientation.signs 15 0x63b8b39898b68671964064756375617575a3647154715371645176216021)) = box27686_1_gram582_run0 := by decide +kernel

private theorem box27686_1_gram582_run : box27686_1_gram580_right.bind (run row27686Orientation.signs 15 0x63b8b39898b68671964064756375617575a3647154715371645176216021) = box27686_1_gram582_run0 :=
  box27686_1_gram582_run0_eq

def box27686_1_gram582 : Tree 12 := .close 15 0x63b8b39898b68671964064756375617575a3647154715371645176216021
private theorem box27686_1_gram582_checked : box27686_1_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram580_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram582_run (by decide +kernel)

def box27686_1_gram580 : Tree 12 := .split 77 0x61a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a38253718261a62161a587a375a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a382a621437587a375a3a273a382826161a5a621862161a58273a62161a587a3a27354a182a1a3713210 1 7 (-43361249909155) box27686_1_gram581 box27686_1_gram582
private theorem box27686_1_gram580_checked : box27686_1_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram576_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram580_run box27686_1_gram580_left_eq box27686_1_gram580_right_eq box27686_1_gram581_checked box27686_1_gram582_checked

def box27686_1_gram576 : Tree 12 := .split 26 0x21303210217321303210217321303210217363722130321021737132213032102173213032102173213032102173213032102173 1 10 (132902723294452) box27686_1_gram577 box27686_1_gram580
theorem box27686_1_gram576_checked : box27686_1_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram575_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram576_run box27686_1_gram576_left_eq box27686_1_gram576_right_eq box27686_1_gram577_checked box27686_1_gram580_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
