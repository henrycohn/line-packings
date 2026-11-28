module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1156_right.bind (run row27686Orientation.signs 13 0x21308273321021303210a273213032102173a371327187317031))).map Grid.toRows)
private def box27686_11_gram1190_run0 : Option (Grid 12) := box27686_11_gram1190_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1190_run0_eq : (box27686_11_gram1156_right.bind (run row27686Orientation.signs 13 0x21308273321021303210a273213032102173a371327187317031)) = box27686_11_gram1190_run0 := by decide +kernel

private theorem box27686_11_gram1190_run : box27686_11_gram1156_right.bind (run row27686Orientation.signs 13 0x21308273321021303210a273213032102173a371327187317031) = box27686_11_gram1190_run0 :=
  box27686_11_gram1190_run0_eq

private def box27686_11_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1190_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram1190_left : Option (Grid 12) := box27686_11_gram1190_leftRows.map Grid.ofRows
private theorem box27686_11_gram1190_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1190_run0 0 0 1 10 (89453929917238) false = box27686_11_gram1190_left := by decide +kernel

private def box27686_11_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1190_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram1190_right : Option (Grid 12) := box27686_11_gram1190_rightRows.map Grid.ofRows
private theorem box27686_11_gram1190_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1190_run0 0 0 1 10 (89453929917238) true = box27686_11_gram1190_right := by decide +kernel

private def box27686_11_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1190_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a721a7b197a187a087b7837183b083807391439043b07287a1b7817381a08170814371a2718271a0719741983197318731703198309174b783978371838173807387a1))).map Grid.toRows)
private def box27686_11_gram1191_run0 : Option (Grid 12) := box27686_11_gram1191_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1191_run0_eq : (box27686_11_gram1190_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a721a7b197a187a087b7837183b083807391439043b07287a1b7817381a08170814371a2718271a0719741983197318731703198309174b783978371838173807387a1)) = box27686_11_gram1191_run0 := by decide +kernel

private def box27686_11_gram1191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1191_run0.bind (run row27686Orientation.signs 14 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a721a7))).map Grid.toRows)
private def box27686_11_gram1191_run32 : Option (Grid 12) := box27686_11_gram1191_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1191_run32_eq : (box27686_11_gram1191_run0.bind (run row27686Orientation.signs 14 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a721a7)) = box27686_11_gram1191_run32 := by decide +kernel

private theorem box27686_11_gram1191_run : box27686_11_gram1190_left.bind (run row27686Orientation.signs 46 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a721a7b197a187a087b7837183b083807391439043b07287a1b7817381a08170814371a2718271a0719741983197318731703198309174b783978371838173807387a1) = box27686_11_gram1191_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a721a7b197a187a087b7837183b083807391439043b07287a1b7817381a08170814371a2718271a0719741983197318731703198309174b783978371838173807387a1 box27686_11_gram1191_run0_eq (box27686_11_gram1191_run32_eq)

def box27686_11_gram1191 : Tree 12 := .close 46 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a721a7b197a187a087b7837183b083807391439043b07287a1b7817381a08170814371a2718271a0719741983197318731703198309174b783978371838173807387a1
private theorem box27686_11_gram1191_checked : box27686_11_gram1191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1190_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1191_run (by decide +kernel)

private def box27686_11_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1190_right.bind (run row27686Orientation.signs 17 0x849084a7807387a170514031983043a78073504387a2a37275a154a182a1a471a271))).map Grid.toRows)
private def box27686_11_gram1192_run0 : Option (Grid 12) := box27686_11_gram1192_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1192_run0_eq : (box27686_11_gram1190_right.bind (run row27686Orientation.signs 17 0x849084a7807387a170514031983043a78073504387a2a37275a154a182a1a471a271)) = box27686_11_gram1192_run0 := by decide +kernel

private theorem box27686_11_gram1192_run : box27686_11_gram1190_right.bind (run row27686Orientation.signs 17 0x849084a7807387a170514031983043a78073504387a2a37275a154a182a1a471a271) = box27686_11_gram1192_run0 :=
  box27686_11_gram1192_run0_eq

private def box27686_11_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1192_run0 0 0 1 7 (-36407312969656) false).map Grid.toRows)
private def box27686_11_gram1192_left : Option (Grid 12) := box27686_11_gram1192_leftRows.map Grid.ofRows
private theorem box27686_11_gram1192_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1192_run0 0 0 1 7 (-36407312969656) false = box27686_11_gram1192_left := by decide +kernel

private def box27686_11_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1192_run0 0 0 1 7 (-36407312969656) true).map Grid.toRows)
private def box27686_11_gram1192_right : Option (Grid 12) := box27686_11_gram1192_rightRows.map Grid.ofRows
private theorem box27686_11_gram1192_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1192_run0 0 0 1 7 (-36407312969656) true = box27686_11_gram1192_right := by decide +kernel

private def box27686_11_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1192_left.bind (run row27686Orientation.signs 32 0x71a881a771a5a185a1758593958371839853954387a15371435195415431984075a885a784a743a781a7a487a387a375a1758073904387a175a18571a47154714371873175317031))).map Grid.toRows)
private def box27686_11_gram1193_run0 : Option (Grid 12) := box27686_11_gram1193_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1193_run0_eq : (box27686_11_gram1192_left.bind (run row27686Orientation.signs 32 0x71a881a771a5a185a1758593958371839853954387a15371435195415431984075a885a784a743a781a7a487a387a375a1758073904387a175a18571a47154714371873175317031)) = box27686_11_gram1193_run0 := by decide +kernel

private def box27686_11_gram1193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1193_run0.bind (run row27686Orientation.signs 4 0x71a881a771a5a185))).map Grid.toRows)
private def box27686_11_gram1193_run32 : Option (Grid 12) := box27686_11_gram1193_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1193_run32_eq : (box27686_11_gram1193_run0.bind (run row27686Orientation.signs 4 0x71a881a771a5a185)) = box27686_11_gram1193_run32 := by decide +kernel

private theorem box27686_11_gram1193_run : box27686_11_gram1192_left.bind (run row27686Orientation.signs 36 0x71a881a771a5a185a1758593958371839853954387a15371435195415431984075a885a784a743a781a7a487a387a375a1758073904387a175a18571a47154714371873175317031) = box27686_11_gram1193_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x71a881a771a5a185a1758593958371839853954387a15371435195415431984075a885a784a743a781a7a487a387a375a1758073904387a175a18571a47154714371873175317031 box27686_11_gram1193_run0_eq (box27686_11_gram1193_run32_eq)

def box27686_11_gram1193 : Tree 12 := .close 36 0x71a881a771a5a185a1758593958371839853954387a15371435195415431984075a885a784a743a781a7a487a387a375a1758073904387a175a18571a47154714371873175317031
private theorem box27686_11_gram1193_checked : box27686_11_gram1193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1192_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1193_run (by decide +kernel)

private def box27686_11_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1192_right.bind (run row27686Orientation.signs 32 0x2186617582a38673a3726352a271527152317621a3217321632121306320321032a721a761a5a271a621a32121306120321032a721a7a271a3212130321021a7a271213032a7607275a17081a371))).map Grid.toRows)
private def box27686_11_gram1194_run0 : Option (Grid 12) := box27686_11_gram1194_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1194_run0_eq : (box27686_11_gram1192_right.bind (run row27686Orientation.signs 32 0x2186617582a38673a3726352a271527152317621a3217321632121306320321032a721a761a5a271a621a32121306120321032a721a7a271a3212130321021a7a271213032a7607275a17081a371)) = box27686_11_gram1194_run0 := by decide +kernel

private def box27686_11_gram1194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1194_run0.bind (run row27686Orientation.signs 7 0x2186617582a38673a3726352a271))).map Grid.toRows)
private def box27686_11_gram1194_run32 : Option (Grid 12) := box27686_11_gram1194_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1194_run32_eq : (box27686_11_gram1194_run0.bind (run row27686Orientation.signs 7 0x2186617582a38673a3726352a271)) = box27686_11_gram1194_run32 := by decide +kernel

private theorem box27686_11_gram1194_run : box27686_11_gram1192_right.bind (run row27686Orientation.signs 39 0x2186617582a38673a3726352a271527152317621a3217321632121306320321032a721a761a5a271a621a32121306120321032a721a7a271a3212130321021a7a271213032a7607275a17081a371) = box27686_11_gram1194_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x2186617582a38673a3726352a271527152317621a3217321632121306320321032a721a761a5a271a621a32121306120321032a721a7a271a3212130321021a7a271213032a7607275a17081a371 box27686_11_gram1194_run0_eq (box27686_11_gram1194_run32_eq)

def box27686_11_gram1194 : Tree 12 := .close 39 0x2186617582a38673a3726352a271527152317621a3217321632121306320321032a721a761a5a271a621a32121306120321032a721a7a271a3212130321021a7a271213032a7607275a17081a371
private theorem box27686_11_gram1194_checked : box27686_11_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1192_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1194_run (by decide +kernel)

def box27686_11_gram1192 : Tree 12 := .split 17 0x849084a7807387a170514031983043a78073504387a2a37275a154a182a1a471a271 1 7 (-36407312969656) box27686_11_gram1193 box27686_11_gram1194
private theorem box27686_11_gram1192_checked : box27686_11_gram1192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1190_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1192_run box27686_11_gram1192_left_eq box27686_11_gram1192_right_eq box27686_11_gram1193_checked box27686_11_gram1194_checked

def box27686_11_gram1190 : Tree 12 := .split 13 0x21308273321021303210a273213032102173a371327187317031 1 10 (89453929917238) box27686_11_gram1191 box27686_11_gram1192
theorem box27686_11_gram1190_checked : box27686_11_gram1190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1156_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1190_run box27686_11_gram1190_left_eq box27686_11_gram1190_right_eq box27686_11_gram1191_checked box27686_11_gram1192_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
