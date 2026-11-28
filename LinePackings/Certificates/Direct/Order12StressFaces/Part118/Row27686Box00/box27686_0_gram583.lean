module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram575_right.bind (run row27686Orientation.signs 9 0x217321303210217321303210217332102173))).map Grid.toRows)
private def box27686_0_gram583_run0 : Option (Grid 12) := box27686_0_gram583_run0Rows.map Grid.ofRows
private theorem box27686_0_gram583_run0_eq : (box27686_0_gram575_right.bind (run row27686Orientation.signs 9 0x217321303210217321303210217332102173)) = box27686_0_gram583_run0 := by decide +kernel

private theorem box27686_0_gram583_run : box27686_0_gram575_right.bind (run row27686Orientation.signs 9 0x217321303210217321303210217332102173) = box27686_0_gram583_run0 :=
  box27686_0_gram583_run0_eq

private def box27686_0_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram583_run0 0 0 1 7 (-37405218451169) false).map Grid.toRows)
private def box27686_0_gram583_left : Option (Grid 12) := box27686_0_gram583_leftRows.map Grid.ofRows
private theorem box27686_0_gram583_left_eq : splitChild? row27686Orientation.signs box27686_0_gram583_run0 0 0 1 7 (-37405218451169) false = box27686_0_gram583_left := by decide +kernel

private def box27686_0_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram583_run0 0 0 1 7 (-37405218451169) true).map Grid.toRows)
private def box27686_0_gram583_right : Option (Grid 12) := box27686_0_gram583_rightRows.map Grid.ofRows
private theorem box27686_0_gram583_right_eq : splitChild? row27686Orientation.signs box27686_0_gram583_run0 0 0 1 7 (-37405218451169) true = box27686_0_gram583_right := by decide +kernel

private def box27686_0_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram583_left.bind (run row27686Orientation.signs 4 0x9541547175a13210))).map Grid.toRows)
private def box27686_0_gram584_run0 : Option (Grid 12) := box27686_0_gram584_run0Rows.map Grid.ofRows
private theorem box27686_0_gram584_run0_eq : (box27686_0_gram583_left.bind (run row27686Orientation.signs 4 0x9541547175a13210)) = box27686_0_gram584_run0 := by decide +kernel

private theorem box27686_0_gram584_run : box27686_0_gram583_left.bind (run row27686Orientation.signs 4 0x9541547175a13210) = box27686_0_gram584_run0 :=
  box27686_0_gram584_run0_eq

private def box27686_0_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram584_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram584_left : Option (Grid 12) := box27686_0_gram584_leftRows.map Grid.ofRows
private theorem box27686_0_gram584_left_eq : splitChild? row27686Orientation.signs box27686_0_gram584_run0 0 0 1 10 (132586579960203) false = box27686_0_gram584_left := by decide +kernel

private def box27686_0_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram584_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram584_right : Option (Grid 12) := box27686_0_gram584_rightRows.map Grid.ofRows
private theorem box27686_0_gram584_right_eq : splitChild? row27686Orientation.signs box27686_0_gram584_run0 0 0 1 10 (132586579960203) true = box27686_0_gram584_right := by decide +kernel

private def box27686_0_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram584_left.bind (run row27686Orientation.signs 8 0x847154715371437587a175a154a1a471))).map Grid.toRows)
private def box27686_0_gram585_run0 : Option (Grid 12) := box27686_0_gram585_run0Rows.map Grid.ofRows
private theorem box27686_0_gram585_run0_eq : (box27686_0_gram584_left.bind (run row27686Orientation.signs 8 0x847154715371437587a175a154a1a471)) = box27686_0_gram585_run0 := by decide +kernel

private theorem box27686_0_gram585_run : box27686_0_gram584_left.bind (run row27686Orientation.signs 8 0x847154715371437587a175a154a1a471) = box27686_0_gram585_run0 :=
  box27686_0_gram585_run0_eq

private def box27686_0_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram585_run0 0 0 3 7 (45935119804611) false).map Grid.toRows)
private def box27686_0_gram585_left : Option (Grid 12) := box27686_0_gram585_leftRows.map Grid.ofRows
private theorem box27686_0_gram585_left_eq : splitChild? row27686Orientation.signs box27686_0_gram585_run0 0 0 3 7 (45935119804611) false = box27686_0_gram585_left := by decide +kernel

private def box27686_0_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram585_run0 0 0 3 7 (45935119804611) true).map Grid.toRows)
private def box27686_0_gram585_right : Option (Grid 12) := box27686_0_gram585_rightRows.map Grid.ofRows
private theorem box27686_0_gram585_right_eq : splitChild? row27686Orientation.signs box27686_0_gram585_run0 0 0 3 7 (45935119804611) true = box27686_0_gram585_right := by decide +kernel

private def box27686_0_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram585_left.bind (run row27686Orientation.signs 32 0x96b898b697839671867196b898b661a597839671a621984096b898b69783a27384329671867198402130321096b898b661a597838273807384327032967186714231a621762198402130321098b661a59783a27382738432967186714231a621762198402130321098b6a273827380738432703296712130321061a582734231a621862176212130321061a58493a273827321739731a621984091402130321061a58473a27321738073a65376536352703287a140312130321087a3527321739753954391436372a371537143717031))).map Grid.toRows)
private def box27686_0_gram586_run0 : Option (Grid 12) := box27686_0_gram586_run0Rows.map Grid.ofRows
private theorem box27686_0_gram586_run0_eq : (box27686_0_gram585_left.bind (run row27686Orientation.signs 32 0x96b898b697839671867196b898b661a597839671a621984096b898b69783a27384329671867198402130321096b898b661a597838273807384327032967186714231a621762198402130321098b661a59783a27382738432967186714231a621762198402130321098b6a273827380738432703296712130321061a582734231a621862176212130321061a58493a273827321739731a621984091402130321061a58473a27321738073a65376536352703287a140312130321087a3527321739753954391436372a371537143717031)) = box27686_0_gram586_run0 := by decide +kernel

private def box27686_0_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram586_run0.bind (run row27686Orientation.signs 32 0x96b898b697839671867196b898b661a597839671a621984096b898b69783a27384329671867198402130321096b898b661a597838273807384327032967186714231a621762198402130321098b661a59783a27382738432967186714231a621762198402130321098b6a273827380738432703296712130321061a582734231a621862176212130321061a58493a273))).map Grid.toRows)
private def box27686_0_gram586_run32 : Option (Grid 12) := box27686_0_gram586_run32Rows.map Grid.ofRows
private theorem box27686_0_gram586_run32_eq : (box27686_0_gram586_run0.bind (run row27686Orientation.signs 32 0x96b898b697839671867196b898b661a597839671a621984096b898b69783a27384329671867198402130321096b898b661a597838273807384327032967186714231a621762198402130321098b661a59783a27382738432967186714231a621762198402130321098b6a273827380738432703296712130321061a582734231a621862176212130321061a58493a273)) = box27686_0_gram586_run32 := by decide +kernel

private def box27686_0_gram586_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram586_run32.bind (run row27686Orientation.signs 32 0x96b898b697839671867196b898b661a597839671a621984096b898b69783a27384329671867198402130321096b898b661a597838273807384327032967186714231a621762198402130321098b661a5))).map Grid.toRows)
private def box27686_0_gram586_run64 : Option (Grid 12) := box27686_0_gram586_run64Rows.map Grid.ofRows
private theorem box27686_0_gram586_run64_eq : (box27686_0_gram586_run32.bind (run row27686Orientation.signs 32 0x96b898b697839671867196b898b661a597839671a621984096b898b69783a27384329671867198402130321096b898b661a597838273807384327032967186714231a621762198402130321098b661a5)) = box27686_0_gram586_run64 := by decide +kernel

private def box27686_0_gram586_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram586_run64.bind (run row27686Orientation.signs 8 0x96b898b697839671867196b898b661a5))).map Grid.toRows)
private def box27686_0_gram586_run96 : Option (Grid 12) := box27686_0_gram586_run96Rows.map Grid.ofRows
private theorem box27686_0_gram586_run96_eq : (box27686_0_gram586_run64.bind (run row27686Orientation.signs 8 0x96b898b697839671867196b898b661a5)) = box27686_0_gram586_run96 := by decide +kernel

private theorem box27686_0_gram586_run : box27686_0_gram585_left.bind (run row27686Orientation.signs 104 0x96b898b697839671867196b898b661a597839671a621984096b898b69783a27384329671867198402130321096b898b661a597838273807384327032967186714231a621762198402130321098b661a59783a27382738432967186714231a621762198402130321098b6a273827380738432703296712130321061a582734231a621862176212130321061a58493a273827321739731a621984091402130321061a58473a27321738073a65376536352703287a140312130321087a3527321739753954391436372a371537143717031) = box27686_0_gram586_run96 :=
  run_from_eq row27686Orientation.signs 32 72 0x96b898b697839671867196b898b661a597839671a621984096b898b69783a27384329671867198402130321096b898b661a597838273807384327032967186714231a621762198402130321098b661a59783a27382738432967186714231a621762198402130321098b6a273827380738432703296712130321061a582734231a621862176212130321061a58493a273827321739731a621984091402130321061a58473a27321738073a65376536352703287a140312130321087a3527321739753954391436372a371537143717031 box27686_0_gram586_run0_eq (run_from_eq row27686Orientation.signs 32 40 0x96b898b697839671867196b898b661a597839671a621984096b898b69783a27384329671867198402130321096b898b661a597838273807384327032967186714231a621762198402130321098b661a59783a27382738432967186714231a621762198402130321098b6a273827380738432703296712130321061a582734231a621862176212130321061a58493a273 box27686_0_gram586_run32_eq (run_from_eq row27686Orientation.signs 32 8 0x96b898b697839671867196b898b661a597839671a621984096b898b69783a27384329671867198402130321096b898b661a597838273807384327032967186714231a621762198402130321098b661a5 box27686_0_gram586_run64_eq (box27686_0_gram586_run96_eq)))

private def box27686_0_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram586_run96 0 0 1 7 (-49302888639799) false).map Grid.toRows)
private def box27686_0_gram586_left : Option (Grid 12) := box27686_0_gram586_leftRows.map Grid.ofRows
private theorem box27686_0_gram586_left_eq : splitChild? row27686Orientation.signs box27686_0_gram586_run96 0 0 1 7 (-49302888639799) false = box27686_0_gram586_left := by decide +kernel

private def box27686_0_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram586_run96 0 0 1 7 (-49302888639799) true).map Grid.toRows)
private def box27686_0_gram586_right : Option (Grid 12) := box27686_0_gram586_rightRows.map Grid.ofRows
private theorem box27686_0_gram586_right_eq : splitChild? row27686Orientation.signs box27686_0_gram586_run96 0 0 1 7 (-49302888639799) true = box27686_0_gram586_right := by decide +kernel

private def box27686_0_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram586_left.bind (run row27686Orientation.signs 15 0x7691768196719761973186b996b898b687a3914396718671a37143719741))).map Grid.toRows)
private def box27686_0_gram587_run0 : Option (Grid 12) := box27686_0_gram587_run0Rows.map Grid.ofRows
private theorem box27686_0_gram587_run0_eq : (box27686_0_gram586_left.bind (run row27686Orientation.signs 15 0x7691768196719761973186b996b898b687a3914396718671a37143719741)) = box27686_0_gram587_run0 := by decide +kernel

private theorem box27686_0_gram587_run : box27686_0_gram586_left.bind (run row27686Orientation.signs 15 0x7691768196719761973186b996b898b687a3914396718671a37143719741) = box27686_0_gram587_run0 :=
  box27686_0_gram587_run0_eq

def box27686_0_gram587 : Tree 12 := .close 15 0x7691768196719761973186b996b898b687a3914396718671a37143719741
private theorem box27686_0_gram587_checked : box27686_0_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram586_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram587_run (by decide +kernel)

private def box27686_0_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram586_right.bind (run row27686Orientation.signs 14 0x63212130321063b996b8b39898b661a52173a6719671867197317621))).map Grid.toRows)
private def box27686_0_gram588_run0 : Option (Grid 12) := box27686_0_gram588_run0Rows.map Grid.ofRows
private theorem box27686_0_gram588_run0_eq : (box27686_0_gram586_right.bind (run row27686Orientation.signs 14 0x63212130321063b996b8b39898b661a52173a6719671867197317621)) = box27686_0_gram588_run0 := by decide +kernel

private theorem box27686_0_gram588_run : box27686_0_gram586_right.bind (run row27686Orientation.signs 14 0x63212130321063b996b8b39898b661a52173a6719671867197317621) = box27686_0_gram588_run0 :=
  box27686_0_gram588_run0_eq

def box27686_0_gram588 : Tree 12 := .close 14 0x63212130321063b996b8b39898b661a52173a6719671867197317621
private theorem box27686_0_gram588_checked : box27686_0_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram586_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram588_run (by decide +kernel)

def box27686_0_gram586 : Tree 12 := .split 104 0x96b898b697839671867196b898b661a597839671a621984096b898b69783a27384329671867198402130321096b898b661a597838273807384327032967186714231a621762198402130321098b661a59783a27382738432967186714231a621762198402130321098b6a273827380738432703296712130321061a582734231a621862176212130321061a58493a273827321739731a621984091402130321061a58473a27321738073a65376536352703287a140312130321087a3527321739753954391436372a371537143717031 1 7 (-49302888639799) box27686_0_gram587 box27686_0_gram588
private theorem box27686_0_gram586_checked : box27686_0_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram585_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram586_run box27686_0_gram586_left_eq box27686_0_gram586_right_eq box27686_0_gram587_checked box27686_0_gram588_checked

private def box27686_0_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram585_right.bind (run row27686Orientation.signs 16 0x63723210527376536372213032107653637240312130321087a32173a3714371))).map Grid.toRows)
private def box27686_0_gram589_run0 : Option (Grid 12) := box27686_0_gram589_run0Rows.map Grid.ofRows
private theorem box27686_0_gram589_run0_eq : (box27686_0_gram585_right.bind (run row27686Orientation.signs 16 0x63723210527376536372213032107653637240312130321087a32173a3714371)) = box27686_0_gram589_run0 := by decide +kernel

private theorem box27686_0_gram589_run : box27686_0_gram585_right.bind (run row27686Orientation.signs 16 0x63723210527376536372213032107653637240312130321087a32173a3714371) = box27686_0_gram589_run0 :=
  box27686_0_gram589_run0_eq

private def box27686_0_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram589_run0 0 0 1 7 (-49302888639799) false).map Grid.toRows)
private def box27686_0_gram589_left : Option (Grid 12) := box27686_0_gram589_leftRows.map Grid.ofRows
private theorem box27686_0_gram589_left_eq : splitChild? row27686Orientation.signs box27686_0_gram589_run0 0 0 1 7 (-49302888639799) false = box27686_0_gram589_left := by decide +kernel

private def box27686_0_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram589_run0 0 0 1 7 (-49302888639799) true).map Grid.toRows)
private def box27686_0_gram589_right : Option (Grid 12) := box27686_0_gram589_rightRows.map Grid.ofRows
private theorem box27686_0_gram589_right_eq : splitChild? row27686Orientation.signs box27686_0_gram589_run0 0 0 1 7 (-49302888639799) true = box27686_0_gram589_right := by decide +kernel

private def box27686_0_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram589_left.bind (run row27686Orientation.signs 32 0x7691967197617621914096b861a5a6218621984061a5a2738273817321738073a65376536352847153719741403184a084909810321084a787a352732173a07380739143a07287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_0_gram590_run0 : Option (Grid 12) := box27686_0_gram590_run0Rows.map Grid.ofRows
private theorem box27686_0_gram590_run0_eq : (box27686_0_gram589_left.bind (run row27686Orientation.signs 32 0x7691967197617621914096b861a5a6218621984061a5a2738273817321738073a65376536352847153719741403184a084909810321084a787a352732173a07380739143a07287a175a1a471a371537143717031)) = box27686_0_gram590_run0 := by decide +kernel

private def box27686_0_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram590_run0.bind (run row27686Orientation.signs 10 0x7691967197617621914096b861a5a62186219840))).map Grid.toRows)
private def box27686_0_gram590_run32 : Option (Grid 12) := box27686_0_gram590_run32Rows.map Grid.ofRows
private theorem box27686_0_gram590_run32_eq : (box27686_0_gram590_run0.bind (run row27686Orientation.signs 10 0x7691967197617621914096b861a5a62186219840)) = box27686_0_gram590_run32 := by decide +kernel

private theorem box27686_0_gram590_run : box27686_0_gram589_left.bind (run row27686Orientation.signs 42 0x7691967197617621914096b861a5a6218621984061a5a2738273817321738073a65376536352847153719741403184a084909810321084a787a352732173a07380739143a07287a175a1a471a371537143717031) = box27686_0_gram590_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x7691967197617621914096b861a5a6218621984061a5a2738273817321738073a65376536352847153719741403184a084909810321084a787a352732173a07380739143a07287a175a1a471a371537143717031 box27686_0_gram590_run0_eq (box27686_0_gram590_run32_eq)

def box27686_0_gram590 : Tree 12 := .close 42 0x7691967197617621914096b861a5a6218621984061a5a2738273817321738073a65376536352847153719741403184a084909810321084a787a352732173a07380739143a07287a175a1a471a371537143717031
private theorem box27686_0_gram590_checked : box27686_0_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram589_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram590_run (by decide +kernel)

private def box27686_0_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram589_right.bind (run row27686Orientation.signs 27 0x819798b696718671762196b886a561a597838573817387a198719731a6212130321061a587a3a2732173a65391436352a37153714371))).map Grid.toRows)
private def box27686_0_gram591_run0 : Option (Grid 12) := box27686_0_gram591_run0Rows.map Grid.ofRows
private theorem box27686_0_gram591_run0_eq : (box27686_0_gram589_right.bind (run row27686Orientation.signs 27 0x819798b696718671762196b886a561a597838573817387a198719731a6212130321061a587a3a2732173a65391436352a37153714371)) = box27686_0_gram591_run0 := by decide +kernel

private theorem box27686_0_gram591_run : box27686_0_gram589_right.bind (run row27686Orientation.signs 27 0x819798b696718671762196b886a561a597838573817387a198719731a6212130321061a587a3a2732173a65391436352a37153714371) = box27686_0_gram591_run0 :=
  box27686_0_gram591_run0_eq

def box27686_0_gram591 : Tree 12 := .close 27 0x819798b696718671762196b886a561a597838573817387a198719731a6212130321061a587a3a2732173a65391436352a37153714371
private theorem box27686_0_gram591_checked : box27686_0_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram589_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram591_run (by decide +kernel)

def box27686_0_gram589 : Tree 12 := .split 16 0x63723210527376536372213032107653637240312130321087a32173a3714371 1 7 (-49302888639799) box27686_0_gram590 box27686_0_gram591
private theorem box27686_0_gram589_checked : box27686_0_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram585_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram589_run box27686_0_gram589_left_eq box27686_0_gram589_right_eq box27686_0_gram590_checked box27686_0_gram591_checked

def box27686_0_gram585 : Tree 12 := .split 8 0x847154715371437587a175a154a1a471 3 7 (45935119804611) box27686_0_gram586 box27686_0_gram589
private theorem box27686_0_gram585_checked : box27686_0_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram584_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram585_run box27686_0_gram585_left_eq box27686_0_gram585_right_eq box27686_0_gram586_checked box27686_0_gram589_checked

private def box27686_0_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram584_right.bind (run row27686Orientation.signs 7 0x637254715371437587a175a1a471))).map Grid.toRows)
private def box27686_0_gram592_run0 : Option (Grid 12) := box27686_0_gram592_run0Rows.map Grid.ofRows
private theorem box27686_0_gram592_run0_eq : (box27686_0_gram584_right.bind (run row27686Orientation.signs 7 0x637254715371437587a175a1a471)) = box27686_0_gram592_run0 := by decide +kernel

private theorem box27686_0_gram592_run : box27686_0_gram584_right.bind (run row27686Orientation.signs 7 0x637254715371437587a175a1a471) = box27686_0_gram592_run0 :=
  box27686_0_gram592_run0_eq

private def box27686_0_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram592_run0 0 0 3 7 (45935119804611) false).map Grid.toRows)
private def box27686_0_gram592_left : Option (Grid 12) := box27686_0_gram592_leftRows.map Grid.ofRows
private theorem box27686_0_gram592_left_eq : splitChild? row27686Orientation.signs box27686_0_gram592_run0 0 0 3 7 (45935119804611) false = box27686_0_gram592_left := by decide +kernel

private def box27686_0_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram592_run0 0 0 3 7 (45935119804611) true).map Grid.toRows)
private def box27686_0_gram592_right : Option (Grid 12) := box27686_0_gram592_rightRows.map Grid.ofRows
private theorem box27686_0_gram592_right_eq : splitChild? row27686Orientation.signs box27686_0_gram592_run0 0 0 3 7 (45935119804611) true = box27686_0_gram592_right := by decide +kernel

private def box27686_0_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram592_left.bind (run row27686Orientation.signs 30 0x61a56451a62186212130321061a5a2738273a6212130321061a52173a62191402130321061a5a273217340312130321043a787a321739143a3714371))).map Grid.toRows)
private def box27686_0_gram593_run0 : Option (Grid 12) := box27686_0_gram593_run0Rows.map Grid.ofRows
private theorem box27686_0_gram593_run0_eq : (box27686_0_gram592_left.bind (run row27686Orientation.signs 30 0x61a56451a62186212130321061a5a2738273a6212130321061a52173a62191402130321061a5a273217340312130321043a787a321739143a3714371)) = box27686_0_gram593_run0 := by decide +kernel

private theorem box27686_0_gram593_run : box27686_0_gram592_left.bind (run row27686Orientation.signs 30 0x61a56451a62186212130321061a5a2738273a6212130321061a52173a62191402130321061a5a273217340312130321043a787a321739143a3714371) = box27686_0_gram593_run0 :=
  box27686_0_gram593_run0_eq

private def box27686_0_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram593_run0 0 0 1 7 (-49302888639799) false).map Grid.toRows)
private def box27686_0_gram593_left : Option (Grid 12) := box27686_0_gram593_leftRows.map Grid.ofRows
private theorem box27686_0_gram593_left_eq : splitChild? row27686Orientation.signs box27686_0_gram593_run0 0 0 1 7 (-49302888639799) false = box27686_0_gram593_left := by decide +kernel

private def box27686_0_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram593_run0 0 0 1 7 (-49302888639799) true).map Grid.toRows)
private def box27686_0_gram593_right : Option (Grid 12) := box27686_0_gram593_rightRows.map Grid.ofRows
private theorem box27686_0_gram593_right_eq : splitChild? row27686Orientation.signs box27686_0_gram593_run0 0 0 1 7 (-49302888639799) true = box27686_0_gram593_right := by decide +kernel

private def box27686_0_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram593_left.bind (run row27686Orientation.signs 32 0x76537691967197619741973176317621914063b9b39898b661a575a390a3a693a9832173a0739143a3829871967186716371537182619741403186217621a940321043a798b6a97487a3a2732173a0739143a0729671a471a37143719741973170317621))).map Grid.toRows)
private def box27686_0_gram594_run0 : Option (Grid 12) := box27686_0_gram594_run0Rows.map Grid.ofRows
private theorem box27686_0_gram594_run0_eq : (box27686_0_gram593_left.bind (run row27686Orientation.signs 32 0x76537691967197619741973176317621914063b9b39898b661a575a390a3a693a9832173a0739143a3829871967186716371537182619741403186217621a940321043a798b6a97487a3a2732173a0739143a0729671a471a37143719741973170317621)) = box27686_0_gram594_run0 := by decide +kernel

private def box27686_0_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram594_run0.bind (run row27686Orientation.signs 18 0x76537691967197619741973176317621914063b9b39898b661a575a390a3a693a9832173))).map Grid.toRows)
private def box27686_0_gram594_run32 : Option (Grid 12) := box27686_0_gram594_run32Rows.map Grid.ofRows
private theorem box27686_0_gram594_run32_eq : (box27686_0_gram594_run0.bind (run row27686Orientation.signs 18 0x76537691967197619741973176317621914063b9b39898b661a575a390a3a693a9832173)) = box27686_0_gram594_run32 := by decide +kernel

private theorem box27686_0_gram594_run : box27686_0_gram593_left.bind (run row27686Orientation.signs 50 0x76537691967197619741973176317621914063b9b39898b661a575a390a3a693a9832173a0739143a3829871967186716371537182619741403186217621a940321043a798b6a97487a3a2732173a0739143a0729671a471a37143719741973170317621) = box27686_0_gram594_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x76537691967197619741973176317621914063b9b39898b661a575a390a3a693a9832173a0739143a3829871967186716371537182619741403186217621a940321043a798b6a97487a3a2732173a0739143a0729671a471a37143719741973170317621 box27686_0_gram594_run0_eq (box27686_0_gram594_run32_eq)

def box27686_0_gram594 : Tree 12 := .close 50 0x76537691967197619741973176317621914063b9b39898b661a575a390a3a693a9832173a0739143a3829871967186716371537182619741403186217621a940321043a798b6a97487a3a2732173a0739143a0729671a471a37143719741973170317621
private theorem box27686_0_gram594_checked : box27686_0_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram593_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram594_run (by decide +kernel)

private def box27686_0_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram593_right.bind (run row27686Orientation.signs 24 0x3265639452a364939671647163715371762121303210617575a3a27352732173975395439143a3715371437197317621))).map Grid.toRows)
private def box27686_0_gram595_run0 : Option (Grid 12) := box27686_0_gram595_run0Rows.map Grid.ofRows
private theorem box27686_0_gram595_run0_eq : (box27686_0_gram593_right.bind (run row27686Orientation.signs 24 0x3265639452a364939671647163715371762121303210617575a3a27352732173975395439143a3715371437197317621)) = box27686_0_gram595_run0 := by decide +kernel

private theorem box27686_0_gram595_run : box27686_0_gram593_right.bind (run row27686Orientation.signs 24 0x3265639452a364939671647163715371762121303210617575a3a27352732173975395439143a3715371437197317621) = box27686_0_gram595_run0 :=
  box27686_0_gram595_run0_eq

def box27686_0_gram595 : Tree 12 := .close 24 0x3265639452a364939671647163715371762121303210617575a3a27352732173975395439143a3715371437197317621
private theorem box27686_0_gram595_checked : box27686_0_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram593_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram595_run (by decide +kernel)

def box27686_0_gram593 : Tree 12 := .split 30 0x61a56451a62186212130321061a5a2738273a6212130321061a52173a62191402130321061a5a273217340312130321043a787a321739143a3714371 1 7 (-49302888639799) box27686_0_gram594 box27686_0_gram595
private theorem box27686_0_gram593_checked : box27686_0_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram592_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram593_run box27686_0_gram593_left_eq box27686_0_gram593_right_eq box27686_0_gram594_checked box27686_0_gram595_checked

private def box27686_0_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram592_right.bind (run row27686Orientation.signs 20 0x61a5a6212130321061a5a621914061a5a273a6537653635240312130321043a752732173a3714371))).map Grid.toRows)
private def box27686_0_gram596_run0 : Option (Grid 12) := box27686_0_gram596_run0Rows.map Grid.ofRows
private theorem box27686_0_gram596_run0_eq : (box27686_0_gram592_right.bind (run row27686Orientation.signs 20 0x61a5a6212130321061a5a621914061a5a273a6537653635240312130321043a752732173a3714371)) = box27686_0_gram596_run0 := by decide +kernel

private theorem box27686_0_gram596_run : box27686_0_gram592_right.bind (run row27686Orientation.signs 20 0x61a5a6212130321061a5a621914061a5a273a6537653635240312130321043a752732173a3714371) = box27686_0_gram596_run0 :=
  box27686_0_gram596_run0_eq

private def box27686_0_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram596_run0 0 0 1 7 (-49302888639799) false).map Grid.toRows)
private def box27686_0_gram596_left : Option (Grid 12) := box27686_0_gram596_leftRows.map Grid.ofRows
private theorem box27686_0_gram596_left_eq : splitChild? row27686Orientation.signs box27686_0_gram596_run0 0 0 1 7 (-49302888639799) false = box27686_0_gram596_left := by decide +kernel

private def box27686_0_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram596_run0 0 0 1 7 (-49302888639799) true).map Grid.toRows)
private def box27686_0_gram596_right : Option (Grid 12) := box27686_0_gram596_rightRows.map Grid.ofRows
private theorem box27686_0_gram596_right_eq : splitChild? row27686Orientation.signs box27686_0_gram596_run0 0 0 1 7 (-49302888639799) true = box27686_0_gram596_right := by decide +kernel

private def box27686_0_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram596_left.bind (run row27686Orientation.signs 32 0x719661a59765917497a395a375a3a693a983a173a3826371826186b998b69671974197318621762132a0a9409840914061a58493a27382732173807391439043987197314031a621321084a743a787a3a2732173a0739143a072a471a371537143717031))).map Grid.toRows)
private def box27686_0_gram597_run0 : Option (Grid 12) := box27686_0_gram597_run0Rows.map Grid.ofRows
private theorem box27686_0_gram597_run0_eq : (box27686_0_gram596_left.bind (run row27686Orientation.signs 32 0x719661a59765917497a395a375a3a693a983a173a3826371826186b998b69671974197318621762132a0a9409840914061a58493a27382732173807391439043987197314031a621321084a743a787a3a2732173a0739143a072a471a371537143717031)) = box27686_0_gram597_run0 := by decide +kernel

private def box27686_0_gram597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram597_run0.bind (run row27686Orientation.signs 18 0x719661a59765917497a395a375a3a693a983a173a3826371826186b998b6967197419731))).map Grid.toRows)
private def box27686_0_gram597_run32 : Option (Grid 12) := box27686_0_gram597_run32Rows.map Grid.ofRows
private theorem box27686_0_gram597_run32_eq : (box27686_0_gram597_run0.bind (run row27686Orientation.signs 18 0x719661a59765917497a395a375a3a693a983a173a3826371826186b998b6967197419731)) = box27686_0_gram597_run32 := by decide +kernel

private theorem box27686_0_gram597_run : box27686_0_gram596_left.bind (run row27686Orientation.signs 50 0x719661a59765917497a395a375a3a693a983a173a3826371826186b998b69671974197318621762132a0a9409840914061a58493a27382732173807391439043987197314031a621321084a743a787a3a2732173a0739143a072a471a371537143717031) = box27686_0_gram597_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x719661a59765917497a395a375a3a693a983a173a3826371826186b998b69671974197318621762132a0a9409840914061a58493a27382732173807391439043987197314031a621321084a743a787a3a2732173a0739143a072a471a371537143717031 box27686_0_gram597_run0_eq (box27686_0_gram597_run32_eq)

def box27686_0_gram597 : Tree 12 := .close 50 0x719661a59765917497a395a375a3a693a983a173a3826371826186b998b69671974197318621762132a0a9409840914061a58493a27382732173807391439043987197314031a621321084a743a787a3a2732173a0739143a072a471a371537143717031
private theorem box27686_0_gram597_checked : box27686_0_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram596_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram597_run (by decide +kernel)

private def box27686_0_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram596_right.bind (run row27686Orientation.signs 32 0x52a3a2735263a3828261321086b963b9b39898b66175a273827398539543967186718571547153719731762121303210617587a32173914375a1a37143717621))).map Grid.toRows)
private def box27686_0_gram598_run0 : Option (Grid 12) := box27686_0_gram598_run0Rows.map Grid.ofRows
private theorem box27686_0_gram598_run0_eq : (box27686_0_gram596_right.bind (run row27686Orientation.signs 32 0x52a3a2735263a3828261321086b963b9b39898b66175a273827398539543967186718571547153719731762121303210617587a32173914375a1a37143717621)) = box27686_0_gram598_run0 := by decide +kernel

private theorem box27686_0_gram598_run : box27686_0_gram596_right.bind (run row27686Orientation.signs 32 0x52a3a2735263a3828261321086b963b9b39898b66175a273827398539543967186718571547153719731762121303210617587a32173914375a1a37143717621) = box27686_0_gram598_run0 :=
  box27686_0_gram598_run0_eq

def box27686_0_gram598 : Tree 12 := .close 32 0x52a3a2735263a3828261321086b963b9b39898b66175a273827398539543967186718571547153719731762121303210617587a32173914375a1a37143717621
private theorem box27686_0_gram598_checked : box27686_0_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram596_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram598_run (by decide +kernel)

def box27686_0_gram596 : Tree 12 := .split 20 0x61a5a6212130321061a5a621914061a5a273a6537653635240312130321043a752732173a3714371 1 7 (-49302888639799) box27686_0_gram597 box27686_0_gram598
private theorem box27686_0_gram596_checked : box27686_0_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram592_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram596_run box27686_0_gram596_left_eq box27686_0_gram596_right_eq box27686_0_gram597_checked box27686_0_gram598_checked

def box27686_0_gram592 : Tree 12 := .split 7 0x637254715371437587a175a1a471 3 7 (45935119804611) box27686_0_gram593 box27686_0_gram596
private theorem box27686_0_gram592_checked : box27686_0_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram584_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram592_run box27686_0_gram592_left_eq box27686_0_gram592_right_eq box27686_0_gram593_checked box27686_0_gram596_checked

def box27686_0_gram584 : Tree 12 := .split 4 0x9541547175a13210 1 10 (132586579960203) box27686_0_gram585 box27686_0_gram592
private theorem box27686_0_gram584_checked : box27686_0_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram583_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram584_run box27686_0_gram584_left_eq box27686_0_gram584_right_eq box27686_0_gram585_checked box27686_0_gram592_checked

private def box27686_0_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram583_right.bind (run row27686Orientation.signs 32 0xa1646493a6539643a382a13253718271436182616431649063b8b39843a798b66375617587a375a390a3a273a073a382a3729632643286715371827182616021a940984084a76375617587a375a392a380a3a273a07380a2a382a372873253718271826142314031a940321043a7617587a375a3a273a073a382a3726471537182718261403176212130321043a7617587a375a3a273a382a37253718271826161a587a375a3a2738273a672a372703286715371876176212130321061a575a3a273a672a372537176212130321061a587a3a62161a5a974a273a62197409230213063203210a2732173213032102173a07275a1a471a3714371703121303210))).map Grid.toRows)
private def box27686_0_gram599_run0 : Option (Grid 12) := box27686_0_gram599_run0Rows.map Grid.ofRows
private theorem box27686_0_gram599_run0_eq : (box27686_0_gram583_right.bind (run row27686Orientation.signs 32 0xa1646493a6539643a382a13253718271436182616431649063b8b39843a798b66375617587a375a390a3a273a073a382a3729632643286715371827182616021a940984084a76375617587a375a392a380a3a273a07380a2a382a372873253718271826142314031a940321043a7617587a375a3a273a073a382a3726471537182718261403176212130321043a7617587a375a3a273a382a37253718271826161a587a375a3a2738273a672a372703286715371876176212130321061a575a3a273a672a372537176212130321061a587a3a62161a5a974a273a62197409230213063203210a2732173213032102173a07275a1a471a3714371703121303210)) = box27686_0_gram599_run0 := by decide +kernel

private def box27686_0_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram599_run0.bind (run row27686Orientation.signs 32 0xa1646493a6539643a382a13253718271436182616431649063b8b39843a798b66375617587a375a390a3a273a073a382a3729632643286715371827182616021a940984084a76375617587a375a392a380a3a273a07380a2a382a372873253718271826142314031a940321043a7617587a375a3a273a073a382a3726471537182718261403176212130321043a7617587a375a3a273a382a37253718271826161a587a375a3a2738273a672a372703286715371876176212130321061a575a3))).map Grid.toRows)
private def box27686_0_gram599_run32 : Option (Grid 12) := box27686_0_gram599_run32Rows.map Grid.ofRows
private theorem box27686_0_gram599_run32_eq : (box27686_0_gram599_run0.bind (run row27686Orientation.signs 32 0xa1646493a6539643a382a13253718271436182616431649063b8b39843a798b66375617587a375a390a3a273a073a382a3729632643286715371827182616021a940984084a76375617587a375a392a380a3a273a07380a2a382a372873253718271826142314031a940321043a7617587a375a3a273a073a382a3726471537182718261403176212130321043a7617587a375a3a273a382a37253718271826161a587a375a3a2738273a672a372703286715371876176212130321061a575a3)) = box27686_0_gram599_run32 := by decide +kernel

private def box27686_0_gram599_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram599_run32.bind (run row27686Orientation.signs 32 0xa1646493a6539643a382a13253718271436182616431649063b8b39843a798b66375617587a375a390a3a273a073a382a3729632643286715371827182616021a940984084a76375617587a375a392a380a3a273a07380a2a382a372873253718271826142314031a940321043a7617587a375a3a273a073a382a37264715371))).map Grid.toRows)
private def box27686_0_gram599_run64 : Option (Grid 12) := box27686_0_gram599_run64Rows.map Grid.ofRows
private theorem box27686_0_gram599_run64_eq : (box27686_0_gram599_run32.bind (run row27686Orientation.signs 32 0xa1646493a6539643a382a13253718271436182616431649063b8b39843a798b66375617587a375a390a3a273a073a382a3729632643286715371827182616021a940984084a76375617587a375a392a380a3a273a07380a2a382a372873253718271826142314031a940321043a7617587a375a3a273a073a382a37264715371)) = box27686_0_gram599_run64 := by decide +kernel

private def box27686_0_gram599_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram599_run64.bind (run row27686Orientation.signs 32 0xa1646493a6539643a382a13253718271436182616431649063b8b39843a798b66375617587a375a390a3a273a073a382a3729632643286715371827182616021))).map Grid.toRows)
private def box27686_0_gram599_run96 : Option (Grid 12) := box27686_0_gram599_run96Rows.map Grid.ofRows
private theorem box27686_0_gram599_run96_eq : (box27686_0_gram599_run64.bind (run row27686Orientation.signs 32 0xa1646493a6539643a382a13253718271436182616431649063b8b39843a798b66375617587a375a390a3a273a073a382a3729632643286715371827182616021)) = box27686_0_gram599_run96 := by decide +kernel

private theorem box27686_0_gram599_run : box27686_0_gram583_right.bind (run row27686Orientation.signs 128 0xa1646493a6539643a382a13253718271436182616431649063b8b39843a798b66375617587a375a390a3a273a073a382a3729632643286715371827182616021a940984084a76375617587a375a392a380a3a273a07380a2a382a372873253718271826142314031a940321043a7617587a375a3a273a073a382a3726471537182718261403176212130321043a7617587a375a3a273a382a37253718271826161a587a375a3a2738273a672a372703286715371876176212130321061a575a3a273a672a372537176212130321061a587a3a62161a5a974a273a62197409230213063203210a2732173213032102173a07275a1a471a3714371703121303210) = box27686_0_gram599_run96 :=
  run_from_eq row27686Orientation.signs 32 96 0xa1646493a6539643a382a13253718271436182616431649063b8b39843a798b66375617587a375a390a3a273a073a382a3729632643286715371827182616021a940984084a76375617587a375a392a380a3a273a07380a2a382a372873253718271826142314031a940321043a7617587a375a3a273a073a382a3726471537182718261403176212130321043a7617587a375a3a273a382a37253718271826161a587a375a3a2738273a672a372703286715371876176212130321061a575a3a273a672a372537176212130321061a587a3a62161a5a974a273a62197409230213063203210a2732173213032102173a07275a1a471a3714371703121303210 box27686_0_gram599_run0_eq (run_from_eq row27686Orientation.signs 32 64 0xa1646493a6539643a382a13253718271436182616431649063b8b39843a798b66375617587a375a390a3a273a073a382a3729632643286715371827182616021a940984084a76375617587a375a392a380a3a273a07380a2a382a372873253718271826142314031a940321043a7617587a375a3a273a073a382a3726471537182718261403176212130321043a7617587a375a3a273a382a37253718271826161a587a375a3a2738273a672a372703286715371876176212130321061a575a3 box27686_0_gram599_run32_eq (run_from_eq row27686Orientation.signs 32 32 0xa1646493a6539643a382a13253718271436182616431649063b8b39843a798b66375617587a375a390a3a273a073a382a3729632643286715371827182616021a940984084a76375617587a375a392a380a3a273a07380a2a382a372873253718271826142314031a940321043a7617587a375a3a273a073a382a37264715371 box27686_0_gram599_run64_eq (box27686_0_gram599_run96_eq)))

def box27686_0_gram599 : Tree 12 := .close 128 0xa1646493a6539643a382a13253718271436182616431649063b8b39843a798b66375617587a375a390a3a273a073a382a3729632643286715371827182616021a940984084a76375617587a375a392a380a3a273a07380a2a382a372873253718271826142314031a940321043a7617587a375a3a273a073a382a3726471537182718261403176212130321043a7617587a375a3a273a382a37253718271826161a587a375a3a2738273a672a372703286715371876176212130321061a575a3a273a672a372537176212130321061a587a3a62161a5a974a273a62197409230213063203210a2732173213032102173a07275a1a471a3714371703121303210
private theorem box27686_0_gram599_checked : box27686_0_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram583_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram599_run (by decide +kernel)

def box27686_0_gram583 : Tree 12 := .split 9 0x217321303210217321303210217332102173 1 7 (-37405218451169) box27686_0_gram584 box27686_0_gram599
theorem box27686_0_gram583_checked : box27686_0_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram575_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram583_run box27686_0_gram583_left_eq box27686_0_gram583_right_eq box27686_0_gram584_checked box27686_0_gram599_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
