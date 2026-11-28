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
private def box27686_11_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1083_right.bind (run row27686Orientation.signs 2 0x61a575a1))).map Grid.toRows)
private def box27686_11_gram1103_run0 : Option (Grid 12) := box27686_11_gram1103_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1103_run0_eq : (box27686_11_gram1083_right.bind (run row27686Orientation.signs 2 0x61a575a1)) = box27686_11_gram1103_run0 := by decide +kernel

private theorem box27686_11_gram1103_run : box27686_11_gram1083_right.bind (run row27686Orientation.signs 2 0x61a575a1) = box27686_11_gram1103_run0 :=
  box27686_11_gram1103_run0_eq

private def box27686_11_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1103_run0 0 0 3 7 (97934230229851) false).map Grid.toRows)
private def box27686_11_gram1103_left : Option (Grid 12) := box27686_11_gram1103_leftRows.map Grid.ofRows
private theorem box27686_11_gram1103_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1103_run0 0 0 3 7 (97934230229851) false = box27686_11_gram1103_left := by decide +kernel

private def box27686_11_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1103_run0 0 0 3 7 (97934230229851) true).map Grid.toRows)
private def box27686_11_gram1103_right : Option (Grid 12) := box27686_11_gram1103_rightRows.map Grid.ofRows
private theorem box27686_11_gram1103_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1103_run0 0 0 3 7 (97934230229851) true = box27686_11_gram1103_right := by decide +kernel

private def box27686_11_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1103_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_11_gram1104_run0 : Option (Grid 12) := box27686_11_gram1104_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1104_run0_eq : (box27686_11_gram1103_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_11_gram1104_run0 := by decide +kernel

private theorem box27686_11_gram1104_run : box27686_11_gram1103_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_11_gram1104_run0 :=
  box27686_11_gram1104_run0_eq

private def box27686_11_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1104_run0 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram1104_left : Option (Grid 12) := box27686_11_gram1104_leftRows.map Grid.ofRows
private theorem box27686_11_gram1104_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1104_run0 0 0 1 7 (-54488759318378) false = box27686_11_gram1104_left := by decide +kernel

private def box27686_11_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1104_run0 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram1104_right : Option (Grid 12) := box27686_11_gram1104_rightRows.map Grid.ofRows
private theorem box27686_11_gram1104_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1104_run0 0 0 1 7 (-54488759318378) true = box27686_11_gram1104_right := by decide +kernel

private def box27686_11_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1104_left.bind (run row27686Orientation.signs 21 0xa273a372a273213095715031327053717051974195415031403132a79143504375a1a371537143717031))).map Grid.toRows)
private def box27686_11_gram1105_run0 : Option (Grid 12) := box27686_11_gram1105_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1105_run0_eq : (box27686_11_gram1104_left.bind (run row27686Orientation.signs 21 0xa273a372a273213095715031327053717051974195415031403132a79143504375a1a371537143717031)) = box27686_11_gram1105_run0 := by decide +kernel

private theorem box27686_11_gram1105_run : box27686_11_gram1104_left.bind (run row27686Orientation.signs 21 0xa273a372a273213095715031327053717051974195415031403132a79143504375a1a371537143717031) = box27686_11_gram1105_run0 :=
  box27686_11_gram1105_run0_eq

private def box27686_11_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1105_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram1105_left : Option (Grid 12) := box27686_11_gram1105_leftRows.map Grid.ofRows
private theorem box27686_11_gram1105_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1105_run0 0 0 1 10 (147729214248674) false = box27686_11_gram1105_left := by decide +kernel

private def box27686_11_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1105_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram1105_right : Option (Grid 12) := box27686_11_gram1105_rightRows.map Grid.ofRows
private theorem box27686_11_gram1105_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1105_run0 0 0 1 10 (147729214248674) true = box27686_11_gram1105_right := by decide +kernel

private def box27686_11_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1105_left.bind (run row27686Orientation.signs 32 0x409898b686a5967585738073984370a287a1a6719571a05187415031762184a0974061a5849381938073954391435471537154314031a62198a0a94043a761a587a380a375a1a471a371a271a051a621))).map Grid.toRows)
private def box27686_11_gram1106_run0 : Option (Grid 12) := box27686_11_gram1106_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1106_run0_eq : (box27686_11_gram1105_left.bind (run row27686Orientation.signs 32 0x409898b686a5967585738073984370a287a1a6719571a05187415031762184a0974061a5849381938073954391435471537154314031a62198a0a94043a761a587a380a375a1a471a371a271a051a621)) = box27686_11_gram1106_run0 := by decide +kernel

private def box27686_11_gram1106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1106_run0.bind (run row27686Orientation.signs 8 0x409898b686a5967585738073984370a2))).map Grid.toRows)
private def box27686_11_gram1106_run32 : Option (Grid 12) := box27686_11_gram1106_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1106_run32_eq : (box27686_11_gram1106_run0.bind (run row27686Orientation.signs 8 0x409898b686a5967585738073984370a2)) = box27686_11_gram1106_run32 := by decide +kernel

private theorem box27686_11_gram1106_run : box27686_11_gram1105_left.bind (run row27686Orientation.signs 40 0x409898b686a5967585738073984370a287a1a6719571a05187415031762184a0974061a5849381938073954391435471537154314031a62198a0a94043a761a587a380a375a1a471a371a271a051a621) = box27686_11_gram1106_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b686a5967585738073984370a287a1a6719571a05187415031762184a0974061a5849381938073954391435471537154314031a62198a0a94043a761a587a380a375a1a471a371a271a051a621 box27686_11_gram1106_run0_eq (box27686_11_gram1106_run32_eq)

def box27686_11_gram1106 : Tree 12 := .close 40 0x409898b686a5967585738073984370a287a1a6719571a05187415031762184a0974061a5849381938073954391435471537154314031a62198a0a94043a761a587a380a375a1a471a371a271a051a621
private theorem box27686_11_gram1106_checked : box27686_11_gram1106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1105_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1106_run (by decide +kernel)

private def box27686_11_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1105_right.bind (run row27686Orientation.signs 11 0x724142312130321021744231213042a732a7a471a371))).map Grid.toRows)
private def box27686_11_gram1107_run0 : Option (Grid 12) := box27686_11_gram1107_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1107_run0_eq : (box27686_11_gram1105_right.bind (run row27686Orientation.signs 11 0x724142312130321021744231213042a732a7a471a371)) = box27686_11_gram1107_run0 := by decide +kernel

private theorem box27686_11_gram1107_run : box27686_11_gram1105_right.bind (run row27686Orientation.signs 11 0x724142312130321021744231213042a732a7a471a371) = box27686_11_gram1107_run0 :=
  box27686_11_gram1107_run0_eq

def box27686_11_gram1107 : Tree 12 := .close 11 0x724142312130321021744231213042a732a7a471a371
private theorem box27686_11_gram1107_checked : box27686_11_gram1107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1105_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1107_run (by decide +kernel)

def box27686_11_gram1105 : Tree 12 := .split 21 0xa273a372a273213095715031327053717051974195415031403132a79143504375a1a371537143717031 1 10 (147729214248674) box27686_11_gram1106 box27686_11_gram1107
private theorem box27686_11_gram1105_checked : box27686_11_gram1105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1104_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1105_run box27686_11_gram1105_left_eq box27686_11_gram1105_right_eq box27686_11_gram1106_checked box27686_11_gram1107_checked

private def box27686_11_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1104_right.bind (run row27686Orientation.signs 15 0x312021a7a273a372321021a7a273a372a2713270213032a7a273a3717031))).map Grid.toRows)
private def box27686_11_gram1108_run0 : Option (Grid 12) := box27686_11_gram1108_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1108_run0_eq : (box27686_11_gram1104_right.bind (run row27686Orientation.signs 15 0x312021a7a273a372321021a7a273a372a2713270213032a7a273a3717031)) = box27686_11_gram1108_run0 := by decide +kernel

private theorem box27686_11_gram1108_run : box27686_11_gram1104_right.bind (run row27686Orientation.signs 15 0x312021a7a273a372321021a7a273a372a2713270213032a7a273a3717031) = box27686_11_gram1108_run0 :=
  box27686_11_gram1108_run0_eq

def box27686_11_gram1108 : Tree 12 := .close 15 0x312021a7a273a372321021a7a273a372a2713270213032a7a273a3717031
private theorem box27686_11_gram1108_checked : box27686_11_gram1108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1104_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1108_run (by decide +kernel)

def box27686_11_gram1104 : Tree 12 := .split 2 0x32707031 1 7 (-54488759318378) box27686_11_gram1105 box27686_11_gram1108
private theorem box27686_11_gram1104_checked : box27686_11_gram1104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1103_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1104_run box27686_11_gram1104_left_eq box27686_11_gram1104_right_eq box27686_11_gram1105_checked box27686_11_gram1108_checked

private def box27686_11_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1103_right.bind (run row27686Orientation.signs 11 0x60212130321021303210a051213032a7a2735073a371))).map Grid.toRows)
private def box27686_11_gram1109_run0 : Option (Grid 12) := box27686_11_gram1109_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1109_run0_eq : (box27686_11_gram1103_right.bind (run row27686Orientation.signs 11 0x60212130321021303210a051213032a7a2735073a371)) = box27686_11_gram1109_run0 := by decide +kernel

private theorem box27686_11_gram1109_run : box27686_11_gram1103_right.bind (run row27686Orientation.signs 11 0x60212130321021303210a051213032a7a2735073a371) = box27686_11_gram1109_run0 :=
  box27686_11_gram1109_run0_eq

private def box27686_11_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1109_run0 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram1109_left : Option (Grid 12) := box27686_11_gram1109_leftRows.map Grid.ofRows
private theorem box27686_11_gram1109_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1109_run0 0 0 1 7 (-54488759318378) false = box27686_11_gram1109_left := by decide +kernel

private def box27686_11_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1109_run0 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram1109_right : Option (Grid 12) := box27686_11_gram1109_rightRows.map Grid.ofRows
private theorem box27686_11_gram1109_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1109_run0 0 0 1 7 (-54488759318378) true = box27686_11_gram1109_right := by decide +kernel

private def box27686_11_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1109_left.bind (run row27686Orientation.signs 32 0xa382a372a2718271876182612130321086b982a732a79675617521744271a3517621984097409540213042a761a587a3849397537653a3726352957154715371a271a451954154315231423150314031a62198a084a03270a9402130632084a732a787a35273a07380739143607275a1a471a37153714371a271705175317031))).map Grid.toRows)
private def box27686_11_gram1110_run0 : Option (Grid 12) := box27686_11_gram1110_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1110_run0_eq : (box27686_11_gram1109_left.bind (run row27686Orientation.signs 32 0xa382a372a2718271876182612130321086b982a732a79675617521744271a3517621984097409540213042a761a587a3849397537653a3726352957154715371a271a451954154315231423150314031a62198a084a03270a9402130632084a732a787a35273a07380739143607275a1a471a37153714371a271705175317031)) = box27686_11_gram1110_run0 := by decide +kernel

private def box27686_11_gram1110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1110_run0.bind (run row27686Orientation.signs 32 0xa382a372a2718271876182612130321086b982a732a79675617521744271a3517621984097409540213042a761a587a3849397537653a3726352957154715371))).map Grid.toRows)
private def box27686_11_gram1110_run32 : Option (Grid 12) := box27686_11_gram1110_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1110_run32_eq : (box27686_11_gram1110_run0.bind (run row27686Orientation.signs 32 0xa382a372a2718271876182612130321086b982a732a79675617521744271a3517621984097409540213042a761a587a3849397537653a3726352957154715371)) = box27686_11_gram1110_run32 := by decide +kernel

private theorem box27686_11_gram1110_run : box27686_11_gram1109_left.bind (run row27686Orientation.signs 64 0xa382a372a2718271876182612130321086b982a732a79675617521744271a3517621984097409540213042a761a587a3849397537653a3726352957154715371a271a451954154315231423150314031a62198a084a03270a9402130632084a732a787a35273a07380739143607275a1a471a37153714371a271705175317031) = box27686_11_gram1110_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xa382a372a2718271876182612130321086b982a732a79675617521744271a3517621984097409540213042a761a587a3849397537653a3726352957154715371a271a451954154315231423150314031a62198a084a03270a9402130632084a732a787a35273a07380739143607275a1a471a37153714371a271705175317031 box27686_11_gram1110_run0_eq (box27686_11_gram1110_run32_eq)

def box27686_11_gram1110 : Tree 12 := .close 64 0xa382a372a2718271876182612130321086b982a732a79675617521744271a3517621984097409540213042a761a587a3849397537653a3726352957154715371a271a451954154315231423150314031a62198a084a03270a9402130632084a732a787a35273a07380739143607275a1a471a37153714371a271705175317031
private theorem box27686_11_gram1110_checked : box27686_11_gram1110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1109_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1110_run (by decide +kernel)

private def box27686_11_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1109_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a271324142312130321042a732a721a7a471a3714371a271))).map Grid.toRows)
private def box27686_11_gram1111_run0 : Option (Grid 12) := box27686_11_gram1111_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1111_run0_eq : (box27686_11_gram1109_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a271324142312130321042a732a721a7a471a3714371a271)) = box27686_11_gram1111_run0 := by decide +kernel

private theorem box27686_11_gram1111_run : box27686_11_gram1109_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a271324142312130321042a732a721a7a471a3714371a271) = box27686_11_gram1111_run0 :=
  box27686_11_gram1111_run0_eq

def box27686_11_gram1111 : Tree 12 := .close 15 0x21a7a273a372a271324142312130321042a732a721a7a471a3714371a271
private theorem box27686_11_gram1111_checked : box27686_11_gram1111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1109_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1111_run (by decide +kernel)

def box27686_11_gram1109 : Tree 12 := .split 11 0x60212130321021303210a051213032a7a2735073a371 1 7 (-54488759318378) box27686_11_gram1110 box27686_11_gram1111
private theorem box27686_11_gram1109_checked : box27686_11_gram1109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1103_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1109_run box27686_11_gram1109_left_eq box27686_11_gram1109_right_eq box27686_11_gram1110_checked box27686_11_gram1111_checked

def box27686_11_gram1103 : Tree 12 := .split 2 0x61a575a1 3 7 (97934230229851) box27686_11_gram1104 box27686_11_gram1109
theorem box27686_11_gram1103_checked : box27686_11_gram1103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1083_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1103_run box27686_11_gram1103_left_eq box27686_11_gram1103_right_eq box27686_11_gram1104_checked box27686_11_gram1109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
