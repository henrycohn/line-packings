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
private def box27686_10_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1096_right.bind (run row27686Orientation.signs 13 0x8271213032102130a27332102130709392738273327187317031))).map Grid.toRows)
private def box27686_10_gram1128_run0 : Option (Grid 12) := box27686_10_gram1128_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1128_run0_eq : (box27686_10_gram1096_right.bind (run row27686Orientation.signs 13 0x8271213032102130a27332102130709392738273327187317031)) = box27686_10_gram1128_run0 := by decide +kernel

private theorem box27686_10_gram1128_run : box27686_10_gram1096_right.bind (run row27686Orientation.signs 13 0x8271213032102130a27332102130709392738273327187317031) = box27686_10_gram1128_run0 :=
  box27686_10_gram1128_run0_eq

private def box27686_10_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1128_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram1128_left : Option (Grid 12) := box27686_10_gram1128_leftRows.map Grid.ofRows
private theorem box27686_10_gram1128_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1128_run0 0 0 1 10 (89047139133544) false = box27686_10_gram1128_left := by decide +kernel

private def box27686_10_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1128_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram1128_right : Option (Grid 12) := box27686_10_gram1128_rightRows.map Grid.ofRows
private theorem box27686_10_gram1128_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1128_run0 0 0 1 10 (89047139133544) true = box27686_10_gram1128_right := by decide +kernel

private def box27686_10_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1128_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a0877183b0838173807391439043a07287a1b78173817081a9714371a271827197419831973187317031a98098309174b783978371838173a073807387a1))).map Grid.toRows)
private def box27686_10_gram1129_run0 : Option (Grid 12) := box27686_10_gram1129_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1129_run0_eq : (box27686_10_gram1128_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a0877183b0838173807391439043a07287a1b78173817081a9714371a271827197419831973187317031a98098309174b783978371838173a073807387a1)) = box27686_10_gram1129_run0 := by decide +kernel

private def box27686_10_gram1129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1129_run0.bind (run row27686Orientation.signs 11 0x97b2b781b2818271973192a0a980b1802180b09882a7))).map Grid.toRows)
private def box27686_10_gram1129_run32 : Option (Grid 12) := box27686_10_gram1129_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1129_run32_eq : (box27686_10_gram1129_run0.bind (run row27686Orientation.signs 11 0x97b2b781b2818271973192a0a980b1802180b09882a7)) = box27686_10_gram1129_run32 := by decide +kernel

private theorem box27686_10_gram1129_run : box27686_10_gram1128_left.bind (run row27686Orientation.signs 43 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a0877183b0838173807391439043a07287a1b78173817081a9714371a271827197419831973187317031a98098309174b783978371838173a073807387a1) = box27686_10_gram1129_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a0877183b0838173807391439043a07287a1b78173817081a9714371a271827197419831973187317031a98098309174b783978371838173a073807387a1 box27686_10_gram1129_run0_eq (box27686_10_gram1129_run32_eq)

def box27686_10_gram1129 : Tree 12 := .close 43 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a0877183b0838173807391439043a07287a1b78173817081a9714371a271827197419831973187317031a98098309174b783978371838173a073807387a1
private theorem box27686_10_gram1129_checked : box27686_10_gram1129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1128_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1129_run (by decide +kernel)

private def box27686_10_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1128_right.bind (run row27686Orientation.signs 19 0xa051849084738073504387a14031983084a743a7807387a2a37275a154a182a1a471a371a271))).map Grid.toRows)
private def box27686_10_gram1130_run0 : Option (Grid 12) := box27686_10_gram1130_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1130_run0_eq : (box27686_10_gram1128_right.bind (run row27686Orientation.signs 19 0xa051849084738073504387a14031983084a743a7807387a2a37275a154a182a1a471a371a271)) = box27686_10_gram1130_run0 := by decide +kernel

private theorem box27686_10_gram1130_run : box27686_10_gram1128_right.bind (run row27686Orientation.signs 19 0xa051849084738073504387a14031983084a743a7807387a2a37275a154a182a1a471a371a271) = box27686_10_gram1130_run0 :=
  box27686_10_gram1130_run0_eq

private def box27686_10_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1130_run0 0 0 1 7 (-36099589911175) false).map Grid.toRows)
private def box27686_10_gram1130_left : Option (Grid 12) := box27686_10_gram1130_leftRows.map Grid.ofRows
private theorem box27686_10_gram1130_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1130_run0 0 0 1 7 (-36099589911175) false = box27686_10_gram1130_left := by decide +kernel

private def box27686_10_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1130_run0 0 0 1 7 (-36099589911175) true).map Grid.toRows)
private def box27686_10_gram1130_right : Option (Grid 12) := box27686_10_gram1130_rightRows.map Grid.ofRows
private theorem box27686_10_gram1130_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1130_run0 0 0 1 7 (-36099589911175) true = box27686_10_gram1130_right := by decide +kernel

private def box27686_10_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1130_left.bind (run row27686Orientation.signs 32 0x862086b960a996b782a7b785a68597538043b7927692a08296726072b56287a1b2815371a271827152717651435195418541973187315431923192a0a9802180a940984075a885a784a743a782a781a7b197a487a387a087a375b175a175b783918371837083827381738073914387a175a1b78198718571a4715471a27132719731873175317031))).map Grid.toRows)
private def box27686_10_gram1131_run0 : Option (Grid 12) := box27686_10_gram1131_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1131_run0_eq : (box27686_10_gram1130_left.bind (run row27686Orientation.signs 32 0x862086b960a996b782a7b785a68597538043b7927692a08296726072b56287a1b2815371a271827152717651435195418541973187315431923192a0a9802180a940984075a885a784a743a782a781a7b197a487a387a087a375b175a175b783918371837083827381738073914387a175a1b78198718571a4715471a27132719731873175317031)) = box27686_10_gram1131_run0 := by decide +kernel

private def box27686_10_gram1131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1131_run0.bind (run row27686Orientation.signs 32 0x862086b960a996b782a7b785a68597538043b7927692a08296726072b56287a1b2815371a271827152717651435195418541973187315431923192a0a9802180a940984075a885a7))).map Grid.toRows)
private def box27686_10_gram1131_run32 : Option (Grid 12) := box27686_10_gram1131_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1131_run32_eq : (box27686_10_gram1131_run0.bind (run row27686Orientation.signs 32 0x862086b960a996b782a7b785a68597538043b7927692a08296726072b56287a1b2815371a271827152717651435195418541973187315431923192a0a9802180a940984075a885a7)) = box27686_10_gram1131_run32 := by decide +kernel

private def box27686_10_gram1131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1131_run32.bind (run row27686Orientation.signs 4 0x862086b960a996b7))).map Grid.toRows)
private def box27686_10_gram1131_run64 : Option (Grid 12) := box27686_10_gram1131_run64Rows.map Grid.ofRows
private theorem box27686_10_gram1131_run64_eq : (box27686_10_gram1131_run32.bind (run row27686Orientation.signs 4 0x862086b960a996b7)) = box27686_10_gram1131_run64 := by decide +kernel

private theorem box27686_10_gram1131_run : box27686_10_gram1130_left.bind (run row27686Orientation.signs 68 0x862086b960a996b782a7b785a68597538043b7927692a08296726072b56287a1b2815371a271827152717651435195418541973187315431923192a0a9802180a940984075a885a784a743a782a781a7b197a487a387a087a375b175a175b783918371837083827381738073914387a175a1b78198718571a4715471a27132719731873175317031) = box27686_10_gram1131_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x862086b960a996b782a7b785a68597538043b7927692a08296726072b56287a1b2815371a271827152717651435195418541973187315431923192a0a9802180a940984075a885a784a743a782a781a7b197a487a387a087a375b175a175b783918371837083827381738073914387a175a1b78198718571a4715471a27132719731873175317031 box27686_10_gram1131_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x862086b960a996b782a7b785a68597538043b7927692a08296726072b56287a1b2815371a271827152717651435195418541973187315431923192a0a9802180a940984075a885a7 box27686_10_gram1131_run32_eq (box27686_10_gram1131_run64_eq))

def box27686_10_gram1131 : Tree 12 := .close 68 0x862086b960a996b782a7b785a68597538043b7927692a08296726072b56287a1b2815371a271827152717651435195418541973187315431923192a0a9802180a940984075a885a784a743a782a781a7b197a487a387a087a375b175a175b783918371837083827381738073914387a175a1b78198718571a4715471a27132719731873175317031
private theorem box27686_10_gram1131_checked : box27686_10_gram1131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1130_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1131_run (by decide +kernel)

private def box27686_10_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1130_right.bind (run row27686Orientation.signs 18 0x312032a721a7a271a3212130321032a721a7a271a3212130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_10_gram1132_run0 : Option (Grid 12) := box27686_10_gram1132_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1132_run0_eq : (box27686_10_gram1130_right.bind (run row27686Orientation.signs 18 0x312032a721a7a271a3212130321032a721a7a271a3212130321021a7a271213032a7a371)) = box27686_10_gram1132_run0 := by decide +kernel

private theorem box27686_10_gram1132_run : box27686_10_gram1130_right.bind (run row27686Orientation.signs 18 0x312032a721a7a271a3212130321032a721a7a271a3212130321021a7a271213032a7a371) = box27686_10_gram1132_run0 :=
  box27686_10_gram1132_run0_eq

def box27686_10_gram1132 : Tree 12 := .close 18 0x312032a721a7a271a3212130321032a721a7a271a3212130321021a7a271213032a7a371
private theorem box27686_10_gram1132_checked : box27686_10_gram1132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1130_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1132_run (by decide +kernel)

def box27686_10_gram1130 : Tree 12 := .split 19 0xa051849084738073504387a14031983084a743a7807387a2a37275a154a182a1a471a371a271 1 7 (-36099589911175) box27686_10_gram1131 box27686_10_gram1132
private theorem box27686_10_gram1130_checked : box27686_10_gram1130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1128_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1130_run box27686_10_gram1130_left_eq box27686_10_gram1130_right_eq box27686_10_gram1131_checked box27686_10_gram1132_checked

def box27686_10_gram1128 : Tree 12 := .split 13 0x8271213032102130a27332102130709392738273327187317031 1 10 (89047139133544) box27686_10_gram1129 box27686_10_gram1130
theorem box27686_10_gram1128_checked : box27686_10_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1096_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1128_run box27686_10_gram1128_left_eq box27686_10_gram1128_right_eq box27686_10_gram1129_checked box27686_10_gram1130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
