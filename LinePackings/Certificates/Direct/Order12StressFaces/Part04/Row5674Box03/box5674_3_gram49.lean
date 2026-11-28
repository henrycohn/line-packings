module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box03.Bounds

/-! # Gram checks for row 5674 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram1_right.bind (run row5674Orientation.signs 1 0x8194))).map Grid.toRows)
private def box5674_3_gram49_run0 : Option (Grid 12) := box5674_3_gram49_run0Rows.map Grid.ofRows
private theorem box5674_3_gram49_run0_eq : (box5674_3_gram1_right.bind (run row5674Orientation.signs 1 0x8194)) = box5674_3_gram49_run0 := by decide +kernel

private theorem box5674_3_gram49_run : box5674_3_gram1_right.bind (run row5674Orientation.signs 1 0x8194) = box5674_3_gram49_run0 :=
  box5674_3_gram49_run0_eq

private def box5674_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram49_run0 0 0 3 9 (-101074513436798) false).map Grid.toRows)
private def box5674_3_gram49_left : Option (Grid 12) := box5674_3_gram49_leftRows.map Grid.ofRows
private theorem box5674_3_gram49_left_eq : splitChild? row5674Orientation.signs box5674_3_gram49_run0 0 0 3 9 (-101074513436798) false = box5674_3_gram49_left := by decide +kernel

private def box5674_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram49_run0 0 0 3 9 (-101074513436798) true).map Grid.toRows)
private def box5674_3_gram49_right : Option (Grid 12) := box5674_3_gram49_rightRows.map Grid.ofRows
private theorem box5674_3_gram49_right_eq : splitChild? row5674Orientation.signs box5674_3_gram49_run0 0 0 3 9 (-101074513436798) true = box5674_3_gram49_right := by decide +kernel

private def box5674_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram49_left.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b49632969321213032103296b2936492b9329132429193214290213032103296906340919031932121303210329691329321213032103296932121303210329693212130329693219132))).map Grid.toRows)
private def box5674_3_gram50_run0 : Option (Grid 12) := box5674_3_gram50_run0Rows.map Grid.ofRows
private theorem box5674_3_gram50_run0_eq : (box5674_3_gram49_left.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b49632969321213032103296b2936492b9329132429193214290213032103296906340919031932121303210329691329321213032103296932121303210329693212130329693219132)) = box5674_3_gram50_run0 := by decide +kernel

private def box5674_3_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram50_run0.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b49632969321213032103296b2936492b93291324291932142902130321032969063409190319321213032103296913293212130321032969321))).map Grid.toRows)
private def box5674_3_gram50_run8 : Option (Grid 12) := box5674_3_gram50_run8Rows.map Grid.ofRows
private theorem box5674_3_gram50_run8_eq : (box5674_3_gram50_run0.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b49632969321213032103296b2936492b93291324291932142902130321032969063409190319321213032103296913293212130321032969321)) = box5674_3_gram50_run8 := by decide +kernel

private def box5674_3_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram50_run8.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b49632969321213032103296b2936492b932913242919321429021303210329690634091903193212130))).map Grid.toRows)
private def box5674_3_gram50_run16 : Option (Grid 12) := box5674_3_gram50_run16Rows.map Grid.ofRows
private theorem box5674_3_gram50_run16_eq : (box5674_3_gram50_run8.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b49632969321213032103296b2936492b932913242919321429021303210329690634091903193212130)) = box5674_3_gram50_run16 := by decide +kernel

private def box5674_3_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram50_run16.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b49632969321213032103296b2936492b9329132429193214290))).map Grid.toRows)
private def box5674_3_gram50_run24 : Option (Grid 12) := box5674_3_gram50_run24Rows.map Grid.ofRows
private theorem box5674_3_gram50_run24_eq : (box5674_3_gram50_run16.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b49632969321213032103296b2936492b9329132429193214290)) = box5674_3_gram50_run24 := by decide +kernel

private def box5674_3_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram50_run24.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b4963296932121303210))).map Grid.toRows)
private def box5674_3_gram50_run32 : Option (Grid 12) := box5674_3_gram50_run32Rows.map Grid.ofRows
private theorem box5674_3_gram50_run32_eq : (box5674_3_gram50_run24.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b4963296932121303210)) = box5674_3_gram50_run32 := by decide +kernel

private def box5674_3_gram50_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram50_run32.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132))).map Grid.toRows)
private def box5674_3_gram50_run40 : Option (Grid 12) := box5674_3_gram50_run40Rows.map Grid.ofRows
private theorem box5674_3_gram50_run40_eq : (box5674_3_gram50_run32.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132)) = box5674_3_gram50_run40 := by decide +kernel

private def box5674_3_gram50_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram50_run40.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b2919321213032103296))).map Grid.toRows)
private def box5674_3_gram50_run48 : Option (Grid 12) := box5674_3_gram50_run48Rows.map Grid.ofRows
private theorem box5674_3_gram50_run48_eq : (box5674_3_gram50_run40.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b2919321213032103296)) = box5674_3_gram50_run48 := by decide +kernel

private def box5674_3_gram50_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram50_run48.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296))).map Grid.toRows)
private def box5674_3_gram50_run56 : Option (Grid 12) := box5674_3_gram50_run56Rows.map Grid.ofRows
private theorem box5674_3_gram50_run56_eq : (box5674_3_gram50_run48.bind (run row5674Orientation.signs 8 0xb4963296b1946492b162b9329132b29142919321213032103296)) = box5674_3_gram50_run56 := by decide +kernel

private def box5674_3_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram50_run56.bind (run row5674Orientation.signs 5 0xb4963296b1946492b162))).map Grid.toRows)
private def box5674_3_gram50_run64 : Option (Grid 12) := box5674_3_gram50_run64Rows.map Grid.ofRows
private theorem box5674_3_gram50_run64_eq : (box5674_3_gram50_run56.bind (run row5674Orientation.signs 5 0xb4963296b1946492b162)) = box5674_3_gram50_run64 := by decide +kernel

private theorem box5674_3_gram50_run : box5674_3_gram49_left.bind (run row5674Orientation.signs 69 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b49632969321213032103296b2936492b9329132429193214290213032103296906340919031932121303210329691329321213032103296932121303210329693212130329693219132) = box5674_3_gram50_run64 :=
  run_from_eq row5674Orientation.signs 8 61 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b49632969321213032103296b2936492b9329132429193214290213032103296906340919031932121303210329691329321213032103296932121303210329693212130329693219132 box5674_3_gram50_run0_eq (run_from_eq row5674Orientation.signs 8 53 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b49632969321213032103296b2936492b93291324291932142902130321032969063409190319321213032103296913293212130321032969321 box5674_3_gram50_run8_eq (run_from_eq row5674Orientation.signs 8 45 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b49632969321213032103296b2936492b932913242919321429021303210329690634091903193212130 box5674_3_gram50_run16_eq (run_from_eq row5674Orientation.signs 8 37 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b49632969321213032103296b2936492b9329132429193214290 box5674_3_gram50_run24_eq (run_from_eq row5674Orientation.signs 8 29 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b4963296932121303210 box5674_3_gram50_run32_eq (run_from_eq row5674Orientation.signs 8 21 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132 box5674_3_gram50_run40_eq (run_from_eq row5674Orientation.signs 8 13 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b2919321213032103296 box5674_3_gram50_run48_eq (run_from_eq row5674Orientation.signs 8 5 0xb4963296b1946492b162b9329132b29142919321213032103296 box5674_3_gram50_run56_eq (box5674_3_gram50_run64_eq))))))))

private def box5674_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram50_run64 0 0 7 9 (-158156286363845) false).map Grid.toRows)
private def box5674_3_gram50_left : Option (Grid 12) := box5674_3_gram50_leftRows.map Grid.ofRows
private theorem box5674_3_gram50_left_eq : splitChild? row5674Orientation.signs box5674_3_gram50_run64 0 0 7 9 (-158156286363845) false = box5674_3_gram50_left := by decide +kernel

private def box5674_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram50_run64 0 0 7 9 (-158156286363845) true).map Grid.toRows)
private def box5674_3_gram50_right : Option (Grid 12) := box5674_3_gram50_rightRows.map Grid.ofRows
private theorem box5674_3_gram50_right_eq : splitChild? row5674Orientation.signs box5674_3_gram50_run64 0 0 7 9 (-158156286363845) true = box5674_3_gram50_right := by decide +kernel

private def box5674_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram50_left.bind (run row5674Orientation.signs 6 0x21b6b194b941b92121303210))).map Grid.toRows)
private def box5674_3_gram51_run0 : Option (Grid 12) := box5674_3_gram51_run0Rows.map Grid.ofRows
private theorem box5674_3_gram51_run0_eq : (box5674_3_gram50_left.bind (run row5674Orientation.signs 6 0x21b6b194b941b92121303210)) = box5674_3_gram51_run0 := by decide +kernel

private theorem box5674_3_gram51_run : box5674_3_gram50_left.bind (run row5674Orientation.signs 6 0x21b6b194b941b92121303210) = box5674_3_gram51_run0 :=
  box5674_3_gram51_run0_eq

def box5674_3_gram51 : Tree 12 := .close 6 0x21b6b194b941b92121303210
private theorem box5674_3_gram51_checked : box5674_3_gram51.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram50_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram51_run (by decide +kernel)

private def box5674_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram50_right.bind (run row5674Orientation.signs 6 0x21b6b194b941b92121303210))).map Grid.toRows)
private def box5674_3_gram52_run0 : Option (Grid 12) := box5674_3_gram52_run0Rows.map Grid.ofRows
private theorem box5674_3_gram52_run0_eq : (box5674_3_gram50_right.bind (run row5674Orientation.signs 6 0x21b6b194b941b92121303210)) = box5674_3_gram52_run0 := by decide +kernel

private theorem box5674_3_gram52_run : box5674_3_gram50_right.bind (run row5674Orientation.signs 6 0x21b6b194b941b92121303210) = box5674_3_gram52_run0 :=
  box5674_3_gram52_run0_eq

def box5674_3_gram52 : Tree 12 := .close 6 0x21b6b194b941b92121303210
private theorem box5674_3_gram52_checked : box5674_3_gram52.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram50_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram52_run (by decide +kernel)

def box5674_3_gram50 : Tree 12 := .split 69 0xb4963296b1946492b162b9329132b29142919321213032103296b194b9329132b29193212130321032969321213032103296b194b162b9329132932121303210b49632969321213032103296b2936492b9329132429193214290213032103296906340919031932121303210329691329321213032103296932121303210329693212130329693219132 7 9 (-158156286363845) box5674_3_gram51 box5674_3_gram52
private theorem box5674_3_gram50_checked : box5674_3_gram50.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram49_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram50_run box5674_3_gram50_left_eq box5674_3_gram50_right_eq box5674_3_gram51_checked box5674_3_gram52_checked

private def box5674_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram49_right.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b9326132603240919261213032109873906393629162903260329261902121303296b293))).map Grid.toRows)
private def box5674_3_gram53_run0 : Option (Grid 12) := box5674_3_gram53_run0Rows.map Grid.ofRows
private theorem box5674_3_gram53_run0_eq : (box5674_3_gram49_right.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b9326132603240919261213032109873906393629162903260329261902121303296b293)) = box5674_3_gram53_run0 := by decide +kernel

private def box5674_3_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram53_run0.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b932613260324091926121303210987390639362))).map Grid.toRows)
private def box5674_3_gram53_run8 : Option (Grid 12) := box5674_3_gram53_run8Rows.map Grid.ofRows
private theorem box5674_3_gram53_run8_eq : (box5674_3_gram53_run0.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b932613260324091926121303210987390639362)) = box5674_3_gram53_run8 := by decide +kernel

private def box5674_3_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram53_run8.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b9326132))).map Grid.toRows)
private def box5674_3_gram53_run16 : Option (Grid 12) := box5674_3_gram53_run16Rows.map Grid.ofRows
private theorem box5674_3_gram53_run16_eq : (box5674_3_gram53_run8.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b9326132)) = box5674_3_gram53_run16 := by decide +kernel

private def box5674_3_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram53_run16.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210))).map Grid.toRows)
private def box5674_3_gram53_run24 : Option (Grid 12) := box5674_3_gram53_run24Rows.map Grid.ofRows
private theorem box5674_3_gram53_run24_eq : (box5674_3_gram53_run16.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210)) = box5674_3_gram53_run24 := by decide +kernel

private def box5674_3_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram53_run24.bind (run row5674Orientation.signs 3 0xb1848192b162))).map Grid.toRows)
private def box5674_3_gram53_run32 : Option (Grid 12) := box5674_3_gram53_run32Rows.map Grid.ofRows
private theorem box5674_3_gram53_run32_eq : (box5674_3_gram53_run24.bind (run row5674Orientation.signs 3 0xb1848192b162)) = box5674_3_gram53_run32 := by decide +kernel

private theorem box5674_3_gram53_run : box5674_3_gram49_right.bind (run row5674Orientation.signs 35 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b9326132603240919261213032109873906393629162903260329261902121303296b293) = box5674_3_gram53_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b9326132603240919261213032109873906393629162903260329261902121303296b293 box5674_3_gram53_run0_eq (run_from_eq row5674Orientation.signs 8 19 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b932613260324091926121303210987390639362 box5674_3_gram53_run8_eq (run_from_eq row5674Orientation.signs 8 11 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b9326132 box5674_3_gram53_run16_eq (run_from_eq row5674Orientation.signs 8 3 0xb1848192b16291626132829182414290b47021303210 box5674_3_gram53_run24_eq (box5674_3_gram53_run32_eq))))

def box5674_3_gram53 : Tree 12 := .close 35 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b9326132603240919261213032109873906393629162903260329261902121303296b293
private theorem box5674_3_gram53_checked : box5674_3_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram49_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram53_run (by decide +kernel)

def box5674_3_gram49 : Tree 12 := .split 1 0x8194 3 9 (-101074513436798) box5674_3_gram50 box5674_3_gram53
theorem box5674_3_gram49_checked : box5674_3_gram49.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram49_run box5674_3_gram49_left_eq box5674_3_gram49_right_eq box5674_3_gram50_checked box5674_3_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
